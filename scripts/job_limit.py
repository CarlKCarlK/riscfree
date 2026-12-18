#!/usr/bin/env python3
"""Print how many Lean processes to run at once.

Usage: job_limit.py JOBS|auto CAP

A number is used as it is. `auto` runs as many as fit in memory: Lean processes
that import the proofs share about 7 GiB of mapped `.olean` files, and each
also needs about 1.2 GiB of its own. So `auto` allows one process for each
1.2 GiB beyond a 4 GiB reserve, at most one per processor, and at most CAP.

Memory and processors are the least of what the machine offers and what every
control group of this process, and each of their parents, allows, cgroup v2 or
v1. A group's free memory is its limit less what it uses, not counting file
cache that the kernel reclaims first (`inactive_file`), as `docker stats` does.

This chooses how fast checks run, never whether they pass: a process that runs
out of memory fails its check. `RISCFREE_JOB_LIMIT_ROOT` puts a test tree
in place of `/`.
"""

import math
import os
from pathlib import Path
import sys

GIB = 1 << 30
ROOT = Path(os.environ.get("RISCFREE_JOB_LIMIT_ROOT", "/"))
UNLIMITED = 1 << 60  # cgroup v1 writes a number near 2^63 for "no limit".


def read(path):
    try:
        return path.read_text().strip()
    except OSError:
        return None


def number(text):
    return int(text) if text is not None and text.isdigit() else None


def stat(path, *keys):
    values = dict(line.split()[:2] for line in (read(path) or "").splitlines() if len(line.split()) >= 2)
    for key in keys:
        if key in values and values[key].isdigit():
            return int(values[key])
    return 0


def groups():
    """(version, directory) of each control group of this process and its
    parents, those that this process can see."""
    found = []
    for line in (read(ROOT / "proc/self/cgroup") or "").splitlines():
        hierarchy, controllers, path = line.split(":", 2)
        if hierarchy == "0" and controllers == "":
            version, base = 2, ROOT / "sys/fs/cgroup"
        elif "memory" in controllers.split(",") or "cpu" in controllers.split(","):
            names = controllers.split(",")
            version = 1
            base = ROOT / "sys/fs/cgroup" / ("memory" if "memory" in names else "cpu")
        else:
            continue
        directory = base / path.lstrip("/")
        # Inside a container, its own group is usually the visible root.
        while True:
            if directory.is_dir():
                found.append((version, directory))
            if directory == base:
                break
            directory = directory.parent
    return found


def free_memory():
    free = stat(ROOT / "proc/meminfo", "MemAvailable:") * 1024
    for version, directory in groups():
        if version == 2:
            limit = number(read(directory / "memory.max"))
            used = number(read(directory / "memory.current"))
            inactive = stat(directory / "memory.stat", "inactive_file")
        else:
            limit = number(read(directory / "memory.limit_in_bytes"))
            used = number(read(directory / "memory.usage_in_bytes"))
            inactive = stat(directory / "memory.stat", "total_inactive_file", "inactive_file")
        if limit is not None and limit < UNLIMITED:
            free = min(free, max(0, limit - max(0, (used or 0) - inactive)))
    return free


def processors():
    count = len(os.sched_getaffinity(0)) if ROOT == Path("/") else os.cpu_count()
    for version, directory in groups():
        if version == 2:
            fields = (read(directory / "cpu.max") or "max").split()
            quota, period = fields[0], fields[1] if len(fields) > 1 else "100000"
        else:
            quota, period = read(directory / "cpu.cfs_quota_us"), read(directory / "cpu.cfs_period_us")
        if number(quota) and number(period):
            count = min(count, math.ceil(int(quota) / int(period)))
    return count


def main():
    if len(sys.argv) != 3 or not sys.argv[2].isdigit() or int(sys.argv[2]) < 1:
        sys.exit("usage: job_limit.py JOBS|auto CAP")
    jobs, cap = sys.argv[1], int(sys.argv[2])
    if jobs == "auto":
        print(max(1, min(int((free_memory() / GIB - 4) / 1.2), processors(), cap)))
    elif jobs.isdigit() and int(jobs) >= 1:
        print(int(jobs))
    else:
        sys.exit(f"job_limit: expected a positive number of jobs or auto, got {jobs!r}")


if __name__ == "__main__":
    main()
