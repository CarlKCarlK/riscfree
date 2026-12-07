"""Check each pinned compiler-helper table against the SHA-256 in its header.

Usage: python3 scripts/check_helper_tables.py

A helper certificate under `proof/Helpers/` proves facts about one exact
instruction table. Its module header records the toolchain the table came
from and the SHA-256 of the table's little-endian bytes. This check recomputes
that hash from the instruction words in the table, so a table edited without
updating its header (or a header edited without the table) fails here. The
linked-byte check separately compares the table with each executable.

`--self-test` also checks that a one-word change is rejected.
"""

import hashlib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Each pinned table: module path, the `def` that holds it, and its word count.
TABLES = [
    (Path("proof/Helpers/Memmove/Code.lean"), "body", 246),
]

HASH = re.compile(r"SHA-256 of the little-endian bytes\s+`([0-9a-f]{64})`")
WORD = re.compile(r"^\s*[\[,] \((0x[0-9a-f]{8}),", re.MULTILINE)


def table_words(text: str, name: str) -> list[int]:
    """The instruction words of `def <name>`, up to the table's closing bracket."""
    start = text.index(f"\ndef {name} ")
    end = text.index("\n  ]\n", start)
    return [int(word, 16) for word in WORD.findall(text[start:end])]


def check(text: str, name: str, count: int) -> str | None:
    """None if the table matches its header, otherwise the reason it does not."""
    recorded = HASH.search(text)
    if recorded is None:
        return "no SHA-256 in the module header"
    words = table_words(text, name)
    if len(words) != count:
        return f"{len(words)} words, expected {count}"
    computed = hashlib.sha256(b"".join(word.to_bytes(4, "little") for word in words)).hexdigest()
    if computed != recorded.group(1):
        return f"table SHA-256 {computed} differs from the header's {recorded.group(1)}"
    return None


def main() -> int:
    failures = []
    for path, name, count in TABLES:
        text = (ROOT / path).read_text(encoding="utf-8")
        reason = check(text, name, count)
        if reason is not None:
            failures.append(f"{path}: {name}: {reason}")
        elif sys.argv[1:] == ["--self-test"]:
            first = WORD.search(text, text.index(f"\ndef {name} "))
            changed = text[:first.start(1)] + f"0x{int(first.group(1), 16) ^ 1:08x}" + text[first.end(1):]
            if check(changed, name, count) is None:
                failures.append(f"{path}: {name}: a one-word change was not rejected")
    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print(f"helper tables: OK: {len(TABLES)} table(s) match their recorded SHA-256")
    return 0


if __name__ == "__main__":
    sys.exit(main())
