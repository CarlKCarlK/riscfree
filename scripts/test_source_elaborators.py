#!/usr/bin/env python3
"""Check the source audit without elaborating the fixture text."""

import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path.cwd()
sys.path.insert(0, str(ROOT / "infrastructure" / "scripts"))

from check_proof_sources import (  # noqa: E402
    REVIEWED_ELABORATORS,
    strip_comments_and_strings,
    unreviewed_elaborator,
)


def main():
    for relative in REVIEWED_ELABORATORS:
        path = ROOT / relative
        code = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        assert not unreviewed_elaborator(path, code), relative

    (ROOT / "target").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / "target") as directory:
        path = Path(directory) / "Probe.lean"
        cases = [
            ('elab "probe" : command => pure ()', True),
            ('local elab_rules : command | _ => pure ()', True),
            ('@[command_elab probe] def implementation := id', True),
            ('@[term_elab probe] def implementation := id', True),
            ('@[tactic_elab probe] def implementation := id', True),
            ('macro_rules | _ => pure ()', True),
            ('simproc probe (1 + 1) := fun _ => pure .continue', True),
            ('simproc_decl probe (1 + 1) := fun _ => pure .continue', True),
            ('builtin_simproc probe (1 + 1) := fun _ => pure .continue', True),
            ('@[tactic probe] def implementation := id', True),
            ('@[inline, builtin_tactic probe] def implementation := id', True),
            ('@[simp] theorem ordinary : True := trivial', False),
            ('def label := "simproc @[tactic probe]"', False),
            ('/- elab_rules -/\ndef label := "macro_rules"', False),
        ]
        for source, expected in cases:
            path.write_text(source, encoding="utf-8")
            assert unreviewed_elaborator(path, strip_comments_and_strings(source)) == expected, source
    print("source elaborator audit tests passed")


if __name__ == "__main__":
    (ROOT / "target").mkdir(exist_ok=True)
    main()
