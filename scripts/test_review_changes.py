#!/usr/bin/env python3
"""Regression tests for what a reviewer sees of a statement approved before.

Run from the project root. The approvals and snapshots are made up here, in a
temporary directory. The project's own are neither read nor written, except that
the last test reads the project's sources.
"""

from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
sys.path.insert(0, "infrastructure/scripts")

import review_statement as review  # noqa: E402

SYMBOL, STATEMENT = "checker_fixture", "Routines.Composition.Fixture.Registered"
MODULE = "Routines.Composition.Fixture"
SOURCE = "proof/Routines/Composition/Fixture.lean"
OLD, NEW = (f"{SYMBOL} {STATEMENT} {digit * 64}" for digit in "ab")
PINS = {path: "pinned\n" for path in review.PINS}
MATCH = "fun (x : Option ℕ) =>\n  match x with\n  | none => {}\n  | some n => True"


def made(image="Routines.A.linkedImage: first", body="True", readable=None, code=None, pinned="1", comment="Old."):
    """A review as Lean makes it. `code` stands for the hash of the definition."""
    text = f"def {STATEMENT} : Prop :=\n  {body}"
    readable = f"def {STATEMENT} : Prop :=\n{body if readable is None else readable}"
    return {"statement": STATEMENT,
            "explicit": {"images": [f"linked image {image}"], "pinned": {"Mathlib.Order": pinned},
                         "declarations": [{"name": STATEMENT, "module": MODULE, "generated": False,
                                           "sha256": code or sha256(text.encode()).hexdigest(), "text": text}]},
            "readable": {STATEMENT: readable}, "source": {STATEMENT: f"{SOURCE}:1\n/-- {comment} -/"}}


def changes(saved, record, now, source="old\n", pins=PINS):
    """The output of a re-review after an approval that saved `saved`, and its error, if any."""
    with TemporaryDirectory() as directory:
        review.APPROVALS = Path(directory) / "approved.txt"
        review.SNAPSHOTS = Path(directory)
        contents = json.dumps({"approval": OLD, **saved}).encode()
        checksum = sha256(contents).hexdigest()
        (Path(directory) / SYMBOL).mkdir()
        (Path(directory) / SYMBOL / f"{checksum}.json").write_bytes(contents)
        review.APPROVALS.write_text(
            f"{OLD}\n{review.SNAPSHOT_COMMENT} {SYMBOL} {'a' * 64} {checksum}\n")
        output, error = StringIO(), None
        with redirect_stdout(output):
            try:
                review.review_changes(record, MODULE, now, {SOURCE: source, **pins})
            except SystemExit as stop:
                error = str(stop)
        return output.getvalue(), error


def approval(shown):
    sources = {SOURCE: "old\n", **PINS}
    return {"review": review.approved_review(shown, sources), "sources": sources}


def require(what, result, *expected, absent=()):
    output, error = result
    assert error is None, f"{what}: {error}"
    for text in expected:
        assert text in output, f"{what}: no {text!r} in\n{output}"
    for text in absent:
        assert text not in output, f"{what}: unexpected {text!r} in\n{output}"
    print(f"{what}: shown")


def stops(what, result, reason):
    output, error = result
    assert error and "CANNOT EXPLAIN" in error and reason in error, f"{what}: {error}\n{output}"
    assert "════ Explicit form" in output, f"{what}: no complete review"
    assert "None." not in output, f"{what}: claims that nothing changed"
    print(f"{what}: stops the review")


saved = approval(made())
assert "source" not in saved["review"], "the quoted source is part of what is approved"

# A comment edit in the source must not hide that a name now means another image.
require("linked image that changes along with a comment",
        changes(saved, NEW, made("Routines.B.linkedImage: second", comment="New."), "new\n"),
        "-linked image Routines.A.linkedImage: first", "+linked image Routines.B.linkedImage: second", "+new")
require("definition that changes without its source", changes(saved, NEW, made(body="False")),
        "-  True", "+  False", "No source differences in the reviewed files.")
# The arms of a `match` look like quoted lines.
require("changed arm of a match",
        changes(approval(made(body=MATCH.format("False"))), NEW, made(body=MATCH.format("True")), "new\n"),
        "-  | none => False", "+  | none => True")
require("argument that the readable form leaves out",
        changes(approval(made(body="LT.lt Nat instLTNat", readable="5 < 2")), NEW,
                made(body="LT.lt Nat Trivial", readable="5 < 2"), "new\n"),
        "The readable form did not change.", "-  LT.lt Nat instLTNat", "+  LT.lt Nat Trivial")
require("comment edit alone", changes(saved, OLD, made(comment="New."), "new\n"),
        "The current digest matches the recorded approval.", "None.", "+new")
require("renamed variable", changes(approval(made(body="fun x#0 => x#0", code="1")), OLD,
                                    made(body="fun y#0 => y#0", code="1")),
        "only names of bound variables")
require("changed pin", changes(saved, NEW, made(pinned="2"), pins={**PINS, review.PINS[0]: "other\n"}),
        f"{review.PINS[0]} changed", "+other", "Mathlib.Order")

# A digest never changes without a reason that the review gives.
stops("digest that changes alone", changes(saved, NEW, made()), "nothing that the review shows")
stops("digest that changes alone, along with a comment", changes(saved, NEW, made(), "new\n"),
      "nothing that the review shows")
stops("definition whose forms hide its change", changes(saved, NEW, made(code="1"), "new\n"),
      "its explicit form did not")
stops("the same beside a visible change",
      changes(saved, NEW, made("Routines.B.linkedImage: second", code="1")), "its explicit form did not")
stops("dependency that changes without its pin", changes(saved, NEW, made(pinned="2")), "no pin did: Mathlib.Order")
stops("change that leaves the digest alone", changes(saved, OLD, made(body="False")), "did not change")


def repeated(first):
    shown = made()
    entry = shown["explicit"]["declarations"][0]
    shown["explicit"]["declarations"].insert(0, {**entry, "sha256": first, "text": first})
    return shown


# One of two declarations under the same name would hide the other.
stops("two current declarations under one name", changes(saved, NEW, repeated("1")), "current review shows several")
stops("two approved declarations under one name", changes(approval(repeated("1")), NEW, made()),
      "approved review shows several")
stops("a hidden change to one of them, beside a visible change",
      changes(approval(repeated("1")), NEW, {**repeated("2"), "explicit": {
          **repeated("2")["explicit"], "images": ["linked image Routines.B.linkedImage: second"]}}),
      "several declarations under one name")
stops("two declarations under one name, with the digest unchanged",
      changes(approval(repeated("1")), OLD, repeated("1")), "several declarations under one name")

# Approvals from before the review was saved have only the sources.
legacy = {"sources": {SOURCE: "old\n", **PINS}}
require("older approval whose digest differs", changes(legacy, NEW, made(), "new\n"),
        "+new", "recorded without its explicit form", "════ Explicit form")
require("older approval that still matches", changes(legacy, OLD, made()),
        "No source differences in the reviewed files.", absent=["linked image"])
damaged = approval(made())
del damaged["review"]["explicit"]["pinned"]
require("damaged saved review", changes(damaged, OLD, made()), "inconsistent or unreadable", "════ Explicit form")

# The sources saved with a composition's approval hold every definition file its
# statement may use, and no proof.
sources = review.capture_sources()
sources[SOURCE] = "def Registered : Prop := True\n"
compositions = {path for path in sources if path.startswith("proof/Routines/Composition/")}
specifications = {path for path in sources if path.endswith("/Spec.lean")}
module = min(compositions).removeprefix("proof/").removesuffix(".lean").replace("/", ".")
kept = review.review_sources(sources, module).keys()
assert compositions | specifications <= kept
assert all(path in compositions | specifications or path.startswith("proof/Riscfree/")
           or path in review.PINS for path in kept)
print("review sources of a composition: complete, without proofs")
