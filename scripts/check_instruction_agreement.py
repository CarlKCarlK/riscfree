"""Check that the drafter, the Lean allowlist, and LLVM agree on the supported instructions.

Usage: python3 scripts/check_instruction_agreement.py <llvm-objdump>

Run it from the project root after `lake build`. It checks

1. that `lean_table.py --words` still prints, for every word of `encodings` in
   `proof/InstructionTests/Supported.lean`, the AST written there. That Lean
   module proves Sail decodes each word to that AST and that
   `Riscfree.RV32.classify` accepts it, so the drafter agrees with Sail and
   with the allowlist;
2. that the drafter rejects every word of `excludedWords` there;
3. on generated words (every opcode, `funct3`, and `funct7` combination with
   random other fields, plus uniformly random words), that the drafter and
   `Riscfree.RV32.classify` accept the same words with the same mnemonic, and
   that LLVM's disassembler, configured for RV32IM, names one of the 45
   supported mnemonics exactly for the words they accept. Words whose length
   bits do not mark a 32-bit instruction (compressed and longer encodings)
   must be rejected by both; LLVM sees only 32-bit-length words, because it
   resynchronizes byte by byte after an unknown longer encoding.

Nothing here is part of a proof. It guards the drafter and the allowlist
against drift and gives an independent cross-check of `classify` on far more
words than the Lean module decodes.
"""

import random
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path.cwd()
DRAFTER = ROOT / "starter/infrastructure/scripts/lean_table.py"
TESTS = ROOT / "proof/InstructionTests/Supported.lean"
SUPPORTED = {
    "lui", "auipc", "jal", "jalr", "beq", "bne", "blt", "bge", "bltu", "bgeu",
    "lb", "lh", "lw", "lbu", "lhu", "sb", "sh", "sw",
    "addi", "slti", "sltiu", "xori", "ori", "andi", "slli", "srli", "srai",
    "add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and",
    "mul", "mulh", "mulhsu", "mulhu", "div", "divu", "rem", "remu",
}
TRAP_WORD = 0xc0001073
AST_MNEMONIC = {
    ".ADD": "add", ".SUB": "sub", ".SLL": "sll", ".SLT": "slt", ".SLTU": "sltu", ".XOR": "xor",
    ".SRL": "srl", ".SRA": "sra", ".OR": "or", ".AND": "and", ".ADDI": "addi", ".SLTI": "slti",
    ".SLTIU": "sltiu", ".XORI": "xori", ".ORI": "ori", ".ANDI": "andi", ".SLLI": "slli",
    ".SRLI": "srli", ".SRAI": "srai", ".BEQ": "beq", ".BNE": "bne", ".BLT": "blt", ".BGE": "bge",
    ".BLTU": "bltu", ".BGEU": "bgeu", ".LUI": "lui", ".AUIPC": "auipc",
}


def drafter(words: list[int]) -> list[str]:
    output = []
    for start in range(0, len(words), 2000):
        chunk = [f"{word:08x}" for word in words[start:start + 2000]]
        output += subprocess.check_output(
            [sys.executable, str(DRAFTER), "--words", *chunk], text=True).splitlines()
    assert len(output) == len(words)
    return output


def drafter_mnemonic(ast: str) -> str | None:
    """The mnemonic of a drafted AST, or None for an unsupported word."""
    if ast.startswith("unsupported:") or ast.startswith(".ILLEGAL"):
        return None
    if ast.startswith(".JAL ("):
        return "jal"
    if ast.startswith(".JALR"):
        return "jalr"
    if ast.startswith(".LOAD") or ast.startswith(".STORE"):
        fields = ast.rstrip(")").split(", ")
        if ast.startswith(".STORE"):
            return {"1": "sb", "2": "sh", "4": "sw"}[fields[-1]]
        return {("false", "1"): "lb", ("false", "2"): "lh", ("false", "4"): "lw",
                ("true", "1"): "lbu", ("true", "2"): "lhu"}[(fields[-2], fields[-1])]
    if ast.startswith(".MUL"):
        part = re.search(r"result_part := \.(\w+), signed_rs1 := \.(\w+), signed_rs2 := \.(\w+)", ast)
        return {("Low", "Signed", "Signed"): "mul", ("High", "Signed", "Signed"): "mulh",
                ("High", "Signed", "Unsigned"): "mulhsu",
                ("High", "Unsigned", "Unsigned"): "mulhu"}[part.groups()]
    if ast.startswith(".DIV") or ast.startswith(".REM"):
        base = "div" if ast.startswith(".DIV") else "rem"
        return base + ("u" if ast.rstrip(")").endswith("true") else "")
    operation = re.search(r"(\.[A-Z]+)\)$", ast)
    return AST_MNEMONIC[operation.group(1)]


def lean_table(name: str) -> list[tuple[int, str]]:
    text = TESTS.read_text(encoding="utf-8")
    body = text.split(f"def {name}", 1)[1].split("\n\n", 1)[0]
    if name == "encodings":
        return [(int(word, 16), ast) for word, ast in
                re.findall(r"\(0x([0-9a-f]{8}), (.*)\)  --", body)]
    return [(int(word, 16), "") for word in re.findall(r"0x([0-9a-f]{8})", body)]


def lean_classify(words: list[int]) -> list[str | None]:
    """`Riscfree.RV32.classify` of each word, evaluated by Lean."""
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as listing:
        listing.write("\n".join(f"{word}" for word in words))
    script = f"""import Riscfree.RV32.Supported
open Riscfree.RV32
#eval show IO Unit from do
  let text ← IO.FS.readFile "{listing.name}"
  let out ← IO.FS.Handle.mk "{listing.name}.out" .write
  for line in text.splitOn "\\n" do
    let word := BitVec.ofNat 32 line.toNat!
    out.putStrLn (match classify word with | some fields => fields.mnemonic.name | none => "-")
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], input=script, text=True, check=True)
    result = Path(listing.name + ".out").read_text().split()
    assert len(result) == len(words)
    return [None if item == "-" else item for item in result]


def llvm_mnemonics(objdump: str, words: list[int]) -> list[str]:
    """The mnemonic LLVM prints for each word, as a 32-bit RV32IM instruction."""
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "words.bin"
        elf = Path(directory) / "words.o"
        binary.write_bytes(b"".join(struct.pack("<I", word) for word in words))
        objcopy = str(Path(objdump).with_name("llvm-objcopy"))
        subprocess.run([objcopy, "-I", "binary", "-O", "elf32-littleriscv",
                        "--rename-section", ".data=.text,code", str(binary), str(elf)], check=True)
        text = subprocess.check_output(
            [objdump, "-d", "--no-show-raw-insn", "-M", "no-aliases", "--mattr=+m,-c",
             str(elf)], text=True)
    mnemonics = {}
    for line in text.splitlines():
        match = re.match(r"\s*([0-9a-f]+):\s+(\S+)", line)
        if match:
            mnemonics[int(match.group(1), 16)] = match.group(2)
    # Every word must disassemble as exactly one 32-bit unit.
    if sorted(mnemonics) != [4 * index for index in range(len(words))]:
        raise SystemExit("instruction agreement: LLVM did not disassemble one 32-bit unit per word")
    return [mnemonics[4 * index] for index in range(len(words))]


def is_32_bit_length(word: int) -> bool:
    return word & 0b11 == 0b11 and word & 0b11100 != 0b11100


def generated_words(seed: int) -> list[int]:
    generator = random.Random(seed)
    words = []
    for opcode in range(128):
        for funct3 in range(8):
            for funct7 in range(128):
                other = generator.getrandbits(32) & ~(0x7f | 0x7 << 12 | 0x7f << 25)
                words.append(other | opcode | funct3 << 12 | funct7 << 25)
    words += [generator.getrandbits(32) for _ in range(50_000)]
    return words


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    objdump = sys.argv[1]
    failures = []

    encodings = lean_table("encodings")
    for (word, expected), printed in zip(encodings, drafter([word for word, _ in encodings])):
        if printed != expected:
            failures.append(f"drafter prints {printed} for 0x{word:08x}; InstructionTests/Supported.lean has {expected}")
    excluded = [word for word, _ in lean_table("excludedWords")]
    for word, printed in zip(excluded, drafter(excluded)):
        if not printed.startswith("unsupported:"):
            failures.append(f"drafter accepts excluded word 0x{word:08x} as {printed}")
    print(f"drafter: {len(encodings)} encodings agree with the Lean table; "
          f"{len(excluded)} excluded words rejected")

    trap = drafter([TRAP_WORD])
    if trap != [f".ILLEGAL 0x{TRAP_WORD:x}"]:
        failures.append(f"drafter prints {trap} for the unimp trap word")

    words = generated_words(seed=45)
    drafted = [drafter_mnemonic(ast) for ast in drafter(words)]
    classified = lean_classify(words)
    standard = [word for word in words if is_32_bit_length(word)]
    llvm_of = dict(zip(standard, llvm_mnemonics(objdump, standard)))
    accepted = 0
    for word, draft, lean in zip(words, drafted, classified):
        if word == TRAP_WORD:
            continue
        llvm = llvm_of.get(word, "<not a 32-bit encoding>")
        llvm_supported = llvm if llvm in SUPPORTED else None
        if not (draft == lean == llvm_supported):
            failures.append(f"0x{word:08x}: drafter {draft}, classify {lean}, LLVM {llvm}")
        accepted += draft is not None
    print(f"generated: {len(words)} words, {accepted} supported; drafter, classify, and LLVM "
          f"{'agree' if not failures else 'DISAGREE'}")
    if failures:
        print("\n".join(failures[:50]), file=sys.stderr)
        print(f"instruction agreement: {len(failures)} disagreement(s)", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
