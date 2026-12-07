"""Draft the Lean instruction table of a linked routine.

Usage: python3 infrastructure/scripts/lean_table.py <llvm-objdump> <ELF> <symbol> [--facts] [--decode]

Reads the routine's words from the ELF symbol table and section headers, as
the Lean linked-byte check does, decodes each RV32IM word's fields into the
Sail instruction AST, and prints a `def instructions` to paste into the
routine's `Code.lean`. The disassembly appears only as comments.

`decode_table_fast` checks in Lean's kernel that Sail
decodes every word to the AST written next to it, and `just prove` checks
that the words are exactly the linked bytes.

Only the 45 supported RV32IM instructions (docs/supported-instructions.md)
and the `unimp` trap marker are drafted, with the classification of
`Riscfree.RV32.classify`. Any other word stops the script with an error that
names the word, its byte offset, its disassembly, and its excluded family: no
table is printed, because no proof can cover such a routine.

`--words <hex word>...` queries the base classifier for agreement tests. It
prints an AST or `unsupported: <family>` for each word. The linked-table
draft also rejects encodings that Sail interprets as extension hints.
`--facts` drafts lemmas for the table length, instruction indexing,
sign-extended immediates, and direct targets.
`--decode` adds the Sail decoding proof draft for the table.
"""

import argparse
import subprocess
import sys
from pathlib import Path


class Unsupported(Exception):
    """A word outside the supported instructions, with its excluded family."""


def main() -> int:
    if sys.argv[1:2] == ["--words"]:
        for text in sys.argv[2:]:
            try:
                print(sail_ast(int(text, 16)))
            except Unsupported as family:
                print(f"unsupported: {family}")
        return 0
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("objdump")
    parser.add_argument("elf", type=Path)
    parser.add_argument("symbol")
    parser.add_argument("--facts", action="store_true")
    parser.add_argument("--decode", action="store_true")
    arguments = parser.parse_args()
    symbol = arguments.symbol
    words = linked_words(arguments.elf, symbol)
    comments = disassembly(arguments.objdump, str(arguments.elf), symbol)
    lines = []
    instructions = []
    for index, word in enumerate(words):
        comment = comments[index] if index < len(comments) else ""
        try:
            hint = shadowing_hint(word)
            if hint is not None:
                raise Unsupported(hint)
            ast = sail_ast(word)
        except Unsupported as family:
            print(f"{symbol}: instruction {index} (byte offset {4 * index}): word 0x{word:08x} "
                  f"({comment or 'no disassembly'}) is {family}, which is not one of the 45 "
                  "supported RV32IM instructions; see docs/supported-instructions.md",
                  file=sys.stderr)
            return 1
        prefix = "  [ " if index == 0 else "  , "
        lines.append(f"{prefix}(0x{word:08x}, {ast})  -- {4 * index:3}: {comment}")
        instructions.append(ast)
    print("def instructions : List (BitVec 32 × instruction) :=")
    print("\n".join(lines))
    print("  ]")
    if arguments.facts:
        print()
        print("\n".join(instruction_facts(instructions)))
    if arguments.decode:
        print()
        print("\n".join(decoding_proof(TRAP_WORD in words)))
    return 0


def decoding_proof(has_trap: bool) -> list[str]:
    facts = "[privilege, landingPad, misaRead, multiply]"
    if has_trap:
        return [
            "-- Import Riscfree.RV32.DecodeFast and Riscfree.RV32.Trap.",
            "theorem linkedWordsDecode (state : Machine)",
            "    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)",
            "    (landingPad : get_xLPE .Machine state = .ok false state)",
            "    {misa : RegisterType Register.misa}",
            "    (misaRead : Sail.readReg Register.misa state = .ok misa state)",
            "    (multiply : _get_Misa_M misa = 1#1) :",
            "    ∀ entry ∈ instructions, entry.1 ≠ trapWord →",
            "      ext_decode entry.1 state = .ok entry.2 state := by",
            f"  decode_table_fast_without_traps instructions {facts}",
        ]
    return [
        "-- Import Riscfree.RV32.DecodeFast and Riscfree.RV32.CallContract.",
        "theorem linkedWordsDecode : TableDecodes instructions := by",
        "  intro state privilege landingPad misa misaRead multiply",
        f"  decode_table_fast instructions {facts}",
    ]


SIGNED_IMMEDIATES = {"ITYPE": 12, "LOAD": 12, "STORE": 12, "JALR": 12, "BTYPE": 13, "JAL": 21}


def instruction_facts(instructions: list[str]) -> list[str]:
    lines = [f"theorem instructionsCount : instructions.length = {len(instructions)} := rfl"]
    for index, instruction in enumerate(instructions):
        lines.extend([
            "",
            f"theorem instruction{index} :",
            f"    (instructions[{index}]'(by rw [instructionsCount]; decide)).2 = {instruction} := rfl",
        ])
        constructor, _, operands = instruction.partition(" (")
        width = SIGNED_IMMEDIATES.get(constructor.removeprefix("."))
        if width is None:
            continue
        immediate = int(operands.split(",", 1)[0], 0)
        signed = immediate - (1 << width) if immediate >= (1 << (width - 1)) else immediate
        lines.append(
            f"theorem instructionImm{index} : ({hex(immediate)} : BitVec {width}).signExtend 32"
            f" = {signed % 2**32:#x}#32 := rfl"
        )
        if constructor in (".BTYPE", ".JAL"):
            offset = 4 * index
            target = (offset + signed) % 2**32
            lines.extend([
                f"theorem instructionTarget{index} :",
                f"    ({offset} : BitVec 32) + ({hex(immediate)} : BitVec {width}).signExtend 32"
                f" = {target:#x}#32 ∧ ({target:#x}#32).toNat % 4 = {target % 4} := by",
                f"  rw [instructionImm{index}]",
                "  exact ⟨by decide, by decide⟩",
            ])
    return lines


def linked_words(elf: Path, symbol: str) -> list[int]:
    symbols = subprocess.check_output(["nm", "-S", "--defined-only", str(elf)], text=True)
    rows = [line.split() for line in symbols.splitlines() if line.split()[-1:] == [symbol]]
    if len(rows) != 1 or rows[0][2] not in ("T", "t"):
        sys.exit(f"expected one text symbol {symbol} in {elf}")
    address, size = int(rows[0][0], 16), int(rows[0][1], 16)
    sections = subprocess.check_output(["objdump", "-h", "-j", ".text", str(elf)], text=True)
    [row] = [fields for line in sections.splitlines() if (fields := line.split())[1:2] == [".text"]]
    base, offset = int(row[3], 16), int(row[5], 16)
    data = elf.read_bytes()[offset + address - base: offset + address - base + size]
    if size % 4 or address % 4:
        sys.exit(f"{symbol} is not a whole number of aligned 32-bit words")
    section_size = int(row[2], 16)
    if not (size and base <= address and address - base + size <= section_size
            and len(data) == size):
        sys.exit(f"{symbol} does not have a complete nonempty range in .text")
    return [int.from_bytes(data[start:start + 4], "little") for start in range(0, size, 4)]


def disassembly(objdump: str, elf: str, symbol: str) -> list[str]:
    output = subprocess.check_output(
        [objdump, "-d", "--mattr=+m", "--no-show-raw-insn", f"--disassemble-symbols={symbol}", elf], text=True)
    lines = []
    for line in output.splitlines():
        address, separator, text = line.partition(":")
        address = address.strip()
        if separator and address and all(character in "0123456789abcdef" for character in address):
            # Preserve slots such as <unknown> so later comments stay aligned.
            lines.append(" ".join(text.split()))
    return lines


def bits(word: int, high: int, low: int) -> int:
    return (word >> low) & ((1 << (high - low + 1)) - 1)


def reg(index: int) -> str:
    return f"reg {index}"


def literal(value: int) -> str:
    return str(value) if value < 256 else f"0x{value:x}"


ITYPE = {0: "ADDI", 2: "SLTI", 3: "SLTIU", 4: "XORI", 6: "ORI", 7: "ANDI"}
RTYPE = {(0, 0): "ADD", (0x20, 0): "SUB", (0, 1): "SLL", (0, 2): "SLT", (0, 3): "SLTU",
         (0, 4): "XOR", (0, 5): "SRL", (0x20, 5): "SRA", (0, 6): "OR", (0, 7): "AND"}
BRANCH = {0: "BEQ", 1: "BNE", 4: "BLT", 5: "BGE", 6: "BLTU", 7: "BGEU"}
LOAD = {0: ("false", 1), 1: ("false", 2), 2: ("false", 4), 4: ("true", 1), 5: ("true", 2)}
STORE = {0: 1, 1: 2, 2: 4}
MUL = {0: (".Low", ".Signed", ".Signed"), 1: (".High", ".Signed", ".Signed"),
       2: (".High", ".Signed", ".Unsigned"), 3: (".High", ".Unsigned", ".Unsigned")}


TRAP_WORD = 0xc0001073


def shadowing_hint(word: int) -> str | None:
    """Recognize Sail's prefetch and non-temporal hints before base decoding."""
    selector = bits(word, 24, 20)
    if bits(word, 14, 0) == 0x6013 and selector in (0, 1, 3):
        return "a Zicbop prefetch hint"
    if bits(word, 31, 25) == 0 and bits(word, 19, 0) == 0x33 and selector in (2, 3, 4, 5):
        return "a Zihintntl non-temporal locality hint"
    return None


def sail_ast(word: int) -> str:
    """The base-classifier AST or the trap placeholder for a nominally supported word."""
    if word == TRAP_WORD:
        # Lean's runtime cannot construct the actual Sail CSRReg AST.
        return f".ILLEGAL 0x{TRAP_WORD:x}"
    if word & 3 != 3:
        raise Unsupported("a compressed (16-bit) instruction")
    opcode, rd, funct3 = bits(word, 6, 0), bits(word, 11, 7), bits(word, 14, 12)
    rs1, rs2, funct7 = bits(word, 19, 15), bits(word, 24, 20), bits(word, 31, 25)
    if opcode == 0x13 and funct3 in ITYPE:
        return f".ITYPE ({literal(bits(word, 31, 20))}, {reg(rs1)}, {reg(rd)}, .{ITYPE[funct3]})"
    if opcode == 0x13 and funct3 in (1, 5):
        operation = {(1, 0): "SLLI", (5, 0): "SRLI", (5, 0x20): "SRAI"}.get((funct3, funct7))
        if operation:
            return f".SHIFTIOP ({bits(word, 24, 20)}, {reg(rs1)}, {reg(rd)}, .{operation})"
    if opcode == 0x33 and (funct7, funct3) in RTYPE:
        return f".RTYPE ({reg(rs2)}, {reg(rs1)}, {reg(rd)}, .{RTYPE[(funct7, funct3)]})"
    if opcode == 0x33 and funct7 == 1 and funct3 in MUL:
        part, first, second = MUL[funct3]
        return (f".MUL ({reg(rs2)}, {reg(rs1)}, {reg(rd)}, "
                f"{{ result_part := {part}, signed_rs1 := {first}, signed_rs2 := {second} }})")
    if opcode == 0x33 and funct7 == 1 and funct3 in (4, 5):
        return f".DIV ({reg(rs2)}, {reg(rs1)}, {reg(rd)}, {'true' if funct3 == 5 else 'false'})"
    if opcode == 0x33 and funct7 == 1 and funct3 in (6, 7):
        return f".REM ({reg(rs2)}, {reg(rs1)}, {reg(rd)}, {'true' if funct3 == 7 else 'false'})"
    if opcode == 0x03 and funct3 in LOAD:
        unsigned, width = LOAD[funct3]
        return f".LOAD ({literal(bits(word, 31, 20))}, {reg(rs1)}, {reg(rd)}, {unsigned}, {width})"
    if opcode == 0x23 and funct3 in STORE:
        immediate = bits(word, 31, 25) << 5 | bits(word, 11, 7)
        return f".STORE ({literal(immediate)}, {reg(rs2)}, {reg(rs1)}, {STORE[funct3]})"
    if opcode == 0x63 and funct3 in BRANCH:
        immediate = (bits(word, 31, 31) << 12 | bits(word, 7, 7) << 11 |
                     bits(word, 30, 25) << 5 | bits(word, 11, 8) << 1)
        return f".BTYPE ({literal(immediate)}, {reg(rs2)}, {reg(rs1)}, .{BRANCH[funct3]})"
    if opcode == 0x6f:
        immediate = (bits(word, 31, 31) << 20 | bits(word, 19, 12) << 12 |
                     bits(word, 20, 20) << 11 | bits(word, 30, 21) << 1)
        return f".JAL ({literal(immediate)}, {reg(rd)})"
    if opcode == 0x67 and funct3 == 0:
        return f".JALR ({literal(bits(word, 31, 20))}, {reg(rs1)}, {reg(rd)})"
    if opcode in (0x37, 0x17):
        return f".UTYPE ({literal(bits(word, 31, 12))}, {reg(rd)}, .{'LUI' if opcode == 0x37 else 'AUIPC'})"
    raise Unsupported(excluded(word))


def excluded(word: int) -> str:
    """The excluded family of an unsupported word, as `Riscfree.RV32.excluded` names it."""
    opcode, funct3 = bits(word, 6, 0), bits(word, 14, 12)
    if opcode == 0x2f:
        return "an atomic or reservation instruction (A extension)"
    if opcode in (0x07, 0x27):
        return "a floating-point or vector load or store"
    if opcode in (0x43, 0x47, 0x4b, 0x4f, 0x53):
        return "a floating-point instruction"
    if opcode == 0x57:
        return "a vector instruction"
    if opcode == 0x0f:
        return "an instruction fence (fence.i)" if funct3 == 1 else "a memory fence"
    if opcode == 0x73:
        if funct3 == 0:
            return {0: "a system call (ecall)", 1: "a breakpoint (ebreak)"}.get(
                bits(word, 31, 20), "a privileged or system instruction")
        return "a CSR instruction"
    if opcode in (0x0b, 0x2b, 0x5b, 0x7b):
        return "a custom instruction"
    if opcode in (0x1b, 0x3b):
        return "an RV64-only instruction"
    return ("an instruction outside the supported RV32IM subset (another extension, or a "
            "reserved or unknown encoding)")


if __name__ == "__main__":
    sys.exit(main())
