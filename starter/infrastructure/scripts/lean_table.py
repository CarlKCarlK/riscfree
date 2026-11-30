"""Draft the Lean instruction table of a linked routine.

Usage: python3 infrastructure/scripts/lean_table.py <llvm-objdump> <ELF> <symbol>

Reads the routine's words from the ELF symbol table and section headers, as
the Lean linked-byte check does, decodes each RV32IM word's fields into the
Sail instruction AST, and prints a `def instructions` to paste into the
routine's `Code.lean`. The disassembly appears only as comments.

Nothing here is trusted. `decode_table` checks in Lean's kernel that Sail
decodes every word to the AST written next to it, and `just prove` checks
that the words are exactly the linked bytes. A word this script cannot
decode is printed with `sorry` in place of its AST, which the source scan
rejects, so it must be completed by hand.
"""

import subprocess
import sys
from pathlib import Path


def main() -> int:
    if len(sys.argv) != 4:
        print(__doc__, file=sys.stderr)
        return 2
    objdump, elf, symbol = sys.argv[1:]
    words = linked_words(Path(elf), symbol)
    comments = disassembly(objdump, elf, symbol)
    print("def instructions : List (BitVec 32 × instruction) :=")
    for index, word in enumerate(words):
        prefix = "  [ " if index == 0 else "  , "
        comment = comments[index] if index < len(comments) else ""
        print(f"{prefix}(0x{word:08x}, {sail_ast(word)})  -- {4 * index:3}: {comment}")
    print("  ]")
    return 0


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
    return [int.from_bytes(data[start:start + 4], "little") for start in range(0, size, 4)]


def disassembly(objdump: str, elf: str, symbol: str) -> list[str]:
    output = subprocess.check_output(
        [objdump, "-d", "--no-show-raw-insn", f"--disassemble-symbols={symbol}", elf], text=True)
    lines = []
    for line in output.splitlines():
        address, separator, text = line.partition(":")
        if separator and address.strip() and all(c in "0123456789abcdef" for c in address.strip()) \
                and not text.strip().startswith("<"):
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


def sail_ast(word: int) -> str:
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
    return "sorry /- not decoded by lean_table.py; write the Sail AST by hand -/"


if __name__ == "__main__":
    sys.exit(main())
