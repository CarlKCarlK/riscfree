"""Check that every call of a verified routine returns to a word-aligned address.

Usage: python3 scripts/check_call_sites.py <llvm-objdump> <ELF> <symbol>...

The theorems assume a four-byte-aligned return address in `ra`. Code compiled
without compressed instructions always provides one, but the ESP32-C3
firmware also links prebuilt, compressed code. This check reads the linked
executable and fails closed:

* every direct call of a listed routine (a `jal` or `jalr` that the
  disassembler resolves to the routine's address) must leave a return
  address that is a multiple of four;
* no other instruction may compute a routine's address (an `auipc` or `lui`
  followed by an `addi`), and no data word may hold it, because a call
  through a function pointer cannot be checked statically;
* each listed routine must be called at least once.

It trusts `llvm-objdump` and GNU `nm` to report the instructions and symbol
addresses; the Lean linked-byte checks do not.
"""

import re
import subprocess
import sys
from pathlib import Path

LINE = re.compile(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2} ?)+|[0-9a-f]{4,8})\s+(\S+)\s*(.*)$")


def main() -> int:
    if len(sys.argv) < 4:
        print(__doc__, file=sys.stderr)
        return 2
    objdump, elf, *symbols = sys.argv[1:]
    addresses = symbol_addresses(elf, symbols)
    problems, calls = [], {symbol: 0 for symbol in symbols}
    previous = None
    for address, word, size, mnemonic, operands in instructions(objdump, elf):
        target = re.search(r"<([^>+]+)>", operands)
        callee = target.group(1) if target else None
        if mnemonic in ("jal", "jalr", "c.jal", "c.jalr") and callee in addresses:
            if "ra" not in operands.split(",")[0] and not mnemonic.startswith("c."):
                problems.append(f"0x{address:x}: {mnemonic} {operands}: a jump to {callee} without a link")
            elif (address + size) % 4:
                problems.append(f"0x{address:x}: the call of {callee} returns to 0x{address + size:x}, "
                                "which is not word-aligned")
            calls[callee] += 1
        elif size == 4 and previous is not None:
            value = materialized(previous, word)
            if value is not None and value in addresses.values():
                name = next(name for name, found in addresses.items() if found == value)
                problems.append(f"0x{address:x}: computes the address of {name}, "
                                "so it may be called indirectly")
        previous = (address, word) if size == 4 else None
    problems += data_references(elf, addresses)
    problems += [f"{symbol} is never called directly" for symbol, count in calls.items() if count == 0]
    if problems:
        print("\n".join(problems), file=sys.stderr)
        print(f"check_call_sites: {len(problems)} problem(s) in {elf}", file=sys.stderr)
        return 1
    for symbol, count in calls.items():
        print(f"{symbol}: {count} call sites in {elf}, all returning to word-aligned addresses")
    return 0


def symbol_addresses(elf: str, symbols: list[str]) -> dict[str, int]:
    output = subprocess.check_output(["nm", "--defined-only", elf], text=True)
    addresses = {}
    for line in output.splitlines():
        fields = line.split()
        if len(fields) == 3 and fields[2] in symbols:
            if fields[2] in addresses:
                sys.exit(f"{fields[2]} is defined more than once in {elf}")
            addresses[fields[2]] = int(fields[0], 16)
    missing = set(symbols) - set(addresses)
    if missing:
        sys.exit(f"{elf} does not define {sorted(missing)}")
    return addresses


def instructions(objdump: str, elf: str):
    output = subprocess.check_output([objdump, "-d", "--no-print-imm-hex", elf], text=True)
    for line in output.splitlines():
        match = LINE.match(line)
        if not match:
            continue
        raw = match.group(2).replace(" ", "")
        if len(raw) not in (4, 8):
            continue
        # llvm-objdump prints RISC-V words as one little-endian hexadecimal number.
        yield int(match.group(1), 16), int(raw, 16), len(raw) // 2, match.group(3), match.group(4)


def materialized(previous: tuple[int, int], word: int) -> int | None:
    """The address an `auipc`/`lui` and a following `addi` of the same register compute."""
    address, first = previous
    opcode, register = first & 0x7F, (first >> 7) & 31
    if opcode not in (0x17, 0x37) or (word & 0x707F) != 0x13 or (word >> 15) & 31 != register:
        return None
    high = first & 0xFFFFF000
    low = word >> 20
    low -= 1 << 12 if low & 0x800 else 0
    base = address if opcode == 0x17 else 0
    return (base + high + low) % (1 << 32)


def data_references(elf: str, addresses: dict[str, int]) -> list[str]:
    """Data words that hold a routine's address, in the allocated non-code sections."""
    sections = subprocess.check_output(["objdump", "-h", elf], text=True).splitlines()
    image = Path(elf).read_bytes()
    problems = []
    for index, line in enumerate(sections):
        fields = line.split()
        if len(fields) < 7 or not fields[0].isdigit():
            continue
        flags = sections[index + 1] if index + 1 < len(sections) else ""
        if "ALLOC" not in flags or "CODE" in flags or "CONTENTS" not in flags:
            continue
        name, size, offset = fields[1], int(fields[2], 16), int(fields[5], 16)
        contents = image[offset:offset + size]
        for start in range(0, len(contents) - 3, 4):
            value = int.from_bytes(contents[start:start + 4], "little")
            for symbol, address in addresses.items():
                if value == address:
                    problems.append(f"{name}+0x{start:x} holds the address of {symbol}, "
                                    "so it may be called indirectly")
    return problems


if __name__ == "__main__":
    sys.exit(main())
