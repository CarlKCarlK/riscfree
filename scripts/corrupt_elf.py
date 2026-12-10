"""Write corrupted copies of linked ELF files for the linked-byte negative tests.

    corrupt_elf.py flip <elf> <symbol> <out>   # flip one bit in the symbol's middle byte
    corrupt_elf.py flip-at <elf> <symbol> <offset> <out>  # flip a selected byte
    corrupt_elf.py move-text-load <elf> <out>  # shift the executable PT_LOAD file offset
    corrupt_elf.py wxe-load <elf> <out>        # mark the executable PT_LOAD writable (RWE)
    corrupt_elf.py ro-load-rw <elf> <out>      # mark a read-only PT_LOAD writable (RW)
    corrupt_elf.py overlap-load <elf> <out>    # make two PT_LOAD headers overlap in address
    corrupt_elf.py relro <elf> <out>           # turn a non-LOAD program header into PT_GNU_RELRO
    corrupt_elf.py rvc <elf> <out>             # set EF_RISCV_RVC in the ELF header
    corrupt_elf.py set-size <elf> <symbol> <size> <out>  # change a symbol's st_size

`just prove` passes each copy to `scripts/LinkedBytes.lean` as a `reject-...`
check, which must fail for the expected reason.
"""

from pathlib import Path
from struct import pack_into, unpack_from
from subprocess import check_output
import sys


def main():
    match sys.argv[1:]:
        case ["flip", elf, symbol, out]:
            image = bytearray(Path(elf).read_bytes())
            start, size = symbol_bytes(elf, symbol)
            image[start + size // 2] ^= 0x10
            Path(out).write_bytes(image)
        case ["flip-at", elf, symbol, offset, out]:
            image = bytearray(Path(elf).read_bytes())
            start, size = symbol_bytes(elf, symbol)
            offset = int(offset, 0)
            if not 0 <= offset < size:
                sys.exit("Byte offset lies outside the symbol")
            image[start + offset] ^= 0x10
            Path(out).write_bytes(image)
        case ["move-text-load", elf, out]:
            image = bytearray(Path(elf).read_bytes())
            move_text_load(image)
            Path(out).write_bytes(image)
        case ["wxe-load", elf, out]:
            image = bytearray(Path(elf).read_bytes())
            mark_exec_load_writable(image)
            Path(out).write_bytes(image)
        case ["ro-load-rw", elf, out]:
            image = bytearray(Path(elf).read_bytes())
            mark_ro_load_writable(image)
            Path(out).write_bytes(image)
        case ["overlap-load", elf, out]:
            image = bytearray(Path(elf).read_bytes())
            overlap_loads(image)
            Path(out).write_bytes(image)
        case ["relro", elf, out]:
            image = bytearray(Path(elf).read_bytes())
            inject_relro(image)
            Path(out).write_bytes(image)
        case ["rvc", elf, out]:
            image = bytearray(Path(elf).read_bytes())
            image[0x24] |= 1
            Path(out).write_bytes(image)
        case ["set-size", elf, symbol, size, out]:
            image = bytearray(Path(elf).read_bytes())
            set_symbol_size(image, symbol, int(size, 0))
            Path(out).write_bytes(image)
        case _:
            sys.exit(__doc__)


def move_text_load(image):
    """Change the loader's view of text while leaving the section table intact."""
    if image[:6] != b"\x7fELF\x01\x01":
        sys.exit("Expected a little-endian ELF32 file")
    program_headers, = unpack_from("<I", image, 28)
    header_size, header_count = unpack_from("<HH", image, 42)
    if header_size != 32 or program_headers + header_size * header_count > len(image):
        sys.exit("Invalid ELF32 program-header table")
    for header in range(program_headers, program_headers + header_size * header_count, header_size):
        kind, file_offset, _, _, _, _, flags, _ = unpack_from("<IIIIIIII", image, header)
        if kind == 1 and flags & 1:
            pack_into("<I", image, header + 4, file_offset + 4)
            return
    sys.exit("No executable PT_LOAD header")


def _program_header_offsets(image):
    if image[:6] != b"\x7fELF\x01\x01":
        sys.exit("Expected a little-endian ELF32 file")
    program_headers, = unpack_from("<I", image, 28)
    header_size, header_count = unpack_from("<HH", image, 42)
    if header_size != 32 or program_headers + header_size * header_count > len(image):
        sys.exit("Invalid ELF32 program-header table")
    return [program_headers + index * header_size for index in range(header_count)]


def mark_exec_load_writable(image):
    """Add PF_W (0x2) to the first executable PT_LOAD header."""
    for header in _program_header_offsets(image):
        kind, _, _, _, _, _, flags, _ = unpack_from("<IIIIIIII", image, header)
        if kind == 1 and (flags & 1):
            pack_into("<I", image, header + 24, flags | 2)
            return
    sys.exit("No executable PT_LOAD header")


def mark_ro_load_writable(image):
    """Add PF_W (0x2) to the first read-only non-executable PT_LOAD header."""
    for header in _program_header_offsets(image):
        kind, _, _, _, _, _, flags, _ = unpack_from("<IIIIIIII", image, header)
        if kind == 1 and flags == 4:
            pack_into("<I", image, header + 24, flags | 2)
            return
    sys.exit("No read-only PT_LOAD header")


def overlap_loads(image):
    """Make the second PT_LOAD header overlap the first PT_LOAD header."""
    loads = []
    for header in _program_header_offsets(image):
        kind, _, vaddr, paddr, _, memsz, _, _ = unpack_from("<IIIIIIII", image, header)
        if kind == 1 and memsz > 0:
            loads.append((header, vaddr, paddr, memsz))
    if len(loads) < 2:
        sys.exit("Need at least two non-empty PT_LOAD headers to create an overlap")
    first_vaddr = loads[0][1]
    second_header = loads[1][0]
    pack_into("<II", image, second_header + 8, first_vaddr, first_vaddr)


def inject_relro(image):
    """Rewrite a non-LOAD program header (or the last header) as PT_GNU_RELRO (0x6474e552)."""
    headers = _program_header_offsets(image)
    for header in headers:
        kind, = unpack_from("<I", image, header)
        if kind != 1:
            pack_into("<I", image, header, 0x6474e552)
            return
    if headers:
        pack_into("<I", image, headers[-1], 0x6474e552)
        return
    sys.exit("No program headers")


def set_symbol_size(image, symbol, size):
    """Set `st_size` of the one `.symtab` entry named `symbol`."""
    if image[:6] != b"\x7fELF\x01\x01":
        sys.exit("Expected a little-endian ELF32 file")
    section_headers, = unpack_from("<I", image, 32)
    header_size, header_count = unpack_from("<HH", image, 46)
    if header_size != 40 or section_headers + header_size * header_count > len(image):
        sys.exit("Invalid ELF32 section-header table")
    sections = [unpack_from("<IIIIIIIIII", image, section_headers + index * header_size)
                for index in range(header_count)]
    symbol_tables = [section for section in sections if section[1] == 2]
    if len(symbol_tables) != 1:
        sys.exit("Expected one .symtab")
    [table] = symbol_tables
    _, _, _, _, table_offset, table_size, link, _, _, entry_size = table
    names_offset = sections[link][4]
    if entry_size != 16:
        sys.exit("Unexpected ELF32 symbol entry size")
    hits = []
    for entry in range(table_offset, table_offset + table_size, entry_size):
        name, = unpack_from("<I", image, entry)
        end = image.index(0, names_offset + name)
        if image[names_offset + name:end].decode() == symbol:
            hits.append(entry)
    if len(hits) != 1:
        sys.exit(f"Expected one symbol named {symbol}, found {len(hits)}")
    pack_into("<I", image, hits[0] + 8, size)


def symbol_bytes(elf, symbol):
    """The file offset and size of a .text symbol, located as check_elf.py does."""
    symbols = check_output(["nm", "-S", "--defined-only", elf], text=True)
    [row] = [line.split() for line in symbols.splitlines() if line.endswith((f" T {symbol}", f" t {symbol}"))]
    address, size = (int(field, 16) for field in row[:2])
    sections = check_output(["objdump", "-h", "-j", ".text", elf], text=True)
    [section] = [fields for line in sections.splitlines() if (fields := line.split())[1:2] == [".text"]]
    _, base, _, offset = (int(field, 16) for field in section[2:6])
    return offset + address - base, size


if __name__ == "__main__":
    main()
