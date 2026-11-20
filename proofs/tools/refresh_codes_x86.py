#!/usr/bin/env python3
"""Refresh the byte lists of x86 code proofs from the binary.

Usage: refresh_codes_x86.py ELF [--apply] FILES...

A proof about binary code states its bytes as `def name : List Byte := [0x.., ...]` and places
them with `codeAt 0xADDR#64 name` (or `codeSeg`). After a relink (see remap_x86.py), code that
did not change still holds different `rel32`/`rip`-relative displacements to code or data that
moved. This rewrites each such literal list with the bytes at its address in ELF, reporting how
many bytes changed (a few per displacement; large counts mean the code itself changed).
"""
import re
import sys
from elftools.elf.elffile import ELFFile


def main():
    args = sys.argv[1:]
    apply = '--apply' in args
    files = [f for f in args[1:] if not f.startswith('--')]
    elf = ELFFile(open(args[0], 'rb'))
    segs = [(s['p_vaddr'], s['p_filesz'], s.data()) for s in elf.iter_segments() if s['p_type'] == 'PT_LOAD']

    def read(a, n):
        for va, fs, d in segs:
            if va <= a and a + n <= va + fs:
                return list(d[a - va:a - va + n])
        return None

    srcs = {f: open(f).read() for f in files}
    addr = {}
    use = re.compile(r"\b(?:codeAt|codeSeg) \(?0x([0-9a-fA-F]+)#64\)? ([A-Za-z0-9_.']+)")
    for s in srcs.values():
        for m in use.finditer(s):
            addr.setdefault(m.group(2).split('.')[-1], set()).add(int(m.group(1), 16))
    defre = re.compile(r"(def ([A-Za-z0-9_']+) : List Byte :=\s*)\[([0-9a-fA-Fx,\s]*)\]")
    total = 0
    for f, s in srcs.items():
        def sub(m):
            nonlocal total
            name = m.group(2)
            if name not in addr or len(addr[name]) != 1:
                return m.group(0)
            a = next(iter(addr[name]))
            old = [int(x, 0) for x in m.group(3).replace('\n', ' ').split(',') if x.strip()]
            new = read(a, len(old))
            if new is None or new == old:
                return m.group(0)
            nd = sum(x != y for x, y in zip(old, new))
            total += 1
            print(f'{f}: {name} @ {a:#x}: {nd}/{len(old)} bytes differ')
            rows = [', '.join(f'{b:#04x}' for b in new[i:i + 16]) for i in range(0, len(new), 16)]
            return m.group(1) + '[' + ',\n   '.join(rows) + ']'
        out = defre.sub(sub, s)
        if apply and out != s:
            open(f, 'w').write(out)
    print(f'{total} code lists {"rewritten" if apply else "would change"}', file=sys.stderr)


if __name__ == '__main__':
    main()
