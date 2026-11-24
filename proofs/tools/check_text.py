#!/usr/bin/env python3
"""Check that every word of the binary's .text is `ecall` or `Instr.encode i` for some
`i` (the instruction forms of SafeJIT/RV/Proc/ISA.lean), and report ambiguities.

Usage: python3 proofs/tools/check_text.py safejit-riscv64  (from the repository root)
"""
import os, re, subprocess, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_isa import parse

def patterns():
    pats = []
    for l in parse():
        widths = {n: int(ty.split()[1]) for ns, ty in l['fields'] if ty.startswith('BitVec ')
                  for n in ns}
        parts, total = [], 0
        for tok in reversed(l['word'].split(' ++ ')):
            m = re.fullmatch(r'(0x[0-9a-fA-F]+|\d+)#(\d+)', tok)
            if m:
                w = int(m.group(2)); parts.append((total, w, int(m.group(1), 0)))
            else:
                w = widths[tok]; parts.append((total, w, tok))
            total += w
        assert total == 32, l['name']
        conds = [ty for ns, ty in l['fields'] if not ty.startswith('BitVec ')]
        pats.append((l['name'], parts, conds))
    return pats

def decode(pats, w):
    hits = []
    for name, parts, conds in pats:
        env, ok = {}, True
        for lo, width, v in parts:
            x = (w >> lo) & ((1 << width) - 1)
            if isinstance(v, int):
                ok &= x == v
            else:
                env[v] = x
        for c in conds:
            m = re.fullmatch(r'(\w+) ≠ 0', c)
            assert m, c
            ok &= env[m.group(1)] != 0
        if ok:
            hits.append((name, env))
    return hits

def main(elf):
    out = subprocess.run(['riscv64-linux-gnu-objdump', '-d', '-M', 'no-aliases', elf],
                         capture_output=True, text=True, check=True).stdout
    pats = patterns()
    stats, bad, amb = collections.Counter(), [], []
    for line in out.splitlines():
        m = re.match(r'\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(.*)', line)
        if not m:
            continue
        addr, w = int(m.group(1), 16), int(m.group(2), 16)
        if w == 0x00000073:
            stats['ecall'] += 1; continue
        hits = decode(pats, w)
        if not hits:
            bad.append((addr, w, m.group(3)))
        elif len(hits) > 1:
            amb.append((addr, w, [h[0] for h in hits]))
        else:
            stats[hits[0][0]] += 1
    print(f'{sum(stats.values())} words decoded, {len(bad)} undecoded, {len(amb)} ambiguous, '
          f'{len(stats)} forms used')
    for a, w, t in bad[:20]:
        print(f'  undecoded {a:#x}: {w:08x}  {t}')
    for a, w, ns in amb[:20]:
        print(f'  ambiguous {a:#x}: {w:08x}  {ns}')
    unused = [p[0] for p in pats if p[0] not in stats]
    print('forms not in the binary:', ' '.join(unused))
    return 1 if bad or amb else 0

if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else 'safejit-riscv64'))
