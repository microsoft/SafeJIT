#!/usr/bin/env python3
"""Rewrite literal code addresses (`⟨0x4000....#64` and `then/else 0x....#64`) after a relink.

Usage: remap_pc.py OLD_ELF NEW_ELF [--apply] FILES...
Each literal is resolved to `fn+off` in OLD, mapped with remap_text's alignment, and
rewritten to the new absolute address."""
import re, subprocess, sys, os
sys.path.insert(0, os.path.dirname(__file__))
from remap_text import offmap

def funcs_abs(path):
    out = subprocess.run(['riscv64-linux-gnu-objdump', '-d', '--no-show-raw-insn', path],
                         capture_output=True, text=True).stdout
    from remap_text import funcs
    F = funcs(path); B = {}
    for l in out.splitlines():
        m = re.match(r'^([0-9a-f]+) <(.+)>:$', l)
        if m: B[m.group(2)] = int(m.group(1), 16)
    return F, B

def main():
    a = sys.argv[1:]; apply = '--apply' in a
    files = [f for f in a[2:] if f != '--apply']
    FA, BA = funcs_abs(a[0]); FB, BB = funcs_abs(a[1])
    rng = sorted((BA[f], BA[f] + (FA[f][-1][0] + 4 if FA[f] else 0), f) for f in FA)
    cache = {}
    def mp(addr):
        for lo, hi, f in rng:
            if lo <= addr <= hi:
                if f not in FB: return None
                if f not in cache: cache[f] = offmap(FA[f], FB[f])
                o = cache[f].get(addr - lo)
                return None if o is None else BB[f] + o
        return None
    pat = re.compile(r'(⟨|then |else |= )0x([0-9a-f]+)#64(?! : Addr)')
    bad = 0
    for fn in files:
        src = open(fn).read()
        def rep(m):
            nonlocal bad
            o = int(m.group(2), 16)
            if not rng[0][0] <= o <= rng[-1][1]: return m.group(0)
            n = mp(o)
            if n is None:
                bad += 1; print(f'{fn}: {hex(o)} unmapped', file=sys.stderr); return m.group(0)
            if n != o: print(f'{fn}: {hex(o)} -> {hex(n)}')
            return f'{m.group(1)}{hex(n)}#64'
        out = pat.sub(rep, src)
        if apply and out != src: open(fn, 'w').write(out)
    sys.exit(1 if bad else 0)

if __name__ == '__main__': main()
