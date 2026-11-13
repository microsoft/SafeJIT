#!/usr/bin/env python3
"""Rewrite `&fn+0xOFF` code offsets in the proofs after a function's code changed.

Usage: remap_text.py OLD_ELF NEW_ELF [--apply] [--only fn1,fn2] [--set fn+0xOLD=0xNEW,...] FILES...

The instruction streams of each function in both binaries are aligned with difflib
(comparing mnemonics and operands, with addresses and branch targets normalized);
an offset whose instruction is matched maps to the new instruction's offset.
Offsets in unmatched (changed) code are reported and left alone; `--set` gives (or
overrides) the mapping of individual offsets, e.g. after checking the changed code by hand.
All rewriting happens in one pass, so the old and new offsets may overlap.
"""
import difflib, re, subprocess, sys

def funcs(path):
    out = subprocess.run(['riscv64-linux-gnu-objdump', '-d', '--no-show-raw-insn', path],
                         capture_output=True, text=True).stdout
    F, cur, base = {}, None, 0
    for l in out.splitlines():
        m = re.match(r'^([0-9a-f]+) <(.+)>:$', l)
        if m:
            cur, base = m.group(2), int(m.group(1), 16); F[cur] = []; continue
        m = re.match(r'^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$', l)
        if m and cur:
            ops = re.sub(r'\s*#.*$', '', m.group(3))
            ops = re.sub(r'<[^>]*>', '', ops)
            ops = re.sub(r'\b[0-9a-f]{8,}\b', 'A', ops)          # absolute targets
            if m.group(2) in ('lui', 'auipc'): ops = re.sub(r'0x[0-9a-f]+$', 'H', ops)
            if m.group(2) == 'addi' and F[cur] and F[cur][-1][1] in ('lui', 'auipc'):
                ops = re.sub(r'-?\d+$', 'L', ops)
            F[cur].append((int(m.group(1), 16) - base, m.group(2), m.group(2) + ' ' + ops))
    return F

def offmap(A, B):
    sm = difflib.SequenceMatcher(None, [i[2] for i in A], [i[2] for i in B], autojunk=False)
    M, ua, ub = {}, set(range(len(A))), set(range(len(B)))
    def take(i, j, n):
        for k in range(n):
            M[A[i + k][0]] = B[j + k][0]; ua.discard(i + k); ub.discard(j + k)
    for i, j, n in sm.get_matching_blocks(): take(i, j, n)
    # Second pass: the compiler often moves whole basic blocks, which a diff cannot
    # express. Greedily match the longest common runs among the leftover instructions.
    def runs(u):
        r, cur = [], []
        for x in sorted(u):
            if cur and x != cur[-1] + 1: r.append(cur); cur = []
            cur.append(x)
        return r + ([cur] if cur else [])
    while True:
        best = (0,)
        for ra in runs(ua):
            for rb in runs(ub):
                m = difflib.SequenceMatcher(None, [A[x][2] for x in ra], [B[x][2] for x in rb],
                                            autojunk=False).find_longest_match()
                if m.size > best[0]: best = (m.size, ra[m.a], rb[m.b])
        if best[0] < 3: break
        take(best[1], best[2], best[0])
    # past the end (e.g. `fn+len` sentinels)
    if A and B: M.setdefault(A[-1][0] + 4, B[-1][0] + 4)
    return M

def main():
    a = sys.argv[1:]
    old, new = a[0], a[1]; apply = '--apply' in a
    only = None
    if '--only' in a: only = set(a[a.index('--only') + 1].split(','))
    sets = {}
    if '--set' in a:
        for e in a[a.index('--set') + 1].split(','):
            k, v = e.split('=')
            f, o = k.split('+')
            sets[(f, int(o, 16))] = int(v, 16)
    files = [f for i, f in enumerate(a[2:], 2)
             if f not in ('--apply', '--only', '--set') and a[i - 1] not in ('--only', '--set')]
    FA, FB = funcs(old), funcs(new)
    maps = {}
    for f in FA:
        if f in FB and (only is None or f in only) and [i[2] for i in FA[f]] != [i[2] for i in FB[f]]:
            maps[f] = offmap(FA[f], FB[f])
    pat = re.compile(r'&(' + '|'.join(re.escape(f) for f in sorted(maps, key=len, reverse=True)) +
                     r')\+0x([0-9a-f]+)\b') if maps else None
    bad = 0
    for fn in files:
        src = open(fn).read()
        if not pat: continue
        def rep(m):
            nonlocal bad
            f, o = m.group(1), int(m.group(2), 16)
            n = sets.get((f, o), maps[f].get(o))
            if n is None:
                bad += 1; print(f'{fn}: {f}+{hex(o)} is in changed code', file=sys.stderr); return m.group(0)
            if n != o: print(f'{fn}: {f}+{hex(o)} -> {hex(n)}')
            return f'&{f}+{hex(n)}'
        out = pat.sub(rep, src)
        if apply and out != src: open(fn, 'w').write(out)
    sys.exit(1 if bad else 0)

if __name__ == '__main__': main()
