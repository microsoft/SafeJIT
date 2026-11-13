#!/usr/bin/env python3
"""Rewrite hard-coded `.rodata` offsets in the proofs after a relink.

Usage: remap_rodata.py OLD_ELF NEW_ELF [--apply] FILES...

Offsets are mapped old -> new by (1) pairing the `.rodata` references of each
function in both binaries (when the function's reference count is unchanged),
then (2) searching the new `.rodata` for the old bytes with growing context.
Only the following forms are rewritten (the number's base is preserved):
  &rodata+N   postText.drop N   postText.drop (N   roImg_str/roImg_bytes [(pm := pm)] N   tyName_ro N   &_etext#64 + BitVec.ofNat 64 N
`&rodata+N` is relative to the `.rodata` section; the other forms are relative to
`_etext` (the start of `postText`).
"""
import difflib, re, subprocess, sys

def gap(path):
    """`.rodata` start minus `_etext` (= end of `.text`)."""
    h = subprocess.run(['riscv64-linux-gnu-objdump', '-h', path], capture_output=True, text=True).stdout
    t = re.search(r'\.text\s+([0-9a-f]+)\s+([0-9a-f]+)', h)
    return section(path)[0] - (int(t.group(1), 16) + int(t.group(2), 16))

def section(path):
    h = subprocess.run(['riscv64-linux-gnu-objdump', '-h', path], capture_output=True, text=True).stdout
    m = re.search(r'\.rodata\s+([0-9a-f]+)\s+([0-9a-f]+)\s+\S+\s+([0-9a-f]+)', h)
    size, vma, off = (int(m.group(i), 16) for i in (1, 2, 3))
    return vma, open(path, 'rb').read()[off:off + size]

def insns(path, vma, size):
    """Per function: list of (mnemonic, rodata offset or None)."""
    out = subprocess.run(['riscv64-linux-gnu-objdump', '-d', path], capture_output=True, text=True).stdout
    R, cur = {}, None
    for l in out.splitlines():
        m = re.match(r'^[0-9a-f]+ <(.+)>:$', l)
        if m:
            cur = m.group(1); R[cur] = []; continue
        m = re.match(r'^\s*[0-9a-f]+:\s+[0-9a-f]+\s+(\S+)', l)
        if not (m and cur): continue
        r = re.search(r'#\s*([0-9a-f]+)', l); x = int(r.group(1), 16) if r else -1
        R[cur].append((m.group(1), x - vma if vma <= x < vma + size else None))
    return R

def syms(path):
    out = subprocess.run(['riscv64-linux-gnu-nm', '-S', '--defined-only', path], capture_output=True, text=True).stdout
    S = {}
    for l in out.splitlines():
        f = l.split()
        if len(f) == 4: S.setdefault(f[3], (int(f[0], 16), int(f[1], 16)))
    return S

def build_map(old, new):
    ova, ob = section(old); nva, nb = section(new)
    ia, ib = insns(old, ova, len(ob)), insns(new, nva, len(nb))
    M = {}
    for f, A in ia.items():
        B = ib.get(f)
        if not B: continue
        sm = difflib.SequenceMatcher(None, [m for m, _ in A], [m for m, _ in B], autojunk=False)
        for i, j, n in sm.get_matching_blocks():
            for k in range(n):
                x, y = A[i + k][1], B[j + k][1]
                if x is not None and y is not None: M.setdefault(x, {}).setdefault(y, 0); M[x][y] += 1
        ra, rb = [x for _, x in A if x is not None], [y for _, y in B if y is not None]
        if len(ra) == len(rb):
            for x, y in zip(ra, rb): M.setdefault(x, {}).setdefault(y, 0); M[x][y] += 1
    exact = {x: max(c, key=c.get) for x, c in M.items()}
    so, sn = syms(old), syms(new)
    ranges = sorted((a, a + z, n) for n, (a, z) in so.items() if z and n in sn)
    def reloc(bs, w):
        x = int.from_bytes(bs, 'little')
        for a, e, n in ranges:
            if a <= x < e: return ((sn[n][0] + x - a) % (1 << (8 * w))).to_bytes(w, 'little')
        if ova <= x < ova + len(ob):
            r = exact.get(x - ova)
            if r is None:
                so = cstr(ob, x - ova)
                if so is not None:
                    pre = ob[max(0, x - ova - 1):x - ova]
                    hits = [m.start() + len(pre) for m in re.finditer(re.escape(pre + so + b'\0'), nb)]
                    if len(hits) == 1: r = hits[0]
            if r is not None: return (nva + r).to_bytes(w, 'little')
        return bs
    def cstr(b, o):
        e = b.find(b'\0', o)
        return b[o:e] if 0 <= e - o < 256 and all(32 <= c < 127 or c in (9, 10) for c in b[o:e]) else None
    def check(o, n):
        so = cstr(ob, o)
        if so is None or (o > 0 and ob[o - 1] != 0): return True
        return cstr(nb, n) == so
    def cands(o):
        if o in exact: yield exact[o]
        for pre in (0, 4, 8, 16, 32):
            for L in (8, 16, 32, 64, 128):
                s = max(0, o - pre); pat = ob[s:o + L]
                hits = [m.start() + (o - s) for m in re.finditer(re.escape(pat), nb)]
                if len(hits) == 1: yield hits[0]
                if len(hits) <= 1: break
        for w in (4, 8):
            for L in (16, 32, 64, 128):
                if o + L > len(ob): break
                pat = b''.join(reloc(ob[k:k + w], w) for k in range(o, o + L, w))
                hits = [m.start() for m in re.finditer(re.escape(pat), nb)]
                if len(hits) == 1: yield hits[0]
                if len(hits) <= 1: break
        near = sorted((x for x in exact if 0 < abs(x - o) <= 64), key=lambda x: abs(x - o))
        for x in near: yield exact[x] + (o - x)
    def lookup(o):
        for n in cands(o):
            if check(o, n): return n
        so = cstr(ob, o)
        if so: print(f'string {so!r} at {hex(o)} not found', file=sys.stderr)
        return None
    return lookup

PAT = re.compile(r'(&rodata\+|postText\.drop \(?|roImg_(?:str|bytes) (?:\(pm := pm\) )?\(?|tyName_ro |'
                 r'&_etext#64 \+ BitVec\.ofNat 64 \(?|'
                 r'(?:ro_cstr|syntax_error_lit)(?: \([a-z]+ := [a-z]+\))* )(0x[0-9a-f]+|\d+)')
# `ro_cstr`/`syntax_error_lit` offsets only (`--only-lit`), e.g. for files whose other forms are remapped
LIT = re.compile(r'((?:ro_cstr|syntax_error_lit)(?: \([a-z]+ := [a-z]+\))* )(0x[0-9a-f]+|\d+)')

def main():
    a = sys.argv[1:]
    old, new = a[0], a[1]; apply = '--apply' in a
    files = [f for f in a[2:] if f not in ('--apply', '--only-lit')]
    pat = LIT if '--only-lit' in a else PAT
    lookup = build_map(old, new)
    go, gn = gap(old), gap(new)
    bad = 0
    for fn in files:
        src = open(fn).read()
        def rep(m):
            nonlocal bad
            s = m.group(2); o = int(s, 0)
            # only `&rodata+N` is section-relative; the other forms are `_etext`-relative
            rel = m.group(1) != '&rodata+'
            n = lookup(o - go) if rel else lookup(o)
            if n is not None and rel: n += gn
            if n is None:
                bad += 1; print(f'{fn}: no mapping for {s}', file=sys.stderr); return m.group(0)
            ns = hex(n) if s.startswith('0x') else str(n)
            if ns != s: print(f'{fn}: {s} -> {ns}')
            return m.group(1) + ns
        out = pat.sub(rep, src)
        if apply and out != src: open(fn, 'w').write(out)
    sys.exit(1 if bad else 0)

main()
