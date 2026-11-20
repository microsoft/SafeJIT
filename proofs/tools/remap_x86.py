#!/usr/bin/env python3
"""Rewrite the absolute addresses in the x86 proofs after a relink of `safejit-x86_64`.

Usage: remap_x86.py OLD_ELF NEW_ELF [--apply] [--show] FILES...

Hex literals `0x…` (and the decimal literals listed in DEC) that lie in OLD's loaded
segments are mapped to NEW:
* the start/end of a segment maps to the start/end of the same segment;
* text and read-only data inside (or at the end of) a symbol map relative to the symbol
  of the same name, which must have the same size;
* other read-only data (string literals) map by their bytes, with growing context until the
  match in NEW is unique;
* data and `.bss` map relative to the start of the data segment.
Code whose function changed is not handled here (see `remap_x86_text.py`): such addresses are
reported and left alone. Values in SIZES look like addresses but are lengths.
"""
import re, struct, subprocess, sys

SIZES = range(0x4000000, 0x4030000)  # .bss / heap lengths
DEC = {4288512}                      # decimal literals that are addresses


def segs(path):
    b = open(path, 'rb').read()
    phoff = struct.unpack_from('<Q', b, 0x20)[0]
    n = struct.unpack_from('<H', b, 0x38)[0]
    r = []
    for i in range(n):
        ty, fl, off, va, _, fs, ms, _ = struct.unpack_from('<IIQQQQQQ', b, phoff + 56 * i)
        if ty == 1:
            r.append(dict(va=va, fs=fs, ms=ms, x=bool(fl & 1), w=bool(fl & 2), data=b[off:off + fs]))
    return r


def syms(path):
    out = subprocess.run(['nm', '-n', '-S', path], capture_output=True, text=True).stdout
    d = {}
    for l in out.splitlines():
        f = l.split()
        if len(f) == 4:
            d.setdefault(f[3], (int(f[0], 16), int(f[1], 16)))
    return d


class Map:
    def __init__(self, old, new):
        self.So, self.Sn = segs(old), segs(new)
        assert len(self.So) == len(self.Sn)
        self.Yo, self.Yn = syms(old), syms(new)
        self.cache, self.bad = {}, {}

    def seg(self, a):
        for i, s in enumerate(self.So):
            if s['va'] <= a <= s['va'] + s['ms']:
                return i
        return None

    def sym(self, a, i):
        so = self.So[i]
        best = None
        for name, (v, sz) in self.Yo.items():
            if so['va'] <= v and v <= a and (a < v + sz or (a == v + sz and sz)) and \
                    (best is None or v > best[1]):
                best = (name, v, sz)
        return best

    def text_sym(self, a, i):
        """The function containing `a` (or whose padding it is in)."""
        so = self.So[i]
        best = None
        for name, (v, sz) in self.Yo.items():
            if so['va'] <= v <= a < so['va'] + so['fs'] and (best is None or v > best[1]):
                best = (name, v, sz)
        return best

    def reloc(self, start, bs):
        """`bs` (old bytes at `start`) with its aligned qwords that point into the text mapped."""
        bs = bytearray(bs)
        tx = next(s for s in self.So if s['x'])
        for p in range((-start) % 8, len(bs) - 7, 8):
            v = struct.unpack_from('<Q', bs, p)[0]
            if tx['va'] <= v < tx['va'] + tx['fs']:
                r = self.map(v)
                if r is not None:
                    struct.pack_into('<Q', bs, p, r)
        return bytes(bs)

    def by_bytes(self, a, i):
        so, sn = self.So[i], self.Sn[i]
        o, ob, nb = a - so['va'], so['data'], sn['data']
        nul = ob.find(b'\0', o)
        ends = ([nul + 1 - o] if 0 <= nul < o + 64 else []) + [8, 16, 32, 64]
        for k in range(0, 64, 1):
            for m in ends:
                if o - k < 0 or o + m > len(ob):
                    continue
                for pat in (ob[o - k:o + m], self.reloc(a - k, ob[o - k:o + m])):
                    hits = [h.start() for h in re.finditer(re.escape(pat), nb)]
                    if len(hits) == 1:
                        return sn['va'] + hits[0] + k
        return None

    def __call__(self, a):
        if a in self.cache:
            return self.cache[a]
        r = self.map(a)
        self.cache[a] = r
        return r

    def map(self, a):
        if a in SIZES:
            return None
        i = self.seg(a)
        if i is None:
            return None
        so, sn = self.So[i], self.Sn[i]
        if a == so['va']:
            return sn['va']
        if a == so['va'] + so['fs']:
            return sn['va'] + sn['fs']
        if a == so['va'] + so['ms']:
            return sn['va'] + sn['ms']
        if so['w']:
            return a - so['va'] + sn['va']
        s = self.text_sym(a, i) if so['x'] else self.sym(a, i)
        if s and s[0] in self.Yn and self.Yn[s[0]][1] == s[2]:
            return self.Yn[s[0]][0] + a - s[1]
        if not so['x']:
            r = self.by_bytes(a, i)
            if r is not None:
                return r
        self.bad[a] = s[0] if s else '?'
        return None


def main():
    args = sys.argv[1:]
    apply, show = '--apply' in args, '--show' in args
    files = [f for f in args[2:] if not f.startswith('--')]
    M = Map(args[0], args[1])
    hexre = re.compile(r'\b0x([0-9a-fA-F]+)\b')
    # --dec: every 7-digit decimal (an address in the image) instead of just DEC
    decre = re.compile(r'\b(4[0-9]{6})\b' if '--dec' in args else
                       r'\b(' + '|'.join(str(d) for d in DEC) + r')\b')
    changed = 0
    for f in files:
        src = open(f).read()

        def hx(m):
            a = int(m.group(1), 16)
            r = M(a)
            if r is None or r == a:
                return m.group(0)
            return hex(r)

        def dc(m):
            if not 0x400000 <= int(m.group(1)) < 0x4a00000:
                return m.group(0)
            r = M(int(m.group(1)))
            return m.group(0) if r is None else str(r)
        out = decre.sub(dc, src if '--dec-only' in args else hexre.sub(hx, src))
        if out != src:
            changed += 1
            if apply:
                open(f, 'w').write(out)
    if show:
        for a in sorted(M.cache):
            if M.cache[a] is not None and M.cache[a] != a:
                print(f'{a:#x} -> {M.cache[a]:#x}')
    for a, s in sorted(M.bad.items()):
        print(f'unmapped {a:#x} ({s})', file=sys.stderr)
    print(f'{changed} files {"rewritten" if apply else "would change"}', file=sys.stderr)


if __name__ == '__main__':
    main()
