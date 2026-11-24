#!/usr/bin/env python3
"""Report the instructions of an x86-64 binary that no bridge lemma covers.

Every `cycle` lemma in SafeJIT/X86/*.lean lists its instruction fetches as
`.read (.AK_ifetch ()) (pc + k) n v` events, where `v` is a literal byte or a
variable, and constrains the variables with hypotheses such as
`(hb : b.extractLsb' 6 2 = 3#2)`, `b.extractLsb' 0 3 ≠ 4#3` or
`¬(s.extractLsb' 3 3 = 4#3 ∧ x.extractLsb' 1 1 = 0#1)`. An instruction is
covered if some lemma's fetches spell exactly its bytes and the bytes satisfy
those constraints. Other hypotheses (runtime facts such as `Canonical ...`) are
ignored, so this is a syntactic check of encodings, not of the lemmas' side
conditions.

Usage (from the repository root): python3 proofs/tools/x86/coverage.py safejit-x86_64 [-v]
"""
import collections, glob, re, subprocess, sys

LIT = r"(0x[0-9a-f]+|0b[01]+|\d+)#(\d+)"
EXT = r"([a-z]\w*)\.extractLsb' (\d+) (\d+)"


def lit(s):
    return int(s, 0)


def parse_lemmas(paths):
    lemmas = []
    for path in paths:
        src = open(path).read()
        for m in re.finditer(r"^theorem (\S+)(.*?):= by", src, re.S | re.M):
            name, stmt = m.group(1), m.group(2)
            fetch = {}
            for off, n, v in re.findall(
                    r"\.read \(\.AK_ifetch \(\)\) (?:\(pc \+ (\d+)\)|pc) (\d) ([^,\]\s]+)", stmt):
                off = int(off or 0)
                lm = re.fullmatch(LIT, v)
                fetch[off] = (int(n), ('lit', lit(lm.group(1))) if lm else ('var', v))
            if not fetch:
                continue
            offs = sorted(fetch)
            length = offs[-1] + fetch[offs[-1]][0]
            if [o for o in offs] != _contiguous(fetch):
                print(f"warning: {name}: non-contiguous fetches", file=sys.stderr)
                continue
            binders = re.split(r"\)\s*:\s*\n", stmt, maxsplit=1)[0]
            neg = []
            for g in re.findall(rf"¬\({EXT} = {LIT} ∧ {EXT} = {LIT}\)", binders):
                neg.append(((g[0], int(g[1]), int(g[2]), lit(g[3])), (g[5], int(g[6]), int(g[7]), lit(g[8]))))
            binders = re.sub(r"¬\([^)]*\)", "", binders)
            cons = [(v, int(lo), int(w), op, lit(c))
                    for v, lo, w, op, c, _ in re.findall(rf"{EXT} (=|≠) {LIT}", binders)]
            lemmas.append(dict(name=name, file=path, fetch=fetch, len=length, cons=cons, neg=neg))
    return lemmas


def _contiguous(fetch):
    out, o = [], 0
    while o in fetch:
        out.append(o)
        o += fetch[o][0]
    return out


def matches(lem, bs):
    if lem['len'] != len(bs):
        return False
    env = {}
    for off, (n, (kind, v)) in lem['fetch'].items():
        val = int.from_bytes(bs[off:off + n], 'little')
        if kind == 'lit':
            if n != 1 or val != v:
                return False
        elif env.setdefault(v, val) != val:
            return False
    field = lambda v, lo, w: (env[v] >> lo) & ((1 << w) - 1)
    for v, lo, w, op, c in lem['cons']:
        if v not in env:
            continue
        if (field(v, lo, w) == c) != (op == '='):
            return False
    for a, b in lem['neg']:
        if all(t[0] in env for t in (a, b)) and \
                field(*a[:3]) == a[3] and field(*b[:3]) == b[3]:
            return False
    return True


def instructions(binary):
    out = subprocess.run(['objdump', '-d', '-w', binary], capture_output=True, text=True,
                         check=True).stdout
    fn = None
    for line in out.splitlines():
        m = re.match(r"[0-9a-f]+ <(.*)>:", line)
        if m:
            fn = m.group(1)
            continue
        m = re.match(r"\s+([0-9a-f]+):\t((?:[0-9a-f]{2} )+)\s*\t?(.*)", line)
        if m:
            yield int(m.group(1), 16), bytes.fromhex(m.group(2).replace(' ', '')), \
                re.sub(r"\s+", " ", m.group(3)).strip(), fn


# `syscall` is executed by the process language (`syscallStep`), not by a
# bridge lemma.
SYSCALL = bytes([0x0F, 0x05])


def main():
    binary = sys.argv[1]
    verbose = '-v' in sys.argv
    lemmas = parse_lemmas(sorted(glob.glob('proofs/SafeJIT/X86/*.lean')))
    by_key = collections.defaultdict(list)
    for lem in lemmas:
        first = lem['fetch'][0][1]
        by_key[(lem['len'], first[1] if first[0] == 'lit' else None)].append(lem)
    cache, uncovered, total = {}, collections.defaultdict(list), 0
    for addr, bs, text, fn in instructions(binary):
        total += 1
        if bs == SYSCALL:
            cache[bs] = 'syscallStep (Lang.lean)'
        if bs not in cache:
            cands = by_key[(len(bs), bs[0])] + by_key[(len(bs), None)]
            cache[bs] = next((l['name'] for l in cands if matches(l, bs)), None)
        if cache[bs] is None:
            uncovered[bs].append((addr, text, fn))
    n = sum(len(v) for v in uncovered.values())
    print(f"{len(lemmas)} lemmas; {total} instructions, {n} uncovered "
          f"({len(uncovered)} distinct encodings)")
    for bs, occ in sorted(uncovered.items(), key=lambda kv: -len(kv[1])):
        fns = sorted({f for _, _, f in occ})
        print(f"{len(occ):5d}  {bs.hex(' '):32s} {occ[0][1]:40s} {', '.join(fns[:4])}"
              + (' ...' if len(fns) > 4 else ''))
        if verbose:
            for a, t, f in occ:
                print(f"         {a:#x} {f}")


if __name__ == '__main__':
    main()
