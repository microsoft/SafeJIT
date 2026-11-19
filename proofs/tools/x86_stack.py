#!/usr/bin/env python3
"""Call graph and stack usage of the `safejit-x86_64` binary, for stating specs.

For each function: its own frame (bytes below the caller's RSP at the call, i.e.
the return address, pushes and `sub $n, %rsp`), its direct callees (`call`, and
tail calls `jmp` to another function's entry), whether it calls indirectly, and
its total stack depth (own frame plus the deepest callee; `rec` for functions on
a call-graph cycle).  Depths are per call site: the
frame at the call (by control-flow propagation, see `flow`) plus the callee's depth.
A spec's stack budget for a function entered with RSP = sp
(return address at sp) is `depth - 8` bytes below sp.

Usage: x86_stack.py [binary] [--order] [func ...]
  --order   print functions bottom-up (callees first), in waves
"""
import re, subprocess, sys
from collections import defaultdict

args = [a for a in sys.argv[1:] if not a.startswith('--')]
binary = args[0] if args and '/' in args[0] else 'safejit-x86_64'
want = [a for a in args if a != binary]
order = '--order' in sys.argv

dis = subprocess.run(['objdump', '-d', '--no-show-raw-insn', '-M', 'att', binary],
                     capture_output=True, text=True, check=True).stdout
funcs, cur = {}, None
for line in dis.splitlines():
    m = re.match(r'^([0-9a-f]+) <([^>]+)>:$', line)
    if m:
        cur = m.group(2)
        funcs[cur] = {'addr': int(m.group(1), 16), 'ins': []}
        continue
    m = re.match(r'^\s+([0-9a-f]+):\s+(.*)$', line)
    if m and cur:
        funcs[cur]['ins'].append((int(m.group(1), 16), m.group(2).strip()))
entries = {f['addr']: n for n, f in funcs.items()}

def flow(n, f):
    """The frame (bytes below the caller's RSP, return address included) before each
    instruction, by propagation along the control flow: code laid out after an
    epilogue (e.g. a cold path ending in a jump back) gets the frame of the jumps that
    reach it, not the frame left over from the textual predecessor.  `-fstack-clash-
    protection` probe loops (`lea -N(%rsp),%r11; 1: sub $0x1000,%rsp; orq $0,(%rsp);
    cmp %r11,%rsp; jne 1b`) count as `N` bytes."""
    ins = f['ins']
    pos = {a: i for i, (a, _) in enumerate(ins)}
    fr, r11, warn = {}, {}, []
    def succ(i, frame, r11t):
        a, t = ins[i]
        op = t.split()[0] if t else ''
        if op.startswith('push'):
            frame += 8
        elif op.startswith('pop'):
            frame -= 8
        m = re.match(r'sub\s+\$0x([0-9a-f]+),%rsp', t)
        if m:
            frame += int(m.group(1), 16)
        m = re.match(r'add\s+\$0x([0-9a-f]+),%rsp', t)
        if m:
            frame -= int(m.group(1), 16)
        m = re.match(r'lea\s+-0x([0-9a-f]+)\(%rsp\),%r11$', t)
        if m:
            r11t = frame + int(m.group(1), 16)
        if re.match(r'cmp\s+%r11,%rsp$', t):
            if r11t is None:
                warn.append(f'{a:#x}: probe loop without lea')
            else:
                frame = r11t
            return [(i + 1, frame, r11t)]
        if i > 0 and re.match(r'cmp\s+%r11,%rsp$', ins[i - 1][1]):
            return [(i + 1, frame, r11t)]  # the probe loop's back edge
        if (re.search(r',%rsp$', t) and not re.match(r'(sub|add)\s+\$0x', t)) or op == 'leave':
            warn.append(f'{a:#x}: untracked RSP update `{t}`')
        out = []
        if op.startswith('ret') or op in ('ud2', 'hlt'):
            return out
        m = re.match(r'(j\w+)\s+([0-9a-f]+) <', t)
        if m:
            tgt = int(m.group(2), 16)
            if tgt in pos:
                out.append((pos[tgt], frame, r11t))
            if m.group(1) == 'jmp':
                return out
        if op == 'jmp':  # indirect jump
            return out
        if i + 1 < len(ins):
            out.append((i + 1, frame, r11t))
        return out
    def run(seeds):
        work = list(seeds)
        while work:
            i, frame, r11t = work.pop()
            if i in fr:
                if fr[i] != frame:
                    warn.append(f'{ins[i][0]:#x}: frames {fr[i]} and {frame} meet')
                    if frame <= fr[i]:
                        continue
                else:
                    continue
            fr[i], r11[i] = frame, r11t
            work.extend(succ(i, frame, r11t))
    run([(0, 8, None)])
    # jump-table targets: the frame of the function's indirect jumps
    ij = [fr[i] for i in fr if re.match(r'jmp\w*\s+\*', ins[i][1]) and 'rip' not in ins[i][1]]
    pad = re.compile(r'(nop|xchg\s+%ax,%ax|data16|cs nop|int3)')
    while True:
        rest = [i for i in range(len(ins)) if i not in fr and not pad.match(ins[i][1])]
        if not rest:
            break
        if ij:
            seed = max(ij)
        else:
            seed = max(fr.values())
            warn.append(f'{ins[rest[0]][0]:#x}: unreachable code, assuming frame {seed}')
        run([(rest[0], seed, None)])
    return fr, warn

info = {}
for n, f in funcs.items():
    fr, warn = flow(n, f)
    maxf, callees, indirect, calls = 8, set(), False, []
    for i, (a, t) in enumerate(f['ins']):
        op = t.split()[0] if t else ''
        frame = fr.get(i, 8)
        maxf = max(maxf, frame)
        m = re.match(r'(call|j\w+)\s+([0-9a-f]+) <([^>+]+)>', t)
        if m:
            tgt = int(m.group(2), 16)
            if tgt in entries and entries[tgt] != n:
                callees.add(entries[tgt])
                # a tail jump reuses the return address
                calls.append((frame if op.startswith('call') else frame - 8, entries[tgt]))
        elif re.match(r'(call|jmp)\w*\s+\*', t):
            if op.startswith('call') or 'rip' not in t:
                indirect = indirect or op.startswith('call')
    info[n] = {'frame': maxf, 'callees': callees, 'indirect': indirect, 'calls': calls, 'warn': warn}

# Tarjan SCCs for recursion
idx, low, st, on, sccs, c = {}, {}, [], set(), [], [0]
sys.setrecursionlimit(10000)
def tarjan(v):
    idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
    for w in info[v]['callees']:
        if w not in idx:
            tarjan(w); low[v] = min(low[v], low[w])
        elif w in on:
            low[v] = min(low[v], idx[w])
    if low[v] == idx[v]:
        comp = []
        while True:
            w = st.pop(); on.discard(w); comp.append(w)
            if w == v: break
        sccs.append(comp)
for v in info:
    if v not in idx: tarjan(v)
rec = set()
for comp in sccs:
    if len(comp) > 1 or comp[0] in info[comp[0]]['callees']:
        rec |= set(comp)

depth = {}
def d(v):
    if v in depth: return depth[v]
    if v in rec: depth[v] = None; return None
    sub = [(fc, d(w)) for fc, w in info[v]['calls']]
    depth[v] = None if any(x is None for _, x in sub) else max([info[v]['frame']] + [fc + x for fc, x in sub])
    return depth[v]
for v in info: d(v)
for v in info:
    for w in info[v]['warn']:
        print(f'warning: {v}: {w}', file=sys.stderr)

def show(v):
    i = info[v]
    dep = 'rec' if v in rec else ('?' if depth[v] is None else str(depth[v]))
    print(f"{v:28} {funcs[v]['addr']:#x} frame={i['frame']:<5} depth={dep:<5}"
          f"{' INDIRECT' if i['indirect'] else ''} -> {' '.join(sorted(i['callees']))}")

if order:
    # waves: a function is ready once all callees outside its SCC are done
    comp_of = {v: k for k, comp in enumerate(sccs) for v in comp}
    done, wave = set(), 0
    while len(done) < len(sccs):
        ready = [k for k, comp in enumerate(sccs) if k not in done and all(
            comp_of[w] in done or comp_of[w] == k for v in comp for w in info[v]['callees'])]
        print(f'--- wave {wave}')
        for k in ready:
            for v in sorted(sccs[k]): show(v)
        done |= set(ready); wave += 1
else:
    for v in (want or sorted(info, key=lambda v: funcs[v]['addr'])):
        show(v)
