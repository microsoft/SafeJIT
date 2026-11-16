#!/usr/bin/env python3
"""Call graph and stack usage of the `safejit-x86_64` binary, for stating specs.

For each function: its own frame (bytes below the caller's RSP at the call, i.e.
the return address, pushes and `sub $n, %rsp`), its direct callees (`call`, and
tail calls `jmp` to another function's entry), whether it calls indirectly, and
its total stack depth (own frame plus the deepest callee; `rec` for functions on
a call-graph cycle).  A spec's stack budget for a function entered with RSP = sp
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

info = {}
for n, f in funcs.items():
    frame, maxf, callees, indirect = 8, 8, set(), False
    for a, t in f['ins']:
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
        maxf = max(maxf, frame)
        m = re.match(r'(call|jmp)\w*\s+([0-9a-f]+) <([^>+]+)>', t)
        if m:
            tgt = int(m.group(2), 16)
            if tgt in entries and entries[tgt] != n:
                callees.add(entries[tgt])
        elif re.match(r'(call|jmp)\w*\s+\*', t):
            if op.startswith('call') or 'rip' not in t:
                indirect = indirect or op.startswith('call')
    info[n] = {'frame': maxf, 'callees': callees, 'indirect': indirect}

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
    sub = [d(w) for w in info[v]['callees']]
    depth[v] = None if None in sub else info[v]['frame'] + max([0] + sub)
    return depth[v]
for v in info: d(v)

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
