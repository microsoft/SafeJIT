#!/usr/bin/env python3
"""Rewrite `N _ foo_img` / `N (str) foo_img` call arguments so N matches foo_img's `postText.drop`."""
import re, sys, glob
files = glob.glob('proofs/SafeJIT/**/*.lean', recursive=True)
drops = {}
for f in files:
    for m in re.finditer(r'theorem (\w+_img)\s*:\s*\(postText\.drop (\d+)\)', open(f).read()):
        drops[m.group(1)] = m.group(2)
pat = re.compile(r'\b(\d+) (_|\((?:[^()"]|"[^"]*")*\)) (\w+_img)\b')
apply = '--apply' in sys.argv
for f in files:
    s = open(f).read()
    def rep(m):
        n, mid, nm = m.groups()
        if nm in drops and drops[nm] != n:
            print(f'{f}: {nm} {n} -> {drops[nm]}')
            return f'{drops[nm]} {mid} {nm}'
        return m.group(0)
    t = pat.sub(rep, s)
    if apply and t != s:
        open(f, 'w').write(t)
