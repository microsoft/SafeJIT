#!/usr/bin/env python3
"""Fix Sail Lean-backend output for the x86 model (tools/regen_model_x86.sh).

  - `field := ← if c then a else b` in a record update does not parse; it is
    made `field := (← (if c then a else b))` (a plain `(← if ...)` makes the
    `do` elaborator of Lean 4.32 fail on a join point);
  - an implicit size used by no argument type (`{vl : _}`, from
    `implicit('vl)`) has no inferable type; sizes are `Nat`;
  - the fields of a structure instance must not start left of its first
    field, which the pretty printer's line breaks violate: the instance's
    continuation lines are shifted right;
  - the root module imports only what the register initialisation needs;
    fetch_execute (step, and through it the instruction set) is imported too;
  - the root's executable `main` (for the model's dummy Sail `main`) needs
    a `PaToNat` instance the Arch instance lacks; it is dropped.

Usage: fix_lean_x86.py OUT   (OUT: the Lean_X86 directory)
"""
import glob
import re
import sys


def code_mask(t):
    """mask[i] is True where t[i] is code (not in a comment or string)."""
    mask = [True] * len(t)
    i, n, depth = 0, len(t), 0
    while i < n:
        if t.startswith("/-", i):
            j, d = i + 2, 1
            while j < n and d:
                if t.startswith("/-", j):
                    d, j = d + 1, j + 2
                elif t.startswith("-/", j):
                    d, j = d - 1, j + 2
                else:
                    j += 1
            for k in range(i, j):
                mask[k] = False
            i = j
        elif t.startswith("--", i):
            j = t.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                mask[k] = False
            i = j
        elif t[i] == '"':
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == "\\" else 1
            for k in range(i, j + 1):
                mask[k] = False
            i = j + 1
        else:
            i += 1
    return mask


def matching(t, mask, i):
    """Index of the bracket closing the one at i."""
    depth = 0
    for j in range(i, len(t)):
        if not mask[j]:
            continue
        if t[j] in "([{":
            depth += 1
        elif t[j] in ")]}":
            depth -= 1
            if depth == 0:
                return j
    raise ValueError(f"unbalanced bracket at {i}")


def col(t, i):
    return i - (t.rfind("\n", 0, i) + 1)


def first_field(t, mask, i, j):
    """Column of the first field of the structure instance t[i..j], or None."""
    depth, k, with_end, is_struct = 0, i + 1, None, False
    while k < j:
        if mask[k]:
            c = t[k]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif depth == 0 and t.startswith(" with", k) and t[k + 5] in " \n":
                with_end, is_struct = k + 5, True
                break
            elif depth == 0 and t.startswith(":=", k):
                is_struct = True
                break
        k += 1
    if not is_struct:
        return None
    k = with_end if with_end is not None else i + 1
    while t[k] in " \n":
        k += 1
    return col(t, k)


def fix_layout(t):
    # Shifting only moves text right, so instances before a fixed one stay fixed.
    start = 0
    while True:
        mask = code_mask(t)
        for i in range(start, len(t)):
            if t[i] != "{" or not mask[i]:
                continue
            j = matching(t, mask, i)
            if "\n" not in t[i:j]:
                continue
            fc = first_field(t, mask, i, j)
            if fc is None:
                continue
            starts = [m.end() for m in re.finditer("\n", t[i:j])]
            starts = [i + s for s in starts if t[i + s : i + s + 1] not in ("\n", "")]
            indent = min(len(t[s:]) - len(t[s:].lstrip(" ")) for s in starts)
            if indent >= fc:
                continue
            pad = " " * (fc - indent)
            for s in reversed(starts):
                t = t[:s] + pad + t[s:]
            start = i
            break
        else:
            return t


def fix_file(t):
    t = re.sub(r"\{([A-Za-z_][A-Za-z0-9_']*) : _\}", r"{\1 : Nat}", t)
    while (i := t.find(":= ← if ")) >= 0:
        j, depth = i + 3, 0
        while depth > 0 or t[j] not in ",}":
            depth += (t[j] in "([{") - (t[j] in ")]}")
            j += 1
        t = t[:i] + ":= (← (" + t[i + 5 : j].rstrip() + "))" + t[j:]
    return fix_layout(t)


def main(out):
    for p in glob.glob(f"{out}/LeanX86/*.lean"):
        s = open(p).read()
        t = fix_file(s)
        if t != s:
            open(p, "w").write(t)
    p = f"{out}/LeanX86.lean"
    s = open(p).read()
    imp = "import LeanX86.FetchExecute\n"
    if imp not in s:
        s = s.replace("import LeanX86.JuicySplice\n", "import LeanX86.JuicySplice\n" + imp, 1)
        assert imp in s, "root module imports changed; update tools/fix_lean_x86.py"
    main = "\ndef main (_ : List String) : IO UInt32 := do\n"
    if main in s:
        s = s[: s.index(main)] + "\n"
    open(p, "w").write(s)


if __name__ == "__main__":
    main(sys.argv[1])
