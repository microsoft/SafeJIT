#!/usr/bin/env python3
"""Generate SafeJIT/RV/Proc/ISA.lean from the statements of the ISA bridge lemmas.

Every `cycle_X` lemma in the bridge files becomes a constructor `Instr.X` whose
fields are the lemma's instruction fields; its encoding, precondition and
semantics are read off the lemma statement.  `step_instr` is proved by applying
the lemma for every oracle and serving its memory trace.

Usage: python3 proofs/tools/gen_isa.py  (from the repository root)
"""
import glob, re, sys

FILES = ['Bridge.lean', 'BridgeFence.lean'] + sorted(
    p[len('proofs/SafeJIT/RV/Proc/'):] for d in ('BridgeR', 'BridgeI', 'BridgeC', 'BridgeM', 'BridgeMul', 'BridgeF')
    for p in glob.glob(f'proofs/SafeJIT/RV/Proc/{d}/*.lean'))

def binders(s):
    """Split `(a b : T) (h : P) ...` into [(names, type)]."""
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch == '(' and depth == 0:
            cur = ''
        elif ch == ')' and depth == 1:
            names, ty = cur.split(' : ', 1)
            out.append((names.split(), ty.strip()))
        else:
            cur += ch
        depth += (ch == '(') - (ch == ')')
    return out

def split_top(s, sep):
    """Split on `sep` at bracket depth 0."""
    parts, depth, cur, i = [], 0, '', 0
    while i < len(s):
        if depth == 0 and s.startswith(sep, i):
            parts.append(cur); cur = ''; i += len(sep); continue
        ch = s[i]
        depth += ch in '([⟨' and 1 or 0
        depth -= ch in ')]⟩' and 1 or 0
        cur += ch; i += 1
    parts.append(cur)
    return [p.strip() for p in parts]

def strip_parens(s):
    s = s.strip()
    while s.startswith('(') and s.endswith(')'):
        d = 0
        for i, ch in enumerate(s):
            d += (ch == '(') - (ch == ')')
            if d == 0 and i < len(s) - 1:
                return s
        s = s[1:-1].strip()
    return s

def subst_pc(s):
    return re.sub(r'\bpc\b', '(f .PC)', s)

FUNSEM_HEADER = '''
/-! ## Functional semantics

`Instr.next i s fl` is the state after `i` from the abstract state `s`: loads
read the memory's value, and `frflags`/`fsflags` read the accrued flags `fl`,
which the abstract state does not track.  `Instr.sem_next` shows that every
`Sem` step is a `next` step, so proofs can run `next` symbolically. -/

/-- The architectural state a program sees. -/
structure AState where
  pc : Addr
  x : Nat → BitVec 64
  f : Nat → BitVec 64
  mem : Mem
  os : OS

def AState.of (σ : PState) : AState := ⟨σ.regs .PC, gpr σ.regs, fpr σ.regs, σ.mem, σ.os⟩

/-- Write integer register `i` (`x0` stays zero). -/
def updX (x : Nat → BitVec 64) (i : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun j => if j = i ∧ i ≠ 0 then v else x j

/-- Write FP register `i`. -/
def updF (x : Nat → BitVec 64) (i : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun j => if j = i then v else x j

set_option linter.unusedVariables false in
/-- `Instr.Pre` on an abstract state. -/
def Instr.PreA : Instr → AState → Prop'''

FUNSEM_THMS = '''
theorem Instr.preA_of (i : Instr) (σ : PState) (h : i.PreA (AState.of σ)) : i.Pre σ.regs σ.mem := by
  cases i <;> exact h

/-- **Every `Sem` step is a `next` step.** -/
theorem Instr.sem_next (i : Instr) (σ : PState) (r' : Regs) (μ' : Mem)
    (h : i.Sem σ.regs σ.mem r' μ') :
    ∃ fl, i.next (AState.of σ) fl = ⟨r' .PC, gpr r', fpr r', μ', σ.os⟩ := by
  cases i with'''

def parse():
  lemmas = []
  for p in FILES:
      src = open('proofs/SafeJIT/RV/Proc/' + p).read()
      for m in re.finditer(r'theorem cycle_(\w+) (.*?) := by', src, re.S):
          name, stmt = m.group(1), ' '.join(m.group(2).split())
          pre, post = stmt.split(' (htx : TextPC pc) ', 1)
          bs_s, tfin = post.split(' : TFin (fun _ f\' _ evs => ', 1)
          bs = binders(bs_s)
          body, rest = tfin.rsplit(') orc [', 1)
          conj = split_top(body, ' ∧ ')
          assert conj[1] == 'Cfg f\'' and conj[2].startswith("f' .PC = "), (name, conj)
          evs = split_top(conj[0][len('evs = ['):-1], ', ')
          word = strip_parens(split_top(evs[0][len('.read (.AK_ifetch ()) pc 4 '):], ' : ')[0])
          word = strip_parens(word.rsplit(' : BitVec 32', 1)[0])
          pcpost = conj[2][len("f' .PC = "):]
          gpost = strip_parens(conj[4])
          fpost = conj[5]
          assert gpost.startswith("∀ j, gpr f' j = ") and fpost.startswith("∀ j, fpr f' j = "), name
          fields = [(ns, ty) for ns, ty in bs if ns[0] not in ('hda', 'v', 'fl', 'hfl')]
          hyps = {ns[0]: ty for ns, ty in bs if ns[0] in ('hda', 'v', 'fl', 'hfl')}
          mem = None
          if len(evs) == 2:
              e = evs[1]
              if e.startswith('.read akData '):
                  a, n, v = split_top(e[len('.read akData '):], ' ')
                  mem = ('load', a, n)
              else:
                  assert e.startswith('.write '), e
                  a, n, w = split_top(e[len('.write '):], ' ')
                  mem = ('store', a, n, w)
          lemmas.append(dict(name=name, fields=fields, hyps=hyps, word=word, pcpost=pcpost,
                             gpost=gpost, fpost=fpost, mem=mem))
  return lemmas

def fnames(l):
    return ' '.join(n for ns, _ in l['fields'] for n in ns)

def main():
  lemmas = parse()
  out = []
  w = out.append
  w('''/-
# The ISA specification

One constructor of `Instr` per instruction form the binary uses, with the
instruction fields in encoding order; `Instr.encode` gives the 32-bit word,
`Instr.Pre` the precondition on the memory (data accesses naturally aligned, in
range, and permitted), and `Instr.Sem` the effect on `PC`, the integer and FP
registers, and memory.  `step_instr` is the per-instruction rule for the
process: from a `Cfg` state whose `PC` fetches `i.encode` from executable, I-cache-clean text,
one cycle lands in a `Cfg` state related to the old one by `i.Sem`.

Generated by `tools/gen_isa.py` from the ISA bridge lemmas; do not edit.
-/
import SafeJIT.RV.Proc.Step
import SafeJIT.RV.Proc.Bridge
import SafeJIT.Proc.BridgeR
import SafeJIT.Proc.BridgeI
import SafeJIT.Proc.BridgeC
import SafeJIT.Proc.BridgeM
import SafeJIT.Proc.BridgeMul
import SafeJIT.Proc.BridgeF
import SafeJIT.RV.Proc.BridgeFence
import SafeJIT.RV.Proc.Adequacy

namespace SafeJIT.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

inductive Instr where''')
  for l in lemmas:
      w(f'  | {l["name"]} ' + ' '.join(f'({" ".join(ns)} : {ty})' for ns, ty in l['fields']))
  w('')
  w('set_option linter.unusedVariables false in')
  w('/-- The instruction word. -/')
  w('def Instr.encode : Instr → BitVec 32')
  for l in lemmas:
      w(f'  | .{l["name"]} {fnames(l)} => {l["word"]}')
  w('')
  w('set_option linter.unusedVariables false in')
  w('''/-- The precondition of a step: every data access is naturally aligned, in the
data range, and permitted (reads readable, writes readable and writable). -/
def Instr.Pre : Instr → Regs → Mem → Prop''')
  for l in lemmas:
      m = l['mem']
      if m is None:
          rhs = 'True'
      else:
          a = subst_pc(m[1]); n = m[2]
          a = strip_parens(a)
          if m[0] == 'load':
              rhs = f'DataAddr ({a}) {n} ∧ (∃ v, μ.load ({a}) {n} = some v) ∧ μ.readable ({a}) {n}'
          else:
              rhs = f'DataAddr ({a}) {n} ∧ μ.readable ({a}) {n} ∧ μ.writable ({a}) {n}'
      w(f'  | .{l["name"]} {fnames(l)}, f, μ => {rhs}')
  w('')
  w('set_option linter.unusedVariables false in')
  w('''/-- The effect of a step: `PC`, the integer and FP register files, and memory.
Loads read some value `v` that the memory holds; `frflags`/`fsflags` read the
accrued flags `fl`. -/
def Instr.Sem : Instr → Regs → Mem → Regs → Mem → Prop''')
  for l in lemmas:
      m = l['mem']
      memq = "μ' = μ"
      if m and m[0] == 'store':
          memq = f"μ' = μ.store ({strip_parens(subst_pc(m[1]))}) {m[2]} ({strip_parens(subst_pc(m[3]))})"
      core = (f"f' .PC = {subst_pc(l['pcpost'])} ∧ ({subst_pc(l['gpost'])}) ∧ "
              f"({subst_pc(l['fpost'])}) ∧ {memq}")
      if m and m[0] == 'load':
          a = strip_parens(subst_pc(m[1]))
          core = f"∃ v, μ.load ({a}) {m[2]} = some v ∧ {core}"
      if 'fl' in l['hyps']:
          core = f"∃ fl, f .fcsr = fcsrOf fl ∧ {core}"
      w(f"  | .{l['name']} {fnames(l)}, f, μ, f', μ' => {core}")
  w('')
  w('''theorem accessOk_data (μ : Mem) (a : Addr) (n : Nat) :
    accessOk μ akData a n ↔ μ.readable a n := by
  simp [accessOk, akIfetch, akExcl]

/-- **The per-instruction rule.** -/
theorem step_instr (i : Instr) (σ : PState) (hc : Cfg σ.regs) (htx : TextPC (σ.regs .PC))
    (hf : σ.mem.load (σ.regs .PC) 4 = some i.encode) (hx : σ.mem.fetchable (σ.regs .PC) 4)
    (hpre : i.Pre σ.regs σ.mem) :
    wpS σ cycle fun _ σ' => Cfg σ'.regs ∧ σ'.os = σ.os ∧ i.Sem σ.regs σ.mem σ'.regs σ'.mem := by
  have hix := (accessOk_ifetch σ.mem () _ 4).2 hx
  cases i with''')
  for l in lemmas:
      m = l['mem']; h = l['hyps']
      w(f'  | {l["name"]} {fnames(l)} =>')
      extra = ''
      if 'fl' in h:
          w('    obtain ⟨fl, hfl⟩ := hc.fcsr')
          extra = ' fl hfl'
      if m is None:
          w(f'    refine wpS_cycle_of_tfin (fun orc => cycle_{l["name"]} orc σ.regs _ hc rfl htx {fnames(l)}{extra}) ?_')
          w("    rintro f' evs ⟨rfl, hc', hpc', -, hg, hfp⟩")
          sem = "⟨hpc', hg, hfp, rfl⟩"
          if 'fl' in h:
              sem = f"⟨fl, hfl, {sem}⟩"
          w(f"    exact ⟨σ.mem, ⟨hf, hix, rfl⟩, hc', rfl, {sem}⟩")
      elif m[0] == 'load':
          w('    obtain ⟨hda, ⟨v, hv⟩, hr⟩ := hpre')
          w(f'    refine wpS_cycle_of_tfin (fun orc => cycle_{l["name"]} orc σ.regs _ hc rfl htx {fnames(l)} hda v) ?_')
          w("    rintro f' evs ⟨rfl, hc', hpc', -, hg, hfp⟩")
          w("    exact ⟨σ.mem, ⟨hf, hix, hv, (accessOk_data ..).2 hr, rfl⟩, hc', rfl, v, hv, hpc', hg, hfp, rfl⟩")
      else:
          w('    obtain ⟨hda, hr, hw⟩ := hpre')
          w(f'    refine wpS_cycle_of_tfin (fun orc => cycle_{l["name"]} orc σ.regs _ hc rfl htx {fnames(l)} hda) ?_')
          w("    rintro f' evs ⟨rfl, hc', hpc', -, hg, hfp⟩")
          w("    exact ⟨_, ⟨hf, hix, hr, hw, rfl⟩, hc', rfl, hpc', hg, hfp, rfl⟩")
  w('''
/-- No instruction of `Instr` is `ecall`. -/
theorem Instr.encode_ne_ecall (i : Instr) : i.encode ≠ ecallInsn := by
  cases i <;> simp only [Instr.encode, ecallInsn] <;> bv_decide

/-- **The per-instruction rule, as a process step.** -/
theorem stepOK_instr {Inv : PState → Prop} (i : Instr) (σ : PState) (hc : Cfg σ.regs)
    (htx : TextPC (σ.regs .PC)) (hf : σ.mem.load (σ.regs .PC) 4 = some i.encode)
    (hx : σ.mem.fetchable (σ.regs .PC) 4) (hpre : i.Pre σ.regs σ.mem)
    (hinv : ∀ σ', Cfg σ'.regs → σ'.os = σ.os → i.Sem σ.regs σ.mem σ'.regs σ'.mem → Inv σ') :
    StepOK Inv σ := by
  refine .inr ⟨fun ⟨_, he⟩ => i.encode_ne_ecall (Option.some.inj (hf.symm.trans he)), ?_⟩
  exact wpS_mono _ _ _ _ (fun _ σ' ⟨h1, h2, h3⟩ => hinv σ' h1 h2 h3) (step_instr i σ hc htx hf hx hpre)''')
  # ---- functional semantics on an abstract state ----
  def subst_a(e, loadv=None):
      e = subst_pc(e)
      e = e.replace('(f .PC)', 's.pc')
      e = re.sub(r'\bgpr f ', 's.x ', e)
      e = re.sub(r'\bfpr f ', 's.f ', e)
      e = re.sub(r'μ\.', 's.mem.', e)
      if loadv:
          e = re.sub(r'\bv\b', loadv, e)
      return e
  def upd(post, kind):
      reg = 'gpr' if kind == 'x' else 'fpr'
      setter = 'setGpr' if kind == 'x' else 'setFpr'
      if post == f"∀ j, {reg} f' j = {reg} f j":
          return f's.{kind}', None
      pre = f"∀ j, {reg} f' j = {reg} ({setter} f "
      assert post.startswith(pre) and post.endswith(') j'), post
      toks = split_top(post[len(pre):-len(') j')], ' ')
      rd, e = toks[0], ' '.join(toks[1:])
      fn = 'updX' if kind == 'x' else 'updF'
      return f'{fn} s.{kind} {rd} {e}', rd
  w(FUNSEM_HEADER)
  for l in lemmas:
      m = l['mem']
      if m is None:
          rhs = 'True'
      else:
          a = strip_parens(subst_a(m[1])); n = m[2]
          if m[0] == 'load':
              rhs = f'DataAddr ({a}) {n} ∧ (∃ v, s.mem.load ({a}) {n} = some v) ∧ s.mem.readable ({a}) {n}'
          else:
              rhs = f'DataAddr ({a}) {n} ∧ s.mem.readable ({a}) {n} ∧ s.mem.writable ({a}) {n}'
      w(f'  | .{l["name"]} {fnames(l)}, s => {rhs}')
  w('')
  w('set_option linter.unusedVariables false in')
  w('/-- The state after an instruction. -/')
  w('noncomputable def Instr.next : Instr → AState → BitVec 5 → AState')
  for l in lemmas:
      m = l['mem']
      loadv = None
      if m and m[0] == 'load':
          loadv = f'((s.mem.load ({strip_parens(subst_a(m[1]))}) {m[2]}).getD 0)'
      xs, _ = upd(l['gpost'], 'x')
      fs, _ = upd(l['fpost'], 'f')
      mem = 's.mem'
      if m and m[0] == 'store':
          mem = f'(s.mem.store ({strip_parens(subst_a(m[1]))}) {m[2]} ({strip_parens(subst_a(m[3]))}))'
      w(f"  | .{l['name']} {fnames(l)}, s, fl =>")
      w(f"    ⟨{subst_a(l['pcpost'], loadv)}, {subst_a(xs, loadv)}, {subst_a(fs, loadv)}, {mem}, s.os⟩")
  w(FUNSEM_THMS)
  for l in lemmas:
      m = l['mem']; hy = l['hyps']
      _, rdx = upd(l['gpost'], 'x')
      _, rdf = upd(l['fpost'], 'f')
      pat = "⟨hpc, hg, hfp, rfl⟩"
      if m and m[0] == 'load':
          pat = "⟨v, hv, hpc, hg, hfp, rfl⟩"
      fl = '0'
      if 'fl' in hy:
          pat = "⟨fl, -, " + pat[1:]
          fl = 'fl'
      w(f'  | {l["name"]} {fnames(l)} =>')
      w(f'    obtain {pat} := h')
      gx = (f'funext fun j => by rw [hg, gpr_setGpr _ _ _ _ ({rdx.split(".")[0]}).isLt]; rfl'
            if rdx else 'funext fun j => (hg j).symm')
      gf = (f'funext fun j => by rw [hfp, fpr_setFpr _ _ _ _ ({rdf.split(".")[0]}).isLt]; rfl'
            if rdf else 'funext fun j => (hfp j).symm')
      if m and m[0] == 'load':
          w(f'    refine ⟨{fl}, ?_⟩')
          w(f'    simp only [Instr.next, AState.of, hv, Option.getD_some]')
          w(f'    exact (AState.mk.injEq ..).mpr ⟨hpc.symm, {gx}, {gf}, rfl, rfl⟩')
      else:
          w(f'    exact ⟨{fl}, (AState.mk.injEq ..).mpr ⟨hpc.symm, {gx}, {gf}, rfl, rfl⟩⟩')
  w('''
/-- Memory changes only by a store to writable bytes. -/
theorem Instr.sem_mem (i : Instr) (r : Regs) (μ : Mem) (r' : Regs) (μ' : Mem)
    (hp : i.Pre r μ) (h : i.Sem r μ r' μ') :
    μ' = μ ∨ ∃ a n w, μ.writable a n ∧ μ' = μ.store a n w := by
  cases i with''')
  for l in lemmas:
      m = l['mem']; hy = l['hyps']
      pat = "⟨-, -, -, rfl⟩"
      if m and m[0] == 'load':
          pat = "⟨-, -, -, -, -, rfl⟩"
      if 'fl' in hy:
          pat = "⟨-, -, " + pat[1:]
      w(f'  | {l["name"]} {fnames(l)} =>')
      w(f'    obtain {pat} := h')
      if m and m[0] == 'store':
          w('    exact .inr ⟨_, _, _, hp.2.2, rfl⟩')
      else:
          w('    exact .inl rfl')
  w('')
  w('end SafeJIT.Proc')
  open('proofs/SafeJIT/RV/Proc/ISA.lean', 'w').write('\n'.join(out) + '\n')
  print(len(lemmas), 'instructions')

if __name__ == '__main__':
  main()
