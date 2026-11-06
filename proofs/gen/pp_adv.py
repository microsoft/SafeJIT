import re, sys
DIS = '/home/gabrielebner/.copilot/session-state/9f06eade-1c9c-4e2a-97e6-0c3066ae0fdd/files/pp.dis'
ins = {}
order = []
for line in open(DIS):
    m = re.match(r'\s+([0-9a-f]+):\s+(\S+)\s*([^#<]*)', line)
    if m:
        pc = int(m.group(1), 16); ins[pc] = (m.group(2), m.group(3).strip()); order.append(pc)

# site, end, clobber list, extras [(prop, proof)], extra resources
SITES = [
  (0x40001864, 0x400018e4, '1 :: callerSaved', [('w 10 = x 10', 'rw [← hw]; sl_simp; exact h8'), ('w 11 = v 18', 'rw [← hw]; sl_simp')], False),
  (0x40001918, 0x4000199c, '1 :: 18 :: callerSaved', [('w 10 = x 10', 'rw [← hw]; sl_simp; exact h8'), ('w 11 = v 18', 'rw [← hw]; sl_simp'), ('w 18 = 0', 'rw [← hw]; sl_simp')], False),
  (0x40001a24, 0x40001a98, '1 :: callerSaved', [], False),
  (0x40001ae4, 0x400019a0, '1 :: callerSaved', [], False),
  (0x40001b5c, 0x40001bdc, '1 :: callerSaved', [('w 10 = x 10', 'rw [← hw]; sl_simp; exact h8'), ('w 11 = v 18', 'rw [← hw]; sl_simp')], False),
  (0x40001c48, 0x400017b4, '1 :: 18 :: callerSaved', [('w 18 = 3#64', 'rw [← hw]; sl_simp')], False),
  (0x40001cc4, 0x40001d40, '1 :: callerSaved', [('w 10 = v 18', 'rw [← hw]; sl_simp'), ('w 11 = v 21', 'rw [← hw]; sl_simp')], False),
  (0x40001d54, 0x40001dcc, '1 :: callerSaved', [], False),
  (0x40001ffc, 0x40002080, '1 :: 21 :: callerSaved', [('w 21 = s', 'rw [← hw]; sl_simp'), ('w 15 = cnt.signExtend 64', 'rw [← hw]; sl_simp')], True),
]

def side(h):
    return f'  all_goals try (rw [{h}]; bv_omega)'

def gen(site, end, L, extras, fsx):
    if site == 0x40001d54:
        extras = extras + [("g' 10 = g 8", None)]
    out = []
    pcs = [p for p in order if p >= site]
    # find instructions from site to end (following straight-line; stop when reaching end or after a j)
    seq = []
    for p in pcs:
        if p == end: break
        seq.append(p)
        if ins[p][0] == 'j': break
    ex = ' ∧ '.join([e for e, _ in extras]) or 'True'
    fsp = ''
    fsr = ''
    fsa = ''
    if fsx:
        fsp = ' {cnt : BitVec 32}'
        fsr = 'ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ ptsN (s + 24656#64) (.own 1) rwPerm 4 cnt -∗\n      '
        fsa = 'ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ ptsN (s + 24656#64) (.own 1) rwPerm 4 cnt -∗\n        '
    a0 = ins[site][1].endswith('(a0)')
    h10 = ' (h10 : v 10 = x 10)' if a0 else ''
    name = f'pp_adv_{site:x}'[:-0] if False else f'pp_adv{site & 0xffff:x}'
    out.append('set_option maxHeartbeats 32000000 in')
    if fsx: out.append('set_option maxRecDepth 200000 in')
    out.append(f'/-- `{site:x}`: the inline `advance(c)`, up to `{end:x}`. -/')
    out.append(f'theorem {name} {{v g : Nat → BitVec 64}} {{o : Nat}} {{ln : BitVec 32}} {{t2 : Tok}}{fsp}')
    out.append(f'    (R : PPR x v){h10}{" (hals : s.toNat % 8 = 0)" if fsx else ""} :')
    out.append(f'    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ ppLo x n -∗ tokW (x 2 - 160) -∗')
    out.append(f'      (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗')
    out.append(f'      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ {fsr}')
    out.append(f'      (∀ w g\', ⌜Clobbers v w ({L}) ∧ FKeep g g\' ∧ {ex}⌝ -∗ ppLo x n -∗')
    out.append(f'        tokW (x 2 - 160) -∗ (∃ a, sv (x 2 - 112) a) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗')
    out.append(f'        {fsa}WP (AExpr.run ⟨0x{end:x}#64, w, g\'⟩) {{{{ Φ }}}}) -∗')
    out.append(f'      WP (AExpr.run ⟨0x{site:x}#64, v, g⟩) {{{{ Φ }}}} := by')
    out.append('  obtain ⟨hR, h2, h8⟩ := R')
    out.append('  have hv0 : v 0 = 0 := (hR 0 (by decide)).trans hx0')
    out.append('  have hv3 : v 3 = gpAddr := (hR 3 (by decide)).trans hgp')
    out.append('  have h1 := ppW_ge n')
    fsi = ' HF HK' if fsx else ''
    out.append(f'  iintro #HC #HΦ #Hb Hlo H6 ⟨%a48, S48⟩ HW HV HL ⟨%c0, %c1, %c2, %c3, %c4, %c5, C0, C1, C2, C3, C4, C5⟩ HN{fsi} K')
    out.append('  ihave #HR := cCtx_rt $$ HC')
    out.append('  ihave #Hc := rtCtx_code $$ HR')
    out.append('  ihave ⟨%ht2, N0, N1, N2, N3, N4, N5, ND⟩ := tokAt_eq.1 $$ HN')
    i = 0
    while True:
        p = seq[i]; op, args = ins[p]; i += 1
        if op == 'jal': break
        m = re.match(r'(\w+),(-?\d+)\((\w+)\)', args)
        if op == 'ld' and m:
            off = int(m.group(2)); out.append(f'  sl_step Hc with N{(off-80)//8}')
            out.append(side('h10' if m.group(3) == 'a0' else 'h8'))
        elif op == 'sd' and m:
            off = int(m.group(2)); out.append(f'  sl_step Hc with C{(off-32)//8}'); out.append(side('h8'))
        else:
            out.append('  sl_step Hc')
    out.append('  sl_step Hc')
    ret = p + 4
    out.append('  sl_regs u hu')
    out.append('  have u0 : u 0 = 0 := by rw [← hu]; sl_simp; try exact hv0')
    out.append('  have u3 : u 3 = gpAddr := by rw [← hu]; sl_simp; exact hv3')
    out.append('  have u2 : u 2 = x 2 - 160 := by rw [← hu]; sl_simp; exact h2')
    out.append('  have u10 : u 10 = x 2 - 160 := by rw [← hu]; sl_simp; exact h2')
    out.append('  have u11 : u 11 = x 10 := by rw [← hu]; sl_simp; exact h8')
    out.append('  have u8 : u 8 = x 10 := by rw [← hu]; sl_simp; exact h8')
    out.append(f'  have u1 : u 1 = 0x{ret:x}#64 := by rw [← hu]; sl_simp')
    out.append('  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))')
    out.append('  ihave ⟨Hlo, Hs⟩ := (pp_carve 192 (by omega) hsl).1 $$ Hlo')
    fsk = ' HF HK' if fsx else ''
    out.append('  iapply lex_spec (x := u) (f := g) u0 u3 (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)')
    out.append('    (by rw [u10]; bv_omega) (by rw [u11]; exact hal) hbs (o := o) (ln := ln) $$ HC HΦ Hb')
    out.append(f'    [K Hlo S48 C0 C1 C2 C3 C4 C5 N0 N1 N2 N3 N4 N5 ND{fsk}] [Hs] [H6] HV HW [HL]')
    out.append('  rotate_left')
    out.append('  · rw [u2, show x 2 - 160 - 1536 = x 2 - 160 - BitVec.ofNat 64 (8 * 192) by rfl]; iexact Hs')
    out.append('  · rw [u10]; iexact H6')
    out.append('  · rw [u11]; iexact HL')
    out.append('  simp only [lexK]')
    out.append('  rw [u1, u10, u11, u2]')
    out.append("  iintro %x' %f' %o' %ln' %tk %⟨hc', hf', h10'⟩ Hs HW HV HL HT")
    out.append("  have e2 : x' 2 = x 2 - 160 := by rw [hc' 2 (by decide), u2]")
    out.append("  have e8 : x' 8 = x 10 := by rw [hc' 8 (by decide), u8]")
    out.append("  have e3 : x' 3 = gpAddr := by rw [hc' 3 (by decide), u3]")
    out.append("  have e0 : x' 0 = 0 := by rw [hc' 0 (by decide), u0]")
    out.append("  have eA : Clobbers v x' (1 :: callerSaved) :=\n    uA.trans (hc'.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj])")
    out.append(f'  rw [show ({ret}#64 &&& 18446744073709551614#64 : BitVec 64) = 0x{ret:x}#64 by decide]')
    out.append('  ihave ⟨%htk, T0, T1, T2, T3, T4, T5, TD⟩ := tokAt_eq.1 $$ HT')
    out.append('  ihave ⟨Hfa, %wl, Hl⟩ := (show cpVarsF fa ⊢ iprop(ptsN 0x4001e2e8#64 (.own 1) rwPerm 8 fa ∗')
    out.append('    ∃ w : BitVec 32, ptsN 0x4001e2e0#64 (.own 1) rwPerm 4 w) from .rfl) $$ HV')
    qd = [False]
    while i < len(seq):
        p = seq[i]; op, args = ins[p]; i += 1
        m = re.match(r'(\w+),(-?\d+)\((\w+)\)', args)
        if m and m.group(3) == 'sp':
            off = int(m.group(2))
            if op == 'ld': out.append(f'  sl_step Hc with T{off//8}')
            elif op == 'sd' and off == 48: out.append('  sl_step Hc with S48')
            else: raise Exception(args)
            out.append(side('e2'))
        elif m and m.group(3) == 's0':
            off = int(m.group(2))
            if op == 'lw' and off == 52:
                out.append('  ihave ⟨C2a, C2b⟩ := cs_split8 _ _ $$ C2')
                out.append('  sl_step Hc with C2b'); out.append(side('e8'))
                out.append('  ihave C2 := ptsN_join8 _ _ $$ [C2a C2b]')
                out.append('  · iframe')
            elif op == 'sd' and off >= 80:
                out.append(f'  sl_step Hc with N{(off-80)//8}'); out.append(side('e8'))
            elif op == 'ld' and off == 128:
                out.append('  sl_step Hc with HF'); out.append(side('e8'))
            else: raise Exception(args)
        elif m and m.group(3) == 'gp':
            out.append('  sl_step Hc with Hl'); out.append('  all_goals try (rw [e3]; rfl)')
        elif m and op == 'lw' and m.group(2) == '80':
            out.append('  sl_step Hc with HK'); out.append('  all_goals try bv_omega')
        elif m: raise Exception(args)
        else:
            out.append('  sl_step Hc')
    out.append('  sl_regs w hw')
    out.append(f'  have eB : Clobbers v x\' ({L}) := eA.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; rcases hj with h | h <;> simp [h]')
    out.append(f'  have hA : Clobbers v w ({L}) := by rw [← hw]; eclobu {"eQ" if qd[0] else "eB"}')
    for k, (e, pf) in enumerate(extras):
        if pf is None:
            out.append(f"  have x{k} : updF f' 10 (f' 8 &&& 9223372036854775808#64 ||| f' 8 &&& 9223372036854775807#64) 10 = g 8 := by simp only [updF]; (try simp only [if_pos rfl]); rw [hf' 8 (by omega)]; bv_decide")
            continue
        out.append(f'  have x{k} : {e} := by rw [← hw]; sl_simp <;> first | rfl | exact e8 | exact eA 18 (by decide) | exact eA 21 (by decide) | (rw [e0]; rfl) | (rw [e0]; bv_decide) | exact q21')
    fp = site == 0x40001d54
    xs = ', '.join(['hA', "hf'"] + [f'x{k}' for k in range(len(extras))]) if extras else "hA, hf', trivial"
    gg = "(updF f' 10 (f' 8 &&& 9223372036854775808#64 ||| f' 8 &&& 9223372036854775807#64))" if fp else "f'"
    if fp:
        out.append("  have hf2 : FKeep g (updF f' 10 (f' 8 &&& 9223372036854775808#64 ||| f' 8 &&& 9223372036854775807#64)) := fun r hr => by simp only [updF]; rw [if_neg (by omega)]; exact hf' r hr")
        xs = xs.replace("hf'", "hf2")
    out.append(f'  iapply K $$ %w %{gg} %⟨{xs}⟩ [Hlo Hs] [T0 T1 T2 T3 T4 T5] [S48] HW [Hfa Hl]')
    out.append(f'    [HL C0 C1 C2 C3 C4 C5 N0 N1 N2 N3 N4 N5 ND TD]{fsk}')
    out.append('  · iapply (pp_carve 192 (by omega) hsl).2; iframe Hlo')
    out.append('    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 192) = x 2 - 160 - 1536 by rfl]; iexact Hs')
    out.append('  · iexists _, _, _, _, _, _; iframe')
    out.append('  · iexists _; iexact S48')
    out.append('  · unfold cpVarsF; iframe Hfa; iexists _; iexact Hl')
    out.append("  unfold cTk; iexists o', ln', t2, tk")
    out.append('  iframe HL')
    out.append('  isplitl [C0 C1 C2 C3 C4 C5 ND]')
    out.append('  · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht2')
    out.append('    iframe')
    out.append('  iapply tokAt_eq.2; isplitr; · ipureintro; exact htk')
    out.append('  iframe')
    out.append('')
    return '\n'.join(out)

hdr = '''/-
`primary_postfix`'s inline `advance(c)` blocks (generated by `gen/pp_adv.py`).
-/
import JuicySteak.Sep.CompParse

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

section pp
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * (ppW n - 24) ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0)
  (hbs : bs.length < 2 ^ 30)
include hx0 hgp hsp hsl hal hbs

'''
sel = [int(a, 16) for a in sys.argv[1:]]
body = '\n'.join(gen(*S) for S in SITES if not sel or S[0] in sel)
print(hdr + body + '\nend pp\n\nend JuicySteak.Sep')
