/-
`primary_postfix` (`0x402620`): shared pieces of the postfix loop: a loop stage `ppLB`, and the
`expected '%s' but got '%.*s'` errors (`0x402842`, `0x402a18`).
-/
import SafeJIT.X86.Sep.CompPPP

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

set_option hygiene false in
/-- `ppm_r`, also when the simp set closes the goal by itself. -/
macro "pprr" h:term : tactic => `(tactic| first
  | exact $h
  | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self];
     done)
  | ppm_r $h)

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- A stage of the postfix loop (at `f`) with the lvalue `(kd, i)` so far over `e`. -/
abbrev ppLB (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16) (f : Regs)
    (e : Em) (kd : BitVec 32) (i : Nat) : IP :=
  iprop(□ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗ □ lvPN kd i -∗
    ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402849` / `0x402a1f`: `syntax_error(exF, w, len, src + off)` (`w` is `)` or `]`). -/
theorem ppr_etail {off : Nat} (hoff : off ≤ bs.length) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    {a0 : Addr} (ha : a0 = 0x402849#64 ∨ a0 = 0x402a1f#64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a0)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h1 : (f .GPR)[1]! = src + BitVec.ofNat 64 off) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ppLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc Lo HV HW
  ihave %hpm := lx_pm' $$ HC
  ihave #Hfm := lx_ro exF_ro $$ HC
  ihave #Hd := cstr_dropQ off hoff $$ Hsrc
  iunfold cstrQ at Hd
  icases Hd with ⟨%h0d, #Hd⟩
  have hm : 224 ≤ ppS n - 32 := by unfold ppS at *; omega
  have hG := pp_G hn hsl
  generalize hG : f .GPR = Gr at *
  rcases ha with rfl | rfl
  · ihave #Hw := lx_ro pp_rpar $$ HC
    xstep Hc
    have s1 := hgpr
    xstep Hc
    have s2 := hgpr
    xstep Hc
    have c4 : (f .GPR)[4]! = G0[4]! - 120 := by ppk h4
    have c7 : (f .GPR)[7]! = 0x4180b3#64 := by
      simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try rfl
    have c6 : (f .GPR)[6]! = 0x418529#64 := by
      simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try rfl
    have c1 : (f .GPR)[1]! = src + BitVec.ofNat 64 off := by
      simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try exact h1
    iapply (pp_call (E := E) (Φ := Φ) hn hsl 224 hm (a := 0x402855#64) (t := 0x401350#64)
      (by decide) hcfg hrip c4) $$ Hc Lo
    iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr -
    have M := syntax_error_spec (E := E) (Φ := Φ) (pm := pm) (pf := pm) (dqf := .discard)
      (fs := exF) (args := [(f' .GPR)[6]!, (f' .GPR)[2]!, (f' .GPR)[1]!])
      (ss := [StrR.mk (f' .GPR)[6]! .discard pm (cMsg ")"),
        StrR.mk (f' .GPR)[1]! .discard rwPerm (bs.drop off)])
      (fa := fa) (fn := fn) hcfg' hrip' (by rw [h4']; bv_omega) (by rw [h4']; bv_omega) hpm
      (by decide +kernel) (by decide)
      (fun R hR => ex_vaF (hR.2.1 1 (by decide) (by decide)) (hR.2.1 2 (by decide) (by decide))
        (hR.2.1 3 (by decide) (by decide)))
      (exF_fmt _ _ _ [] pm hpm (cMsg ")") _ (by rw [hk' 6 (by decide), c6]; decide)
        (by rw [hk' 1 (by decide), c1]; exact src_off_ne hsrc hoff) (by decide) h0d (by decide)
        (by simp; omega))
    rw [h4', hk' 7 (by decide), hk' 6 (by decide), hk' 1 (by decide), c7, c6, c1] at M
    ihave Hsp := slots_mv (b := G0[4]! - 128 - 1792) (by bv_omega) $$ Hsp
    iapply M $$ HC HV Hsp HW Hfm [] HΦ
    simp only [strsAt]
    isplitl []; · iexact Hw
    isplitl []; · iexact Hd
    iempintro
  · ihave #Hw := lx_ro pp_rbrk $$ HC
    xstep Hc
    have s1 := hgpr
    xstep Hc
    have s2 := hgpr
    xstep Hc
    have c4 : (f .GPR)[4]! = G0[4]! - 120 := by ppk h4
    have c7 : (f .GPR)[7]! = 0x4180b3#64 := by
      simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try rfl
    have c6 : (f .GPR)[6]! = 0x418421#64 := by
      simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try rfl
    have c1 : (f .GPR)[1]! = src + BitVec.ofNat 64 off := by
      simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      try exact h1
    iapply (pp_call (E := E) (Φ := Φ) hn hsl 224 hm (a := 0x402a2b#64) (t := 0x401350#64)
      (by decide) hcfg hrip c4) $$ Hc Lo
    iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr -
    have M := syntax_error_spec (E := E) (Φ := Φ) (pm := pm) (pf := pm) (dqf := .discard)
      (fs := exF) (args := [(f' .GPR)[6]!, (f' .GPR)[2]!, (f' .GPR)[1]!])
      (ss := [StrR.mk (f' .GPR)[6]! .discard pm (cMsg "]"),
        StrR.mk (f' .GPR)[1]! .discard rwPerm (bs.drop off)])
      (fa := fa) (fn := fn) hcfg' hrip' (by rw [h4']; bv_omega) (by rw [h4']; bv_omega) hpm
      (by decide +kernel) (by decide)
      (fun R hR => ex_vaF (hR.2.1 1 (by decide) (by decide)) (hR.2.1 2 (by decide) (by decide))
        (hR.2.1 3 (by decide) (by decide)))
      (exF_fmt _ _ _ [] pm hpm (cMsg "]") _ (by rw [hk' 6 (by decide), c6]; decide)
        (by rw [hk' 1 (by decide), c1]; exact src_off_ne hsrc hoff) (by decide) h0d (by decide)
        (by simp; omega))
    rw [h4', hk' 7 (by decide), hk' 6 (by decide), hk' 1 (by decide), c7, c6, c1] at M
    ihave Hsp := slots_mv (b := G0[4]! - 128 - 1792) (by bv_omega) $$ Hsp
    iapply M $$ HC HV Hsp HW Hfm [] HΦ
    simp only [strsAt]
    isplitl []; · iexact Hw
    isplitl []; · iexact Hd
    iempintro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402842` / `0x402a18`: the error with `cur`'s text. -/
theorem ppr_cur_err {t : Tok} (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    {a0 : Addr} (ha : a0 = 0x402842#64 ∨ a0 = 0x402a18#64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a0) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ppLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗ tokAtX (G0[7]! + 32#64) src bs t -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc Lo HV HW T
  generalize hG : f .GPR = Gr at *
  ihave ⟨%hb, -, -, X1, N1, -, -, -, -, -, -⟩ := tokAtX_eq.1 $$ T
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64), q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
  rcases ha with rfl | rfl
  all_goals
    xstep Hc with X1 (v := src + BitVec.ofNat 64 t.off)
    all_goals try rw [h3]
    all_goals try (pside)
    all_goals try (exact (user_canonical0 (by simp) huser))
    all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
    have c3 : (f .GPR)[3]! = G0[7]! := by ppm_r h3
    xstep Hc with N1 (v := BitVec.ofNat 32 t.len)
    all_goals try rw [h3]
    all_goals try rw [c3]
    all_goals try (exact (user_canonical0 (by simp) huser))
    all_goals try (exact hdat.load4 hfit)
    all_goals try (exact hdat.readable4 hfit rfl)
    have c4 : (f .GPR)[4]! = G0[4]! - 120 := by ppm_r h4
    have c1 : (f .GPR)[1]! = src + BitVec.ofNat 64 t.off := by pprr rfl
    iapply (ppr_etail (off := t.off) (by omega) hbs hsrc hn hal hsl (by simp) hcfg hrip c4 c1)
      $$ Hc HC HΦ Hsrc Lo HV HW

end

end SafeJIT.X86.Sep
