import SafeJITX86.Jit.XJcIterStub
import SafeJITX86.Jit.XJcIterClr

/-! # One iteration of `jit_compile`'s main loop: the tail

From where an instruction's code rejoins the loop (`XJiT`) to the loop's test (`0x40ec8c`): the
deopt stub if there are guards, then clearing the pc map entries of the instruction's other bytes
and `pc = next`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The compiler state `T` with its pc map cleared from `pc + 1` up to `nx`. -/
abbrev xjiCl (T : Jit.JS) (pc nx : Nat) : Jit.JS :=
  { T with pcMap := Jit.xjiClr T.pcMap (pc + 1) (nx - (pc + 1)) }

omit HG in
/-- `0x40ec2d` → `0x40ec8c` on the compiler state. -/
theorem xji_end {E : CoPset} {Φ : Byte → IP} {S p pmp : Addr} {T : Jit.JS} {pc nx : Nat}
    (hnx : nx ≤ T.pcMap.length) (hL : T.pcMap.length < 2 ^ 30) (hpn : pc < nx)
    (g : Regs) (hcfg : Cfg g) (hrip : g .RIP = 0x40ec2d#64) (h4 : (g .GPR)[4]! = S)
    (h1 : (g .GPR)[1]! = pmp) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 nx) (h14 : (g .GPR)[14]! = p) :
    ⊢ codeAt 0x40eb50#64 xjiHdCode -∗ codeAt 0x40ec70#64 xjiLpCode -∗ xjcPc S pc -∗
      xjSt (S + 0x60#64) pmp T -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = 0x40ec8c#64⌝ -∗ xjcPc S nx -∗
        xjSt (S + 0x60#64) pmp (xjiCl T pc nx) -∗ WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hh Hl Hpc Hst K
  have e : xjSt (S + 0x60#64) pmp T = iprop(⌜∀ x ∈ T.fix, x.2 < T.pcMap.length⌝ ∗ xjBuf (S + 0x60#64) T.buf ∗
      (ptsN (S + 0x60#64 + 24#64) (.own 1) rwPerm 8 pmp ∗
        mblock pmp (4 * T.pcMap.length) (xjI32 (T.pcMap.map (BitVec.ofInt 32)))) ∗
      xjFix (S + 0x60#64) T.fix ∗ xjDE (S + 0x60#64) T.deoptExit T.epilogue ∗
      xjGuards (S + 0x60#64) T.guards T.nguardsTotal ∗ xjTypes (S + 0x60#64) T.stype T.ssrc T.ltype ∗
      xjFailed (S + 0x60#64) T.failed) := rfl
  have e' : xjSt (S + 0x60#64) pmp (xjiCl T pc nx) = iprop(
      ⌜∀ x ∈ T.fix, x.2 < (Jit.xjiClr T.pcMap (pc + 1) (nx - (pc + 1))).length⌝ ∗ xjBuf (S + 0x60#64) T.buf ∗
      (ptsN (S + 0x60#64 + 24#64) (.own 1) rwPerm 8 pmp ∗
        mblock pmp (4 * (Jit.xjiClr T.pcMap (pc + 1) (nx - (pc + 1))).length)
          (xjI32 ((Jit.xjiClr T.pcMap (pc + 1) (nx - (pc + 1))).map (BitVec.ofInt 32)))) ∗
      xjFix (S + 0x60#64) T.fix ∗ xjDE (S + 0x60#64) T.deoptExit T.epilogue ∗
      xjGuards (S + 0x60#64) T.guards T.nguardsTotal ∗ xjTypes (S + 0x60#64) T.stype T.ssrc T.ltype ∗
      xjFailed (S + 0x60#64) T.failed) := rfl
  rw [e]; rw [e']
  icases Hst with ⟨%hfx, Hb, ⟨Hp8, Hm⟩, Hfx, Hde, Hg, Ht, Hf⟩
  unfold mblock
  icases Hm with ⟨%hm, Hh16, Hpad, Hby⟩
  iapply xji_clr (S := S) (pmp := pmp) (P := T.pcMap) (pc := pc) (nx := nx) hnx (by omega) hpn g hcfg hrip h4 h1
    h3 h12 $$ Hh Hl Hpc Hby
  iintro %g' %⟨c', r', k'⟩ Hpc Hby
  iapply K $$ %g' %⟨⟨c', by rw [k' 4 (by decide) (by decide)]; exact h4,
      by rw [k' 14 (by decide) (by decide)]; exact h14, by rw [k' 1 (by decide) (by decide)]; exact h1⟩, r'⟩
    Hpc [Hb Hp8 Hh16 Hpad Hby Hfx Hde Hg Ht Hf]
  isplitr
  · ipureintro; simpa using hfx
  isplitl [Hb]
  · iexact Hb
  isplitl [Hp8 Hh16 Hpad Hby]
  · isplitl [Hp8]
    · iexact Hp8
    isplitr
    · ipureintro
      obtain ⟨a1, a2, a3, a4⟩ := hm
      refine ⟨a1, a2, by simpa using a3, by simp [xjf_I32_length]⟩
    simp only [Jit.xjiClr_length]
    iframe
  iframe

omit HG in
set_option maxHeartbeats 4000000 in
/-- `0x40ec28` (no guards): `rcx = pc_map`, then the tail. -/
theorem xji_t728 {E : CoPset} {Φ : Byte → IP} {S p pmp : Addr} {T : Jit.JS} {pc nx : Nat}
    (hnx : nx ≤ T.pcMap.length) (hL : T.pcMap.length < 2 ^ 30) (hpn : pc < nx)
    (g : Regs) (hcfg : Cfg g) (hrip : g .RIP = 0x40ec28#64) (h4 : (g .GPR)[4]! = S)
    (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 nx) (h14 : (g .GPR)[14]! = p) :
    ⊢ codeAt 0x40eb50#64 xjiHdCode -∗ codeAt 0x40ec70#64 xjiLpCode -∗ xjcPc S pc -∗
      xjSt (S + 0x60#64) pmp T -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = 0x40ec8c#64⌝ -∗ xjcPc S nx -∗
        xjSt (S + 0x60#64) pmp (xjiCl T pc nx) -∗ WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hh #Hl Hpc Hst K
  have e : xjSt (S + 0x60#64) pmp T = iprop(⌜∀ x ∈ T.fix, x.2 < T.pcMap.length⌝ ∗ xjBuf (S + 0x60#64) T.buf ∗
      (ptsN (S + 0x60#64 + 24#64) (.own 1) rwPerm 8 pmp ∗
        mblock pmp (4 * T.pcMap.length) (xjI32 (T.pcMap.map (BitVec.ofInt 32)))) ∗
      xjFix (S + 0x60#64) T.fix ∗ xjDE (S + 0x60#64) T.deoptExit T.epilogue ∗
      xjGuards (S + 0x60#64) T.guards T.nguardsTotal ∗ xjTypes (S + 0x60#64) T.stype T.ssrc T.ltype ∗
      xjFailed (S + 0x60#64) T.failed) := rfl
  rw [e]
  icases Hst with ⟨%hfx, Hb, ⟨Hp8, Hm⟩, Hfx, Hde, Hg, Ht, Hf⟩
  rw [show S + 96#64 + 24#64 = S + 120#64 by bv_omega, ptsN_eq_bytes 8 (S + 120#64) pmp]
  generalize hG : g .GPR = G0 at *
  xstep Hh with Hp8 (v := pmp)
  all_goals try rw [h4]
  all_goals try pside
  have r1 : (f .GPR)[1]! = pmp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have rk : ∀ i, i ≠ 1 → (f .GPR)[i]! = G0[i]! := by
    intro i hi; rw [hgpr]; exact vector_set!_getElem!_ne _ _ _ _ (by omega)
  rw [← rk 4 (by decide)] at h4
  rw [← rk 3 (by decide)] at h3
  rw [← rk 12 (by decide)] at h12
  rw [← rk 14 (by decide)] at h14
  rw [← ptsN_eq_bytes 8 (S + 120#64) pmp, ← show S + 96#64 + 24#64 = S + 120#64 by bv_omega]
  iapply xji_end hnx hL hpn f hcfg hrip h4 r1 h3 h12 h14 $$ Hh Hl Hpc [Hb Hp8 Hm Hfx Hde Hg Ht Hf] K
  rw [e]
  isplitr
  · ipureintro; exact hfx
  iframe

omit HG in
theorem xji_st_g64 {j pmp : Addr} {s : Jit.JS} : xjSt j pmp s ⊢ ⌜s.guards.length ≤ 64⌝ ∗ xjSt j pmp s := by
  unfold xjSt xjGuards
  iintro ⟨%hfx, Hb, Hpm, Hfx, Hde, ⟨%vs, %hv, Hv, Hn, Ht⟩, Hty, Hf⟩
  isplitr
  · ipureintro; exact hv.1
  isplitr
  · ipureintro; exact hfx
  iframe Hb; iframe Hpm; iframe Hfx; iframe Hde
  isplitl [Hv Hn Ht]
  · iexists vs
    isplitr
    · ipureintro; exact hv
    iframe
  iframe

section
variable [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `0x40f1e0`: the deopt stub, then the tail. -/
theorem xji_tce0 {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm} {S p pmp : Addr}
    {fi : FnInfo} {fb : List Byte} {s : Jit.JS} {pc nx : Nat}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f1e0#64) (h4 : (g .GPR)[4]! = S) (hS : S.toNat % 16 = 0)
    (hsl : 2056 ≤ S.toNat) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 nx) (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc)
    (h14 : (g .GPR)[14]! = p)
    (hpc : pc < fi.fc.len) (hnx : nx ≤ s.pcMap.length) (hL : s.pcMap.length < 2 ^ 30) (hpn : pc < nx)
    (hg : s.guards ≠ []) (hb : ∀ x ∈ s.guards, x + 4 ≤ s.buf.length) (hl : s.buf.length < 2 ^ 27) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ xjcPc S pc -∗ slots (S - 312#64) 39 -∗ xjOs os -∗
      xjSt (S + 0x60#64) pmp s -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = 0x40ec8c#64⌝ -∗ xjcPc S nx -∗ slots (S - 312#64) 39 -∗
        xjOs os -∗ xjSt (S + 0x60#64) pmp (xjiCl (Jit.jexec (Jit.genStub pc) (xjcIn fi fb) s).2 pc nx) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hfn Hpc Hs Hos Hst K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hh := (xji_hd_code (G := G)) $$ Ht
  ihave #Hl := (xji_lp_code (G := G)) $$ Ht
  ihave #Hc := (xji_st_code (G := G)) $$ Ht
  have hpm : (Jit.jexec (Jit.genStub pc) (xjcIn fi fb) s).2.pcMap = s.pcMap := by
    rw [Jit.xjexec_genStub pc _ s hg hb]; rfl
  iapply xji_stub (fb := fb) hcfg hrip h4 hS hsl h13 h14 hpc hg hb hl $$ HR HΦ Hfn Hc Hs Hos Hst
  iintro %g' %⟨c', r', s', q1, k'⟩ Hs Hos Hst
  iapply xji_end (p := p) (by rw [hpm]; exact hnx) (by rw [hpm]; exact hL) hpn g' c' r' s' q1
    ((k' 3 (by decide) (by decide) (by decide)).trans h3)
    ((k' 12 (by decide) (by decide) (by decide)).trans h12)
    ((k' 14 (by decide) (by decide) (by decide)).trans h14) $$ Hh Hl Hpc Hst
  iintro %g'' %hg'' Hpc Hst
  iapply K $$ %g'' %hg'' Hpc Hs Hos Hst

set_option maxHeartbeats 4000000 in
/-- `0x40ec20` (`if (j->nguards)` with `eax = nguards`): the deopt stub if there are guards,
then the tail. -/
theorem xji_t720 {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm} {S p pmp : Addr}
    {fi : FnInfo} {fb : List Byte} {s : Jit.JS} {pc nx : Nat}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ec20#64) (h4 : (g .GPR)[4]! = S) (hS : S.toNat % 16 = 0)
    (hsl : 2056 ≤ S.toNat) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 nx) (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc)
    (h14 : (g .GPR)[14]! = p) (h0 : gpr32 g 0 = BitVec.ofNat 32 s.guards.length)
    (hpc : pc < fi.fc.len) (hnx : nx ≤ s.pcMap.length) (hL : s.pcMap.length < 2 ^ 30) (hpn : pc < nx)
    (hb : ∀ x ∈ s.guards, x + 4 ≤ s.buf.length) (hl : s.buf.length < 2 ^ 27) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ xjcPc S pc -∗ slots (S - 312#64) 39 -∗ xjOs os -∗
      xjSt (S + 0x60#64) pmp s -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = 0x40ec8c#64⌝ -∗ xjcPc S nx -∗ slots (S - 312#64) 39 -∗
        xjOs os -∗ xjSt (S + 0x60#64) pmp (xjiCl (Jit.jexec (Jit.genStub pc) (xjcIn fi fb) s).2 pc nx) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hfn Hpc Hs Hos Hst K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hh := (xji_hd_code (G := G)) $$ Ht
  ihave #Hl := (xji_lp_code (G := G)) $$ Ht
  ihave #Hc := (xji_st_code (G := G)) $$ Ht
  ihave ⟨%hg64, Hst⟩ := xji_st_g64 $$ Hst
  generalize hG : g .GPR = G0 at *
  xstep Hh
  xstep Hh
  rw [h0] at hrip
  have f4 : (f .GPR)[4]! = S := by rw [hgpr]; exact h4
  have f3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by rw [hgpr]; exact h3
  have f12 : (f .GPR)[12]! = BitVec.ofNat 64 nx := by rw [hgpr]; exact h12
  have f13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by rw [hgpr]; exact h13
  have f14 : (f .GPR)[14]! = p := by rw [hgpr]; exact h14
  by_cases hg : s.guards = []
  · rw [hg] at hrip
    rw [Jit.xjexec_genStub_nil pc _ s hg]
    iapply xji_t728 hnx hL hpn f hcfg (by rw [hrip]; decide) f4 f3 f12 f14 $$ Hh Hl Hpc Hst
    iintro %g' %hg' Hpc Hst
    iapply K $$ %g' %hg' Hpc Hs Hos Hst
  · have hn0 : 0 < s.guards.length := List.length_pos_iff.2 hg
    rw [if_pos (by
      have : BitVec.ofNat 32 s.guards.length ≠ 0#32 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [show (BitVec.ofNat 32 s.guards.length == (0 : BitVec 32)) = false from beq_eq_false_iff_ne.2 this]; rfl)] at hrip
    iapply xji_tce0 hcfg hrip f4 hS hsl f3 f12 f13 f14 hpc hnx hL hpn hg hb hl $$ HR HΦ Hfn Hpc Hs Hos Hst K

set_option maxHeartbeats 4000000 in
/-- `0x40ec18`: `eax = nguards`, then `0x40ec20`. -/
theorem xji_t718 {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm} {S p pmp : Addr}
    {fi : FnInfo} {fb : List Byte} {s : Jit.JS} {pc nx : Nat}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ec18#64) (h4 : (g .GPR)[4]! = S) (hS : S.toNat % 16 = 0)
    (hsl : 2056 ≤ S.toNat) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 nx) (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc)
    (h14 : (g .GPR)[14]! = p)
    (hpc : pc < fi.fc.len) (hnx : nx ≤ s.pcMap.length) (hL : s.pcMap.length < 2 ^ 30) (hpn : pc < nx)
    (hb : ∀ x ∈ s.guards, x + 4 ≤ s.buf.length) (hl : s.buf.length < 2 ^ 27) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ xjcPc S pc -∗ slots (S - 312#64) 39 -∗ xjOs os -∗
      xjSt (S + 0x60#64) pmp s -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = 0x40ec8c#64⌝ -∗ xjcPc S nx -∗ slots (S - 312#64) 39 -∗
        xjOs os -∗ xjSt (S + 0x60#64) pmp (xjiCl (Jit.jexec (Jit.genStub pc) (xjcIn fi fb) s).2 pc nx) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hfn Hpc Hs Hos Hst K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hh := (xji_hd_code (G := G)) $$ Ht
  have e : xjSt (S + 0x60#64) pmp s = iprop(⌜∀ x ∈ s.fix, x.2 < s.pcMap.length⌝ ∗ xjBuf (S + 0x60#64) s.buf ∗
      xjPcMap (S + 0x60#64) pmp s.pcMap ∗ xjFix (S + 0x60#64) s.fix ∗ xjDE (S + 0x60#64) s.deoptExit s.epilogue ∗
      (∃ vs : List (BitVec 32), ⌜s.guards.length ≤ 64 ∧ vs.length = 64 ∧
          vs.take s.guards.length = s.guards.map (BitVec.ofNat 32)⌝ ∗
        bytesAt (S + 0x60#64 + 56#64) rwPerm (xjI32 vs) ∗
        ptsN (S + 0x60#64 + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) ∗
        ptsN (S + 0x60#64 + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.nguardsTotal)) ∗
      xjTypes (S + 0x60#64) s.stype s.ssrc s.ltype ∗ xjFailed (S + 0x60#64) s.failed) := rfl
  rw [e]
  icases Hst with ⟨%hfx, Hb, Hpm, Hfx, Hde, ⟨%vs, %hv, Hv, Hn, Htot⟩, Hty, Hf⟩
  rw [show S + 0x60#64 + 312#64 = S + 408#64 by bv_omega, ptsN_eq_bytes 4 (S + 408#64)]
  generalize hG : g .GPR = G0 at *
  xstep Hh with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try rw [h4]
  all_goals try pside
  have g0 : gpr32 f 0 = BitVec.ofNat 32 s.guards.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have rk : ∀ i, i ≠ 0 → (f .GPR)[i]! = G0[i]! := by
    intro i hi; rw [hgpr]; exact vector_set!_getElem!_ne _ _ _ _ (by omega)
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hh
  have g0' : gpr32 f 0 = BitVec.ofNat 32 s.guards.length := by simp only [gpr32] at g0 ⊢; rw [hgpr, ← hG1]; exact g0
  rw [← ptsN_eq_bytes 4 (S + 408#64), ← show S + 0x60#64 + 312#64 = S + 408#64 by bv_omega]
  iapply xji_t720 (fb := fb) hcfg hrip (by rw [hgpr, rk 4 (by decide)]; exact h4) hS hsl
    (by rw [hgpr, rk 3 (by decide)]; exact h3) (by rw [hgpr, rk 12 (by decide)]; exact h12)
    (by rw [hgpr, rk 13 (by decide)]; exact h13) (by rw [hgpr, rk 14 (by decide)]; exact h14) g0'
    hpc hnx hL hpn hb hl $$ HR HΦ Hfn Hpc Hs Hos [Hb Hpm Hfx Hde Hv Hn Htot Hty Hf] K
  rw [e]
  isplitr
  · ipureintro; exact hfx
  iframe Hb; iframe Hpm; iframe Hfx; iframe Hde
  isplitl [Hv Hn Htot]
  · iexists vs
    isplitr
    · ipureintro; exact hv
    iframe
  iframe

/-- **The loop's tail**: from where an instruction's code rejoins the loop (`XJiT`) to the test
(`0x40ec8c`): `genStub pc`, then the pc map entries of the instruction's other bytes are
cleared and `pc = nx`. -/
theorem xji_tail {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm} {S p pmp : Addr}
    {fi : FnInfo} {fb : List Byte} {s : Jit.JS} {pc nx : Nat}
    (hT : XJiT g S p pmp pc nx s) (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hpc : pc < fi.fc.len) (hnx : nx ≤ s.pcMap.length) (hL : s.pcMap.length < 2 ^ 30) (hpn : pc < nx)
    (hb : ∀ x ∈ s.guards, x + 4 ≤ s.buf.length) (hl : s.buf.length < 2 ^ 27) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ xjcPc S pc -∗ slots (S - 312#64) 39 -∗ xjOs os -∗
      xjSt (S + 0x60#64) pmp s -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = 0x40ec8c#64⌝ -∗ xjcPc S nx -∗ slots (S - 312#64) 39 -∗
        xjOs os -∗ xjSt (S + 0x60#64) pmp (xjiCl (Jit.jexec (Jit.genStub pc) (xjcIn fi fb) s).2 pc nx) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h14, h13, h3, h12, hr⟩ := hT
  rcases hr with hr | ⟨hr, h0⟩ | ⟨hr, hg⟩ | ⟨hr, h1, hg⟩ | ⟨hr, hg⟩
  · exact xji_t718 hcfg hr h4 hS hsl h3 h12 h13 h14 hpc hnx hL hpn hb hl
  · exact xji_t720 hcfg hr h4 hS hsl h3 h12 h13 h14 h0 hpc hnx hL hpn hb hl
  · rw [Jit.xjexec_genStub_nil pc _ s hg]
    iintro #HR #HΦ #Hfn Hpc Hs Hos Hst K
    ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
    ihave #Hh := (xji_hd_code (G := G)) $$ Ht
    ihave #Hl := (xji_lp_code (G := G)) $$ Ht
    iapply xji_t728 hnx hL hpn g hcfg hr h4 h3 h12 h14 $$ Hh Hl Hpc Hst
    iintro %g' %hg' Hpc Hst
    iapply K $$ %g' %hg' Hpc Hs Hos Hst
  · rw [Jit.xjexec_genStub_nil pc _ s hg]
    iintro #HR #HΦ #Hfn Hpc Hs Hos Hst K
    ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
    ihave #Hh := (xji_hd_code (G := G)) $$ Ht
    ihave #Hl := (xji_lp_code (G := G)) $$ Ht
    iapply xji_end hnx hL hpn g hcfg hr h4 h1 h3 h12 h14 $$ Hh Hl Hpc Hst
    iintro %g' %hg' Hpc Hst
    iapply K $$ %g' %hg' Hpc Hs Hos Hst
  · exact xji_tce0 hcfg hr h4 hS hsl h3 h12 h13 h14 hpc hnx hL hpn hg hb hl

end

end SafeJIT.X86.Sep
