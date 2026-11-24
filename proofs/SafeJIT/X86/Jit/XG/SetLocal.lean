import SafeJIT.X86.Jit.XG.SetLocalC
import SafeJIT.X86.Jit.XG.SetLocalD

/-! `gen_set_local` (`src/x86_64/jit.c`): proof of `gen_set_local_spec` (the prologue, the
`convLocal` loop, then the store and the tail of `SetLocalC`/`SetLocalD`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem vsl_conv_len (i : Jit.JIn) (l : Nat) : ∀ (c k : Nat) (s : Jit.JS),
    (Jit.jexec (Jit.convLocal l k c) i s).2.buf.length ≤ s.buf.length + 10 * c
  | 0, k, s => by rw [vsl_conv_zero]; exact Nat.le_add_right _ _
  | c + 1, k, s => by
    rw [vsl_conv_succ]
    have h1 := vsl_conv_len i l c (k + 1) (vslClStep i l s k)
    obtain ⟨b, pk, hst, hb, -⟩ := vsl_cl_eq i l s k
    have h2 : (vslClStep i l s k).buf.length = s.buf.length + b.length := by
      rw [hst]; simp
    omega

theorem vsl_r14 {D : Nat} (h : D < 2 ^ 30) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (D + 1) + 18446744073709551615#64)) =
      BitVec.ofNat 64 D := by
  have e : BitVec.ofNat 64 (D + 1) + 18446744073709551615#64 = BitVec.ofNat 64 D := by
    rw [show (18446744073709551615#64) = -1#64 from rfl, ← BitVec.sub_eq_add_neg]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le] <;> simp <;> omega
  rw [e]; apply BitVec.eq_of_toNat_eq; simp; omega

theorem vsl_sub32 {a b : Nat} (ha : a < 2 ^ 31) (h : b ≤ a) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem vsl_subz {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = decide (a = b) := by
  have key : ∀ x y : BitVec 32, (x - y == 0) = decide (x = y) := by intro x y; bv_decide
  rw [key]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · rintro rfl; rfl

theorem vsl_subm {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb = decide (a < b) := by
  have key : ∀ x y : BitVec 32, x < 0x80000000#32 → y < 0x80000000#32 → (x - y).msb = decide (x < y) := by
    intro x y; bv_decide
  rw [key _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega)]
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat]
  omega

theorem vsl_jle_neg {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (h : a ≤ b) :
    BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠ 0 := by
  have key : ∀ x y : BitVec 32, x < 0x80000000#32 → y < 0x80000000#32 → x ≤ y →
      (BitVec.ofBool (x - y == 0) = 1#1 ∨ BitVec.ofBool (x - y).msb ≠ 0) := by
    intro x y; bv_decide
  exact key _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega)
    (by rw [BitVec.le_def]; simp; omega)

variable [G : EngineGS]

set_option hygiene false in
/-- `vslSlR` survives a step that writes none of its registers. -/
local macro "vsl_keep" : tactic => `(tactic|
  (rw [hgpr]; simp (disch := decide) only [vslSlR, vector_set!_getElem!_ne]; exact hR))

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds load_stack_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- From `0x40ed20` (after `convLocal`): the store, then the tail. -/
theorem vsl_sl_rest {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s1 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {l D : Nat}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40ed20#64) (hR : vslSlR e sp l D (f .GPR))
    (hs8 : 8 * n ≤ sp.toNat) (hpm : pm.r = true) (hal : (sp - 72 - 8).toNat % 16 = 8)
    (hD : D + 1 ≤ e.fi.fc.maxStack) (hlo : l < e.fi.fc.nlocals) (hb : s1.buf.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40ec60#64 vslSlCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s1 -∗ slots (sp - 72) 3 -∗
      ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (vslSlPost (vslSlStore e.i l D s1) l D))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hs P3 P5 P12 P13 P14 P15 Hr Hk
  rw [show n - 9 = n - 10 + 1 by omega]
  iapply (vsl_sl_store (m := n - 10) hcfg hrip hR (by omega) hal (by bv_omega) (by omega) hlo hb) $$ Hc HP HW
  iintro %f' %⟨hcfg', hrip', hR'⟩ HW
  rw [show n - 10 + 1 = n - 9 by omega]
  iapply (vsl_sl_tail hn hcfg' hrip' hR' hs8 hpm hD hlo) $$ Hc HW Hs P3 P5 P12 P13 P14 P15 Hr Hk

variable [SafeJIT.Holds load_local_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_set_local_spec := by
  obtain ⟨D, rfl⟩ : ∃ D : Nat, d = D + 1 := ⟨(d - 1).toNat, by omega⟩
  unfold XGSpec XGSpecR
  rw [vsl_sl_jexec l D e.i s]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40ec60#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  have hnl := e.hnl
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans vslSlCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  have hal2 : (sp - 72 - 8).toNat % 16 = 8 := by bv_omega
  have h8 : 8 ≤ (sp - 72).toNat := by bv_omega
  ihave ⟨Hf, HW⟩ := xgW_push 9 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 9) = sp - 72 from rfl]
  ihave ⟨Hs, Hf⟩ := (slots_split (a := sp - 72) (b := sp - 48) 3 6 (by bv_omega)).1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w12, P12⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w13, P13⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w14, P14⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w15, P15⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 48 + 8 = sp - 40 by bv_omega, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %r15
  rw [ptsN_eq_bytes 8 (sp - 8) w15]
  xstep Hc with P15 writes (bytesOf 8 Gr[15]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- mov $4,%ecx
  xstep Hc
  -- push %r14
  rw [ptsN_eq_bytes 8 (sp - 16) w14, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P14 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- push %r13
  rw [ptsN_eq_bytes 8 (sp - 24) w13, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P13 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- mov %rdi,%r13
  xstep Hc
  -- push %r12
  rw [ptsN_eq_bytes 8 (sp - 32) w12, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P12 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- movslq %esi,%r12
  have g6 : gpr32 f 6 = BitVec.ofNat 32 l := by simp only [gpr32]; xreg; exact h6
  xstep Hc
  rw [g6, cs_sext_ofNat (by omega)] at hgpr
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 40) w5, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- movslq %edx,%rbp
  have g2 : gpr32 f 2 = BitVec.ofNat 32 (D + 1) := by
    simp only [gpr32]; xreg; rw [h2, show ((D : Int) + 1) = ((D + 1 : Nat) : Int) by omega, BitVec.ofInt_natCast]
  xstep Hc
  rw [g2, cs_sext_ofNat (by omega)] at hgpr
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 48) w3, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- lea -1(%rbp),%r14d
  xstep Hc
  -- mov %esi,%ebx
  have g6' : gpr32 f 6 = BitVec.ofNat 32 l := by simp only [gpr32]; xreg; exact h6
  xstep Hc
  try rw [g6'] at hgpr
  -- mov %r14d,%edx
  have g14 : gpr32 f 14 = BitVec.ofNat 32 D := by
    simp only [gpr32]; xreg; rw [vsl_r14 (by omega)]; exact vsl_sw D
  xstep Hc
  try rw [g14] at hgpr
  -- sub $0x18,%rsp
  xstep Hc
  have hR : vslSlR e sp l D (f .GPR) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · xreg; rw [hsp]; bv_omega
    · xreg; exact h7
    · xreg
      first
      | (apply BitVec.eq_of_toNat_eq; simp; omega)
      | (rw [h6]; apply BitVec.eq_of_toNat_eq; simp; omega)
    · xreg
    · xreg
    · xreg; exact vsl_r14 (by omega)
  have c2 : gpr32 f 2 = BitVec.ofNat 32 D := by simp only [gpr32]; xreg; simp
  have c1 : gpr32 f 1 = BitVec.ofNat 32 4 := by simp only [gpr32]; xreg; rfl
  have c6 : gpr32 f 6 = BitVec.ofNat 32 l := by simp only [gpr32]; xreg; exact h6
  have c7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega,
    show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave P14 := ptsN_of_bytes $$ P14
  ihave P15 := ptsN_of_bytes $$ P15
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov 0x17c(%rdi),%eax
  ihave ⟨%htl, HV, KV⟩ := xgW_virt $$ HW
  unfold xjVirt
  ihave ⟨%pk, %pa, %hvi, Vv, Vpb, Ppk, Mk, Ppa, Ma, Vspb, Vspk, Vspa⟩ := HV
  rw [ptsN_eq_bytes 4 (e.j + 380#64) _]
  xstep Hc with Vpb (v := BitVec.ofNat 32 s.pb)
  all_goals try (rw [c7])
  all_goals try pside
  ihave Vpb := ptsN_of_bytes $$ Vpb
  ihave HW := KV $$ %s.virt %s.pb %s.pkind %s.parg %s.spb %s.spk %s.spa
    [Vv Vpb Ppk Mk Ppa Ma Vspb Vspk Vspa]
  · iexists pk, pa
    isplitr
    · ipureintro; exact hvi
    iframe
  have hpb31 := hvi.1
  have d0 : gpr32 f 0 = BitVec.ofNat 32 s.pb := by simp only [gpr32]; rw [hgpr]; simp
  have d2 : gpr32 f 2 = BitVec.ofNat 32 D := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG1]; exact c2
  have d1 : gpr32 f 1 = BitVec.ofNat 32 4 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG1]; exact c1
  have d6 : gpr32 f 6 = BitVec.ofNat 32 l := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG1]; exact c6
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  -- sub %eax,%edx
  xstep Hc
  rw [d2, d0] at hgpr
  by_cases hpd : s.pb < D
  · rw [vsl_sub32 (by omega) (by omega)] at hgpr
    have x2 : gpr32 f 2 = BitVec.ofNat 32 (D - s.pb) := by simp only [gpr32]; rw [hgpr]; simp
    have x1 : gpr32 f 1 = BitVec.ofNat 32 4 := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG2]; exact d1
    have x0 : gpr32 f 0 = BitVec.ofNat 32 s.pb := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG2]; exact d0
    have x6 : gpr32 f 6 = BitVec.ofNat 32 l := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG2]; exact d6
    have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
    clear hgpr
    generalize hG3 : f .GPR = G3 at *
    -- cmp %ecx,%edx
    xstep Hc
    rw [x2, x1] at hzf hsf hof
    have hq : f .GPR = G3 := by assumption
    have y2 : gpr32 f 2 = BitVec.ofNat 32 (D - s.pb) := by simp only [gpr32]; rw [hq, ← hG3]; exact x2
    have y1 : gpr32 f 1 = BitVec.ofNat 32 4 := by simp only [gpr32]; rw [hq, ← hG3]; exact x1
    clear hq
    -- cmovle %edx,%ecx
    xstep Hc
    rw [y2, y1] at hgpr
    have z1 : gpr32 f 1 = BitVec.ofNat 32 (min (D - s.pb) 4) := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      by_cases h4 : D - s.pb ≤ 4
      · rw [if_pos ((vsl_le32 (by omega) (by omega)).2 h4), Nat.min_eq_left h4]
        apply BitVec.eq_of_toNat_eq; simp
      · rw [if_neg (fun h => h4 ((vsl_le32 (by omega) (by omega)).1 h)), Nat.min_eq_right (by omega)]
        apply BitVec.eq_of_toNat_eq; simp
    have z2 : gpr32 f 2 = BitVec.ofNat 32 (D - s.pb) := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG3]; exact x2
    have z0 : gpr32 f 0 = BitVec.ofNat 32 s.pb := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG3]; exact x0
    have z6 : gpr32 f 6 = BitVec.ofNat 32 l := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG3]; exact x6
    have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
    clear hgpr
    generalize hG4 : f .GPR = G4 at *
    -- test %edx,%edx; jle
    xstep Hc
    rw [z2] at hzf hsf
    xstep Hc
    rw [if_neg (by
      have : ¬ (BitVec.ofNat 32 (D - s.pb) == 0) = true := by
        simp only [beq_iff_eq]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hm : (BitVec.ofNat 32 (D - s.pb)).msb = false := by
        rw [BitVec.msb_eq_decide]; simp; omega
      rw [show (BitVec.ofNat 32 (D - s.pb) == 0) = false from by simpa using this, hm]; decide)] at hrip
    have hq : f .GPR = G4 := by assumption
    have w1 : gpr32 f 1 = BitVec.ofNat 32 (min (D - s.pb) 4) := by simp only [gpr32]; rw [hq, ← hG4]; exact z1
    have w0 : gpr32 f 0 = BitVec.ofNat 32 s.pb := by simp only [gpr32]; rw [hq, ← hG4]; exact z0
    have w6 : gpr32 f 6 = BitVec.ofNat 32 l := by simp only [gpr32]; rw [hq, ← hG4]; exact z6
    rw [← hq] at hR
    clear hq
    generalize hG5 : f .GPR = G5 at *
    -- xor %r15d,%r15d
    xstep Hc
    have v1 : gpr32 f 1 = BitVec.ofNat 32 (min (D - s.pb) 4) := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG5]; exact w1
    have v0 : gpr32 f 0 = BitVec.ofNat 32 s.pb := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG5]; exact w0
    have v6 : gpr32 f 6 = BitVec.ofNat 32 l := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG5]; exact w6
    have v15 : gpr32 f 15 = BitVec.ofNat 32 0 := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide
    have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
    clear hgpr
    generalize hG6 : f .GPR = G6 at *
    -- movslq %esi,%r12
    xstep Hc
    rw [v6, cs_sext_ofNat (by omega)] at hgpr
    have u1 : gpr32 f 1 = BitVec.ofNat 32 (min (D - s.pb) 4) := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG6]; exact v1
    have u0 : gpr32 f 0 = BitVec.ofNat 32 s.pb := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG6]; exact v0
    have u15 : gpr32 f 15 = BitVec.ofNat 32 0 := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG6]; exact v15
    have hR : vslSlR e sp l D (f .GPR) := by
      obtain ⟨r4, r13, r3, r12, r5, r14⟩ := hR
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]) <;> assumption
    clear hgpr
    rw [show (((D : Int) - (s.pb : Int)).toNat) = D - s.pb by omega]
    ihave ⟨Hs2, Hs1⟩ := (slots_split (a := sp - 72) (b := sp - 56) 2 1 (by bv_omega)).1 $$ Hs
    rw [show n - 9 = n - 10 + 1 by omega]
    iapply (vsl_cl_loop (c := min (D - s.pb) 4) (pb := s.pb) (m := n - 10) (by omega) (by omega) (by omega)
      (by omega) (by omega) hal2 h8 (min (D - s.pb) 4) 0 s f (by omega) (by omega) hcfg hrip hR u0 u15 u1 rfl
      (by omega)) $$ Hc HP HW Hs2
    iintro %f' %⟨hcfg', hrip', hR'⟩ HW Hs2
    ihave Hs := (slots_split (a := sp - 72) (b := sp - 56) 2 1 (by bv_omega)).2 $$ [Hs2 Hs1]
    · isplitl [Hs2]
      · iexact Hs2
      · iexact Hs1
    rw [Nat.add_zero, show n - 10 + 1 = n - 9 by omega]
    have hcl := vsl_conv_len e.i l (min (D - s.pb) 4) (s.pb + 0) s
    iapply (vsl_sl_rest hn hcfg' hrip' hR' hn8 hpm hal2 (by omega) hlo (by omega)) $$
      Hc HP HW Hs P3 P5 P12 P13 P14 P15 Hr Hk
  · rw [show min (((D : Int) - (s.pb : Int)).toNat) 4 = 0 by omega, vsl_conv_zero]
    have y2 : gpr32 f 2 = BitVec.ofNat 32 D - BitVec.ofNat 32 s.pb := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; apply BitVec.eq_of_toNat_eq; simp
    have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
    clear hgpr
    generalize hG3 : f .GPR = G3 at *
    -- cmp %ecx,%edx
    xstep Hc
    -- cmovle %edx,%ecx
    xstep Hc
    have z2 : gpr32 f 2 = BitVec.ofNat 32 D - BitVec.ofNat 32 s.pb := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG3]; exact y2
    have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
    clear hgpr
    generalize hG4 : f .GPR = G4 at *
    -- test %edx,%edx; jle
    xstep Hc
    rw [z2] at hzf hsf
    xstep Hc
    rw [if_pos (vsl_jle_neg (a := D) (b := s.pb) (by omega) (by omega) (by omega))] at hrip
    have hq : f .GPR = G4 := by assumption
    rw [← hq] at hR
    clear hq
    iapply (vsl_sl_rest hn hcfg hrip hR hn8 hpm hal2 (by omega) hlo (by show s.buf.length + 128 < 2 ^ 29; omega)) $$
      Hc HP HW Hs P3 P5 P12 P13 P14 P15 Hr Hk

end SafeJIT.X86.Sep
