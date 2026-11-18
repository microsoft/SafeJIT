import SafeJITX86.Jit.XJcIterOpUnDblM
import SafeJITX86.Jit.XJcIterOpEm

/-! # `xji_case`, unary operators with double feedback: the inlined `put8(j, 63)` of `NEG`'s `BTC`
(`0x40dba6`, grow path `0x40dbdf`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The registers kept across the inlined `put8` (`r15` is used as scratch). -/
def xjo15Kp (Gr : Vector (BitVec 64) 16) (f : Regs) : Prop :=
  ∀ i, (i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) → (f .GPR)[i]! = Gr[i]!

/-- After the inlined `put8`: at the shared tail `0x40daaa` with `rsp = S`. -/
def xjo15PPost (Gr : Vector (BitVec 64) 16) (S : Addr) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = 0x40daaa#64 ∧ (f .GPR)[4]! = S ∧ xjo15Kp Gr f

section
variable [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- `0x40dbbe`: `buf[len] = 0x3f; len++`, then the jump to the tail. -/
theorem xjo15_pT {Gr : Vector (BitVec 64) 16} {f : Regs} {S b : Addr} {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dbbe#64) (h4 : (f .GPR)[4]! = S)
    (h0 : (f .GPR)[0]! = b) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 code.length)
    (hr : xjo15Kp Gr f) (hlt : code.length < cap) (hl : code.length < 2 ^ 31) :
    ⊢ codeAt 0x40d9c9#64 xjo15DbCode -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xjo15PPost Gr S f'⌝ -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0x3f#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold xjo15Kp at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc
  have e1 := hgpr
  xstep Hc with Hb writes (bytesOf 1 (0x3f#8 : BitVec 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0, h15])
  all_goals try pside
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (code.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 2 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]
    rw [h15]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1, h4]
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try ((first | rw [hsp] | rw [h4]); rw [show S + 112#64 = S + 0x60#64 + 16#64 by bv_omega])
  all_goals try (rw [hl])
  all_goals try pside
  have hsp2 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hkr2 : ∀ i, (i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) → (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hr i hi]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  xstep Hc
  have hpost : xjo15PPost Gr S f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; exact hsp2
    · intro i hi; rw [hgpr]; exact hkr2 i hi
  subst hl1
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %hpost Hlen Bc

end

section g
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- The grow path `0x40dbdf` (`r15 = len = cap ≠ 0`): `cap = 2 len; buf = xrealloc(buf, 2 len)`, then
the append at `0x40dbbe`. -/
theorem xjo15_pG {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {os : OS}
    {S b : Addr} {code : List Byte} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dbdf#64) (h4 : (f .GPR)[4]! = S)
    (h15 : (f .GPR)[15]! = BitVec.ofNat 64 code.length)
    (hr : xjo15Kp Gr f) (hn0 : 0 < code.length) (hn1 : code.length < 2 ^ 29) :
    ⊢ codeAt 0x40d9c9#64 xjo15DbCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      slots (S - 152#64) 19 -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xjo15PPost Gr S f'⌝ -∗ slots (S - 152#64) 19 -∗ xjOs os -∗
        ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (2 * code.length)) -∗
        gbuf b' (2 * code.length) (code ++ [0x3f#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold xjo15Kp at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := S - 8#64) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64) wc, ptsN_eq_bytes 8 (S + 0x60#64 + 8#64) b,
    ptsN_eq_bytes 8 (S - 8#64) w1]
  have g15 : gpr32 f 15 = BitVec.ofNat 32 code.length := by
    simp only [gpr32]; rw [hG, h15]; apply BitVec.eq_of_toNat_eq; simp
  have hz : (BitVec.ofNat 32 code.length == 0) = false := by
    simp only [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h; simp at this; omega
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hpb (v := b)
  all_goals try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h4, show S + 104#64 = S + 0x60#64 + 8#64 by bv_omega])
  all_goals try mside
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 (2 * code.length) := by
    simp only [gpr32]; rw [hgpr, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e2 := hgpr
  xstep Hc
  rw [g15, hx0, hz] at hgpr
  try simp only [BitVec.ofBool_false] at hgpr
  rw [if_neg (by decide)] at hgpr
  have e3 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have hx2 : gpr32 f 0 = BitVec.ofNat 32 (2 * code.length) := by
    simp only [gpr32]; rw [hG2, e3]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hx2' : G2[0]!.setWidth 32 = BitVec.ofNat 32 (2 * code.length) := by
    simp only [gpr32] at hx2; rw [hG2] at hx2; exact hx2
  have hsp2 : G2[4]! = S := by
    rw [e3, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  xstep Hc
  have h6 : (f .GPR)[6]! = BitVec.ofNat 64 (2 * code.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hx2]; exact cs_sext_ofNat (by omega)
  have hx3 : gpr32 f 0 = BitVec.ofNat 32 (2 * code.length) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hx2'
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp2]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 (2 * code.length)))
  all_goals try ((first | rw [hsp] | rw [hsp2]); rw [show S + 116#64 = S + 0x60#64 + 20#64 by bv_omega])
  all_goals try (rw [hx3])
  all_goals try pside
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp2]; rfl
  have e4 := hgpr
  generalize hG3 : f .GPR = G3 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40dbff#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e4, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 (2 * code.length) := by
    rw [hgpr, e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hx2]
    exact cs_sext_ofNat (by omega)
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e4, e3, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := code.length) (n := 2 * code.length) (bs := code) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show S - 8#64 - 144 = S - 152#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bc⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  ihave Hs := (slots_split (a := S - 152#64) (b := S - 8#64) 18 1 (by bv_omega)).2 $$ [Hs H0]
  · iframe
  clear hgpr e1 e3 e4 hcfg hrip M
  generalize hG4 : f2 .GPR = G4 at *
  have h43 : G4[4]! = S := by rw [h42]; bv_omega
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G4[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [h43, show S + 104#64 = S + 0x60#64 + 8#64 by bv_omega])
  all_goals try (subst hb2; mside)
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  subst hb2
  iapply xjo15_pT (Gr := Gr) (S := S) (b := G4[0]!) (cap := 2 * code.length) (code := code) hcfg hrip
    (by rw [hgpr]; exact h43)
    (by rw [hgpr])
    (by rw [hgpr, hk2 15 (by decide), hk1 15 (by decide)]; exact h15)
    (fun i hi => by
      rw [hgpr, hk2 i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]; omega),
        hk1 i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]; omega)]
      exact hr i hi)
    (by omega) (by omega) $$ Hc Hlen Bc
  iintro %f' %hp Hlen Bc
  iapply K $$ %f' %(G4[0]!) %hp Hs HW Hpb Hlen Hcap Bc

theorem xjo15_closeB {j b : Addr} {bs : List Byte} {y : Byte} {cap : Nat}
    (h2 : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs.length + 1)) ∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf b cap (bs ++ [y]) ⊢ xjBuf j (bs ++ [y]) := by
  iintro ⟨Hpb, Hlen, Hcap, Bc⟩
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show (bs ++ [y]).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
/-- `0x40dba6` → `0x40daaa`: `put8(j, 63)` (the `BTC` immediate), including the grow path. -/
theorem xjo15_pP {f : Regs} {pm : Perm} {os : OS} {S pmp : Addr} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dba6#64) (h4 : (f .GPR)[4]! = S - 32#64)
    (hn0 : 0 < s.buf.length) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d9c9#64 xjo15DbCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      slots (S - 152#64) 19 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜xjo15PPost (f .GPR) S f'⌝ -∗ slots (S - 152#64) 19 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp { s with buf := s.buf ++ [0x3f#8] } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW Hst K
  ihave ⟨HB, Hstc⟩ := xjo5_st_buf $$ Hst
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64) (BitVec.ofNat 32 s.buf.length),
    ptsN_eq_bytes 4 (S + 0x60#64 + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h4, show S - 32#64 + 144#64 = S + 0x60#64 + 16#64 by bv_omega])
  all_goals try pside
  have k15 : (f .GPR)[15]! = BitVec.ofNat 64 s.buf.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have e1 := hgpr
  xstep Hc
  have hk4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1, h4]; bv_omega
  have hk15 : (f .GPR)[15]! = BitVec.ofNat 64 s.buf.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]
    exact cs_sext_ofNat (by omega)
  have hx15 : gpr32 f 15 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hk15]; apply BitVec.eq_of_toNat_eq; simp
  have hkr : ∀ i, (i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) → (f .GPR)[i]! = G0[i]! := fun i hi => by
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear e1
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hk4, show S + 116#64 = S + 0x60#64 + 20#64 by bv_omega])
  all_goals try pside
  rw [hx15] at hzf
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : s.buf.length = cap
  · subst hc
    xstep Hc
    rw [if_pos (by simp)] at hrip
    iapply xjo15_pG (Gr := G0) (S := S) (b := b) (code := s.buf) hcfg hrip
      (by rw [hgpr]; exact hk4)
      (by rw [hgpr]; exact hk15)
      (fun i hi => by rw [hgpr]; exact hkr i hi)
      hn0 (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
    iintro %f' %b' %hp Hs HW Hpb Hlen Hcap Bc
    ihave HB := xjo15_closeB (j := S + 96#64) (bs := s.buf) (cap := 2 * s.buf.length) (h2 := by omega)
      (hl := hl) $$ [Hpb Hlen Hcap Bc]
    · iframe
    ihave Hst := Hstc $$ HB
    iapply K $$ %f' %hp Hs HW Hst
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    xstep Hc
    rw [if_neg (by rw [hne2]; decide)] at hrip
    rw [ptsN_eq_bytes 8 (S + 96#64 + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk4, show S + 104#64 = S + 96#64 + 8#64 by bv_omega])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xjo15_pT (Gr := G0) (S := S) (b := b) (cap := cap) (code := s.buf) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk15])
      (fun i hi => by
        rw [hgpr, ← hkr i hi]
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne])
      (by omega) (by omega) $$ Hc Hlen Bc
    iintro %f' %hp Hlen Bc
    ihave HB := xjo15_closeB (j := S + 96#64) (bs := s.buf) (cap := cap) (h2 := by omega) (hl := hl) $$ [Hpb Hlen Hcap Bc]
    · iframe
    ihave Hst := Hstc $$ HB
    iapply K $$ %f' %hp Hs HW Hst

end g

end SafeJIT.X86.Sep
