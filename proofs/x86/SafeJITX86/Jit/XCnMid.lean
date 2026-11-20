/-
`canon_nan.constprop.0` (`0x40c5f0`, `src/x86_64/jit.c`): from `0x40c66e` (after the zero loop)
through the `LI` call to the patch loop's exit (`0x40c6ad`).
-/
import SafeJITX86.Jit.XCnPatch

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xcn_sub4' (P : Nat) (hl : P + 4 < 2 ^ 29) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (P + 4) + 18446744073709551612#64))) =
      BitVec.ofNat 32 P := by bv_omega

theorem xcn_sub10 (L : Nat) (hl : L + 10 < 2 ^ 29) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (L + 10) - BitVec.ofNat 32 L)) = 10#32 := by bv_omega

theorem xcn_liLen : (Jit.liB 0 Jit.CANON_NAN.toInt).length = 10 := by decide

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]
variable {os : OS} {E : CoPset} {Φ : Byte → IP}

theorem xcn_close {j b : Addr} {cap : Nat} {bs : List Byte}
    (h : cap ≤ max 4096 (2 * bs.length) ∧ bs.length < 2 ^ 29) :
    ⊢ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗ xjBuf j bs := by
  iintro Hpb Hlen Hcap Bc
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; exact h
  iframe Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
theorem xcn_mid {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j : Addr} {P : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c66e#64) (h4 : (f .GPR)[4]! = sp - 24) (hj : Gr[3]! = j)
    (h5 : Gr[5]! = 0#64) (hr : xpK Gr f) (hal : sp.toNat % 16 = 8) (hsl : 344 ≤ sp.toNat)
    (hl : P.length + 4 + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40c5f0#64 xcnCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 38 -∗ slots (sp - 32) 1 -∗
      xjOs os -∗ xjBuf j (P ++ [0#8, 0#8, 0#8, 0#8]) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c6ad#64 ∧ (f' .GPR)[4]! = sp - 24 ∧
          ∀ k ∈ [3, 13, 14, 15], (f' .GPR)[k]! = Gr[k]!⌝ -∗
        slots (sp - 336) 38 -∗ slots (sp - 32) 1 -∗ xjOs os -∗
        xjBuf j (P ++ Jit.le32 10#32 ++ Jit.liB 0 Jit.CANON_NAN.toInt) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  generalize hbs : P ++ [0#8, 0#8, 0#8, 0#8] = bs
  have hbl : bs.length = P.length + 4 := by rw [← hbs]; simp
  iintro #Hc #HR #HΦ Hs Hra HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w, Pr⟩, -⟩ := slots_succ.1 $$ Hra
  rw [ptsN_eq_bytes 8 (sp - 32) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c686#64 := ⟨_, rfl⟩
  xstep Hc with Pr writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [h4, show sp - 24 - 8 = sp - 32 by bv_omega])
  all_goals try (rw [show sp - 24 - 8 = sp - 32 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  obtain ⟨G1, hG1⟩ : ∃ G1, f .GPR = G1 := ⟨_, rfl⟩
  have g12 : G1[12]! = BitVec.ofNat 64 bs.length := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have g5 : G1[5]! = 0#64 := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hr 5 (by decide), h5]
  have gK : ∀ k ∈ [3, 13, 14, 15], G1[k]! = Gr[k]! := by
    intro k hk; rw [← hG1, hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide)
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HB := xcn_close ⟨hc1, hc2⟩ $$ Hpb Hlen Hcap Bc
  have hcn : Jit.CANON_NAN.toInt = 0x7FF8000000000000 := by decide
  have M := li_spec (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (j := j) (bs := bs) (d := 0) (v := Jit.CANON_NAN.toInt) hcfg hrip rfl
    (by rw [h4d]; bv_omega) (by rw [h4d]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [hcn]; rfl)
    (by decide) (by rw [hcn]; omega) (by rw [hcn]; omega) (by omega)
  rw [h4d, show sp - 32 - 304 = sp - 336 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW HB Pr
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, HB⟩ Pr
  subst hra1
  ihave Pr := xeb_slot $$ Pr
  clear hgpr hcfg hrip
  have hrip : f2 .RIP = 0x40c686#64 := hrip2
  have hcfg := hcfg2
  have k3 : (f2 .GPR)[3]! = j := by rw [hk2 3 (by decide), hG1, gK 3 (by decide), hj]
  have k12 : (f2 .GPR)[12]! = BitVec.ofNat 64 bs.length := by rw [hk2 12 (by decide), hG1, g12]
  generalize hbs2 : bs ++ Jit.liB 0 Jit.CANON_NAN.toInt = bs2
  have hbl2 : bs2.length = bs.length + 10 := by rw [← hbs2]; simp [xcn_liLen]
  ihave ⟨%b, %cap, %⟨hd1, hd2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs2.length)]
  have k5 : (f2 .GPR)[5]! = 0#64 := by rw [hk2 5 (by decide), hG1, g5]
  have kK : ∀ k ∈ [3, 13, 14, 15], (f2 .GPR)[k]! = Gr[k]! := by
    intro k hk
    have hc : k ∈ calleeSaved := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]; omega
    rw [hk2 k hc, hG1, gK k hk]
  generalize hG2 : f2 .GPR = G2 at *
  clear hk2
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs2.length)
  all_goals try (rw [k3])
  all_goals try pside
  xstep Hc
  have hx6 : gpr32 f 6 = BitVec.ofNat 32 bs2.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have hx12 : gpr32 f 12 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k12]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 P.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k12]
    rw [hbl]; exact xcn_sub4' _ (by omega)
  xstep Hc
  rw [hx6, hx12] at hgpr
  have hx0' : gpr32 f 0 = BitVec.ofNat 32 P.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k12]
    rw [hbl]; exact xcn_sub4' _ (by omega)
  xstep Hc
  rw [hx0'] at hgpr
  have e0 : (f .GPR)[0]! = BitVec.ofNat 64 P.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega)
  have e6 : (f .GPR)[6]!.setWidth 32 = 10#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hbl2]; exact xcn_sub10 _ (by omega)
  have e5 : (f .GPR)[5]! = 0#64 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k5]
  have e3 : (f .GPR)[3]! = j := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k3]
  have e4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42]; bv_omega
  have eK : ∀ k ∈ [3, 13, 14, 15], (f .GPR)[k]! = Gr[k]! := by
    intro k hk; rw [hgpr, ← kK k hk]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave Hlen := ptsN_of_bytes $$ Hlen
  have hnl : (P ++ Jit.le32 10#32 ++ Jit.liB 0 Jit.CANON_NAN.toInt).length = bs2.length := by
    rw [hbl2, hbl]; simp [xcn_liLen, Jit.le32]; try omega
  have hcl : cap ≤ max 4096 (2 * (P ++ Jit.le32 10#32 ++ Jit.liB 0 Jit.CANON_NAN.toInt).length) ∧
      (P ++ Jit.le32 10#32 ++ Jit.liB 0 Jit.CANON_NAN.toInt).length < 2 ^ 29 := by rw [hnl]; exact ⟨hd1, hd2⟩
  rw [← hnl, ← hbs2, ← hbs]
  iapply (xcn_patch (P := P) (T := Jit.liB 0 Jit.CANON_NAN.toInt) hcfg hrip e3 e5 e0 e6
    (by simp [xcn_liLen]; omega)) $$ Hc Hpb Bc
  iintro %f' %⟨hc', hr', hk'⟩ Hpb Bc
  ihave HB := xcn_close hcl $$ Hpb Hlen Hcap Bc
  iapply K $$ %f' %⟨hc', hr', by rw [hk' 4 (by decide), e4], fun k hk => by
    rw [hk' k (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk ⊢; omega), eK k hk]⟩
    Hs Pr HW HB

end SafeJIT.X86.Sep
