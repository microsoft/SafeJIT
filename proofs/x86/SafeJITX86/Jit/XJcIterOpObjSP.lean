import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjSB
import SafeJITX86.Jit.XJcIterOpObjGP

/-! # `xji_case` for `SET_PROP`: the inlined `put8(j, SHL_IMM)` (`0x40ef7e`, grow path `0x410b37`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoSpPCode : List Byte :=
  [0x48, 0x63, 0x94, 0x24, 0x80, 0x00, 0x00, 0x00, 0x41, 0x59, 0x41, 0x5a, 0x3b, 0x54, 0x24, 0x74,
   0x0f, 0x84, 0xa3, 0x1b, 0x00, 0x00, 0x48, 0x8b, 0x44, 0x24, 0x68, 0x8d, 0x4a, 0x01, 0xc6, 0x04,
   0x10, 0x03, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x89, 0x4c, 0x24, 0x70]
def xjoSpG0Code : List Byte :=
  [0x85, 0xd2, 0x0f, 0x85, 0x10, 0x01, 0x00, 0x00, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xb8, 0x00, 0x10,
   0x00, 0x00, 0x48, 0x8b, 0x7c, 0x24, 0x68, 0x89, 0x54, 0x24, 0x18, 0x89, 0x44, 0x24, 0x74, 0xe8,
   0x55, 0x56, 0xff, 0xff, 0x48, 0x63, 0x54, 0x24, 0x18, 0x48, 0x89, 0x44, 0x24, 0x68, 0xe9, 0x2f,
   0xe4, 0xff, 0xff]
def xjoSpG1Code : List Byte :=
  [0x8d, 0x04, 0x12, 0x48, 0x63, 0xf0, 0xe9, 0xef, 0xfe, 0xff, 0xff]

theorem xjo10_spP_code : textCode ⊢ codeAt 0x40ef7e#64 xjoSpPCode := textCode_code (by decide +kernel)
theorem xjo10_spG0_code : textCode ⊢ codeAt 0x410b37#64 xjoSpG0Code := textCode_code (by decide +kernel)
theorem xjo10_spG1_code : textCode ⊢ codeAt 0x410c4f#64 xjoSpG1Code := textCode_code (by decide +kernel)

/-- The state after the inlined `put8`: at `0x40efad` with `rsp = S`, `r8 = 1`, `r9 = 0`. -/
def xjo10SpPost (Gr : Vector (BitVec 64) 16) (S : Addr) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = 0x40efad#64 ∧ (f .GPR)[4]! = S ∧ (f .GPR)[8]! = 1#64 ∧ (f .GPR)[9]! = 0#64 ∧ xpK Gr f

section
variable [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
theorem xjo10_spT {Gr : Vector (BitVec 64) 16} {f : Regs} {S b : Addr} {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ef99#64) (h4 : (f .GPR)[4]! = S)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hlt : code.length < cap) :
    ⊢ codeAt 0x40ef7e#64 xjoSpPCode -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xjo10SpPost Gr S f'⌝ -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [3#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc
  have e1 := hgpr
  xstep Hc with Hb writes (bytesOf 1 (3#8 : BitVec 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0, h2])
  all_goals try pside
  xstep Hc
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (code.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e1, h4]
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try ((first | rw [hsp] | rw [h4]); rw [show S + 112#64 = S + 0x60#64 + 16#64 by bv_omega])
  all_goals try (rw [hl])
  all_goals try pside
  have hpost : xjo10SpPost Gr S f := by
    refine ⟨hcfg, hrip, ?_, ?_, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · exact (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  subst hl1
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %hpost Hlen Bc

end

section g
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- The grow path from `0x410c4f` (`rdx = len = cap ≠ 0`): `cap = 2 len; buf = xrealloc(buf, 2 len)`,
then the append at `0x40ef99`. -/
theorem xjo10_spG {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {os : OS}
    {S b : Addr} {code : List Byte} {wc w18 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x410c4f#64) (h4 : (f .GPR)[4]! = S)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hn0 : 0 < code.length) (hn1 : code.length < 2 ^ 29) :
    ⊢ codeAt 0x40ef7e#64 xjoSpPCode -∗ codeAt 0x410b37#64 xjoSpG0Code -∗ codeAt 0x410c4f#64 xjoSpG1Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      slots (S - 152#64) 19 -∗ xjOs os -∗ bytesAt (S + 0x18#64) rwPerm (bytesOf 4 w18) -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xjo10SpPost Gr S f'⌝ -∗ slots (S - 152#64) 19 -∗ xjOs os -∗
        bytesAt (S + 0x18#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 code.length)) -∗
        ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (2 * code.length)) -∗
        gbuf b' (2 * code.length) (code ++ [3#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Hg #Hg1 #HR #HΦ Hs HW H20 Hpb Hlen Hcap Bc K
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := S - 8#64) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64) wc, ptsN_eq_bytes 8 (S + 0x60#64 + 8#64) b,
    ptsN_eq_bytes 4 (S + 0x60#64 + 16#64) (BitVec.ofNat 32 code.length), ptsN_eq_bytes 8 (S - 8#64) w1]
  xstep Hg1
  have hx2 : gpr32 f 0 = BitVec.ofNat 32 (2 * code.length) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h2]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hg1
  xstep Hg1
  have h6 : (f .GPR)[6]! = BitVec.ofNat 64 (2 * code.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hx2]; exact cs_sext_ofNat (by omega)
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hdx : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 code.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2]
    apply BitVec.eq_of_toNat_eq; simp
  have hx0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (2 * code.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h2]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hg with Hpb (v := b)
  all_goals try (rw [hsp, show S + 104#64 = S + 0x60#64 + 8#64 by bv_omega])
  all_goals try mside
  have hdx3 : gpr32 f 2 = BitVec.ofNat 32 code.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hdx]
  have hsp3 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp]
  xstep Hg with H20 writes (bytesOf 4 (BitVec.ofNat 32 code.length))
  all_goals try ((first | rw [hsp3] | rw [hsp]); rw [show S + 24#64 = S + 0x18#64 by bv_omega])
  all_goals try (rw [hdx3])
  all_goals try pside
  have hx3 : gpr32 f 0 = BitVec.ofNat 32 (2 * code.length) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hx0]
  xstep Hg with Hcap writes (bytesOf 4 (BitVec.ofNat 32 (2 * code.length)))
  all_goals try ((first | rw [hsp3] | rw [hsp]); rw [show S + 116#64 = S + 0x60#64 + 20#64 by bv_omega])
  all_goals try (rw [hx3])
  all_goals try pside
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp]; rfl
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x410b5b#64 := ⟨_, rfl⟩
  xstep Hg with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 (2 * code.length) := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e2, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide)
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := code.length) (n := 2 * code.length) (bs := code) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show S - 8#64 - 144 = S - 152#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bc⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  ihave Hs := (slots_split (a := S - 152#64) (b := S - 8#64) 18 1 (by bv_omega)).2 $$ [Hs H0]
  · iframe
  clear hgpr e1 e2 hcfg hrip M
  generalize hG3 : f2 .GPR = G3 at *
  have h43 : G3[4]! = S := by rw [h42]; bv_omega
  xstep Hg with H20 (v := BitVec.ofNat 32 code.length)
  all_goals try (rw [h43, show S + 24#64 = S + 0x18#64 by bv_omega])
  all_goals try pside
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G3[0]! := ⟨_, rfl⟩
  xstep Hg with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h43, show S + 104#64 = S + 0x60#64 + 8#64 by bv_omega])
  all_goals try (subst hb2; mside)
  xstep Hg
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xjo10_spT (Gr := Gr) (S := S) (b := G3[0]!) (cap := 2 * code.length) (code := code) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h43])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega))
    (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        rw [hk2 _ (by decide), hk1 _ (by decide)])
    (by omega) $$ Hc Hlen Bc
  iintro %f' %hp Hlen Bc
  iapply K $$ %f' %(G3[0]!) %hp Hs HW H20 Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
/-- `0x40ef7e` → `0x40efad`: `put8(j, 3)` (the `SHL` immediate), including the grow path. -/
theorem xjo10_spP {f : Regs} {pm : Perm} {os : OS} {S pmp : Addr} {s : Jit.JS} {w18 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ef7e#64) (h4 : (f .GPR)[4]! = S - 16#64)
    (hn0 : 0 < s.buf.length) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40ef7e#64 xjoSpPCode -∗ codeAt 0x410b37#64 xjoSpG0Code -∗ codeAt 0x410c4f#64 xjoSpG1Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      slots (S - 152#64) 19 -∗ xjOs os -∗ bytesAt (S + 0x18#64) rwPerm (bytesOf 4 w18) -∗
      xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜xjo10SpPost (f .GPR) S f'⌝ -∗ slots (S - 152#64) 19 -∗ xjOs os -∗
        (∃ w : BitVec 32, bytesAt (S + 0x18#64) rwPerm (bytesOf 4 w)) -∗
        xjSt (S + 0x60#64) pmp { s with buf := s.buf ++ [3#8] } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  have hr : ∀ i ∈ calleeSaved, G0[i]! = G0[i]! := fun _ _ => rfl
  iintro #Hc #Hg #Hg1 #HR #HΦ Hs HW H20 Hst K
  ihave ⟨HB, Hstc⟩ := xjo10_xjB $$ Hst
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64) (BitVec.ofNat 32 s.buf.length),
    ptsN_eq_bytes 4 (S + 0x60#64 + 20#64) (BitVec.ofNat 32 cap)]
  ihave ⟨Hs17, Hs2⟩ := (slots_split (a := S - 152#64) (b := S - 16#64) 17 2 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs16, Hs8⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ Hs2
  ihave ⟨%wd, Hd⟩ := xjo5_cell $$ Hs16
  ihave ⟨%we, He⟩ := xjo5_cell $$ Hs8
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h4, show S - 16#64 + 128#64 = S + 0x60#64 + 16#64 by bv_omega])
  all_goals try pside
  have hs1 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hk2a : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have e1 := hgpr
  generalize hF1 : f .GPR = F1 at *
  xstep Hc with Hd (v := wd)
  all_goals try (rw [hs1])
  all_goals try pside
  have hs2 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs1]; bv_omega
  have e2 := hgpr
  generalize hF2 : f .GPR = F2 at *
  xstep Hc with He (v := we)
  all_goals try (rw [hs2])
  all_goals try pside
  ihave Hs16 := xjo5_uncell $$ Hd
  ihave Hs8 := xjo5_uncell $$ He
  ihave Hs2 := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).2 $$ [Hs16 Hs8]
  · iframe
  ihave Hs := (slots_split (a := S - 152#64) (b := S - 16#64) 17 2 (by bv_omega)).2 $$ [Hs17 Hs2]
  · iframe
  have hk4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs2]; bv_omega
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, hk2a]
  have hkr0 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := (fun i hi => by
      rw [hgpr, e2, e1]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne])
  clear e1 e2 hk2a hs1 hs2
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
  generalize hF3 : f .GPR = F3 at *
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hk4, show S + 116#64 = S + 0x60#64 + 20#64 by bv_omega])
  all_goals try (rw [h4, show S - 32#64 + 32#64 + 116#64 = S + 0x60#64 + 20#64 by bv_omega])
  all_goals try pside
  rw [hx2] at hzf
  have hk2' : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by rw [hgpr]; exact hk2
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by rw [hgpr]; exact hkr0 i hi
  have hk4' : (f .GPR)[4]! = S := by rw [hgpr]; exact hk4
  clear hk2 hx2 hk4
  generalize hG1 : f .GPR = G1 at *
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : s.buf.length = cap
  · subst hc
    xstep Hc
    rw [if_pos (by simp)] at hrip
    have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hgpr, hk2']; apply BitVec.eq_of_toNat_eq; simp; try omega
    xstep Hg
    rw [hx2] at hzf
    have hz : (BitVec.ofNat 32 s.buf.length == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h
      have := congrArg BitVec.toNat h; simp at this; omega
    xstep Hg
    rw [if_pos (by rw [hz]; decide)] at hrip
    iapply xjo10_spG (Gr := G0) (S := S) (b := b) (code := s.buf) hcfg hrip
      (by rw [hgpr]; exact hk4')
      (by rw [hgpr]; exact hk2')
      (fun i hi => by rw [hgpr]; exact hkr i hi)
      hn0 (by omega) $$ Hc Hg Hg1 HR HΦ Hs HW H20 Hpb Hlen Hcap Bc
    iintro %f' %b' %hp Hs HW H20 Hpb Hlen Hcap Bc
    ihave HB := xjo10_closeB (j := S + 96#64) (bs := s.buf) (cap := 2 * s.buf.length) (h2 := by omega)
      (hl := hl) $$ [Hpb Hlen Hcap Bc]
    · iframe
    ihave Hst := Hstc $$ HB
    iapply K $$ %f' %hp Hs HW [H20] Hst
    iexists _; iexact H20
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    xstep Hc
    rw [if_neg (by rw [hne2]; decide)] at hrip
    rw [ptsN_eq_bytes 8 (S + 96#64 + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk4', show S + 104#64 = S + 96#64 + 8#64 by bv_omega])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xjo10_spT (Gr := G0) (S := S) (b := b) (cap := cap) (code := s.buf) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4'])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk2'])
      (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
      (by omega) $$ Hc Hlen Bc
    iintro %f' %hp Hlen Bc
    ihave HB := xjo10_closeB (j := S + 96#64) (bs := s.buf) (cap := cap) (h2 := by omega) (hl := hl) $$ [Hpb Hlen Hcap Bc]
    · iframe
    ihave Hst := Hstc $$ HB
    iapply K $$ %f' %hp Hs HW [H20] Hst
    iexists w18; iexact H20

end g

end SafeJIT.X86.Sep
