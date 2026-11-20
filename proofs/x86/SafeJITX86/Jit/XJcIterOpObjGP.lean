import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjGC
import SafeJITX86.Jit.SetBool

/-! # `xji_case` for `GET_PROP`: the inlined `put8(j, SHL_IMM)` (`0x410905`, grow path `0x410d92`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoGpPCode : List Byte :=
  [0x48, 0x63, 0x94, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x20, 0x3b, 0x54, 0x24, 0x74,
   0x0f, 0x84, 0x77, 0x04, 0x00, 0x00, 0x48, 0x8b, 0x44, 0x24, 0x68, 0x8d, 0x4a, 0x01, 0xc6, 0x04,
   0x10, 0x03, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x89, 0x4c, 0x24, 0x70]

def xjoGpGCode : List Byte :=
  [0x85, 0xd2, 0x0f, 0x84, 0x20, 0x01, 0x00, 0x00, 0x8d, 0x04, 0x12, 0x48, 0x63, 0xf0, 0x48, 0x8b,
   0x7c, 0x24, 0x68, 0x89, 0x54, 0x24, 0x20, 0x89, 0x44, 0x24, 0x74, 0xe8, 0xfe, 0x53, 0xff, 0xff,
   0x48, 0x63, 0x54, 0x24, 0x20, 0x48, 0x89, 0x44, 0x24, 0x68, 0xe9, 0x5f, 0xfb, 0xff, 0xff]

theorem xjo10_gpP_code : textCode ⊢ codeAt 0x410905#64 xjoGpPCode := textCode_code (by decide +kernel)
theorem xjo10_gpG_code : textCode ⊢ codeAt 0x410d92#64 xjoGpGCode := textCode_code (by decide +kernel)

/-- The state after the inlined `put8`: back at `0x410934` with `rsp = S`, `r8 = 1`, `r9 = 0`. -/
def xjo10GpPost (Gr : Vector (BitVec 64) 16) (S : Addr) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = 0x410934#64 ∧ (f .GPR)[4]! = S ∧ (f .GPR)[8]! = 1#64 ∧ (f .GPR)[9]! = 0#64 ∧ xpK Gr f

section
variable [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
theorem xjo10_gpT {Gr : Vector (BitVec 64) 16} {f : Regs} {S b : Addr} {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x410920#64) (h4 : (f .GPR)[4]! = S)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hlt : code.length < cap) :
    ⊢ codeAt 0x410905#64 xjoGpPCode -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xjo10GpPost Gr S f'⌝ -∗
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
  have hpost : xjo10GpPost Gr S f := by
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
/-- The grow path from `0x410d9a` (`rdx = len = cap ≠ 0`): `cap = 2 len; buf = xrealloc(buf, 2 len)`,
then the append at `0x410920`. -/
theorem xjo10_gpG {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {os : OS}
    {S b : Addr} {code : List Byte} {wc w20 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x410d9a#64) (h4 : (f .GPR)[4]! = S)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hn0 : 0 < code.length) (hn1 : code.length < 2 ^ 29) :
    ⊢ codeAt 0x410905#64 xjoGpPCode -∗ codeAt 0x410d92#64 xjoGpGCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      slots (S - 152#64) 19 -∗ xjOs os -∗ bytesAt (S + 0x20#64) rwPerm (bytesOf 4 w20) -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xjo10GpPost Gr S f'⌝ -∗ slots (S - 152#64) 19 -∗ xjOs os -∗
        bytesAt (S + 0x20#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 code.length)) -∗
        ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (2 * code.length)) -∗
        gbuf b' (2 * code.length) (code ++ [3#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Hg #HR #HΦ Hs HW H20 Hpb Hlen Hcap Bc K
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := S - 8#64) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64) wc, ptsN_eq_bytes 8 (S + 0x60#64 + 8#64) b,
    ptsN_eq_bytes 4 (S + 0x60#64 + 16#64) (BitVec.ofNat 32 code.length), ptsN_eq_bytes 8 (S - 8#64) w1]
  xstep Hg
  have hx2 : gpr32 f 0 = BitVec.ofNat 32 (2 * code.length) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h2]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hg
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
  all_goals try ((first | rw [hsp3] | rw [hsp]); rw [show S + 32#64 = S + 0x20#64 by bv_omega])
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x410db2#64 := ⟨_, rfl⟩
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
  all_goals try (rw [h43, show S + 32#64 = S + 0x20#64 by bv_omega])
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
  iapply xjo10_gpT (Gr := Gr) (S := S) (b := G3[0]!) (cap := 2 * code.length) (code := code) hcfg hrip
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

theorem xjo10_closeB {j b : Addr} {bs : List Byte} {y : Byte} {cap : Nat}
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
/-- `0x410905` → `0x410934`: `put8(j, 3)` (the `SHL` immediate), including the grow path. -/
theorem xjo10_gpP {f : Regs} {pm : Perm} {os : OS} {S pmp : Addr} {s : Jit.JS} {w20 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x410905#64) (h4 : (f .GPR)[4]! = S - 32#64)
    (hn0 : 0 < s.buf.length) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x410905#64 xjoGpPCode -∗ codeAt 0x410d92#64 xjoGpGCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      slots (S - 152#64) 19 -∗ xjOs os -∗ bytesAt (S + 0x20#64) rwPerm (bytesOf 4 w20) -∗
      xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜xjo10GpPost (f .GPR) S f'⌝ -∗ slots (S - 152#64) 19 -∗ xjOs os -∗
        (∃ w : BitVec 32, bytesAt (S + 0x20#64) rwPerm (bytesOf 4 w)) -∗
        xjSt (S + 0x60#64) pmp { s with buf := s.buf ++ [3#8] } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  have hr : ∀ i ∈ calleeSaved, G0[i]! = G0[i]! := fun _ _ => rfl
  iintro #Hc #Hg #HR #HΦ Hs HW H20 Hst K
  ihave ⟨HB, Hstc⟩ := xjo10_xjB $$ Hst
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64) (BitVec.ofNat 32 s.buf.length),
    ptsN_eq_bytes 4 (S + 0x60#64 + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h4, show S - 32#64 + 144#64 = S + 0x60#64 + 16#64 by bv_omega])
  all_goals try pside
  xstep Hc
  have hk4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hk4, show S + 116#64 = S + 0x60#64 + 20#64 by bv_omega])
  all_goals try (rw [h4, show S - 32#64 + 32#64 + 116#64 = S + 0x60#64 + 20#64 by bv_omega])
  all_goals try pside
  rw [hx2] at hzf
  have hk2' : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne])
  have hk4' : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h4]; bv_omega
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
    rw [if_neg (by rw [hz]; decide)] at hrip
    iapply xjo10_gpG (Gr := G0) (S := S) (b := b) (code := s.buf) hcfg hrip
      (by rw [hgpr]; exact hk4')
      (by rw [hgpr]; exact hk2')
      (fun i hi => by rw [hgpr]; exact hkr i hi)
      hn0 (by omega) $$ Hc Hg HR HΦ Hs HW H20 Hpb Hlen Hcap Bc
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
    iapply xjo10_gpT (Gr := G0) (S := S) (b := b) (cap := cap) (code := s.buf) hcfg hrip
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
    iexists w20; iexact H20

end g

end SafeJIT.X86.Sep
