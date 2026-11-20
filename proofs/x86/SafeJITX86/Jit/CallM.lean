/-
`CALL_M.constprop.0` (`0x40bc60`, `src/x86_64/jit.c`): four inlined `put8`s appending
`call [r13 + off]`.
-/
import SafeJITX86.Jit.PutBase
import SafeJITX86.Jit.Intf.Helpers

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `CallM`, `0x40bc60`–`0x40bdbf`. -/
def xcmCode : List Byte :=
  [0x55, 0x89, 0xf5, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0x48, 0x63, 0x57, 0x10, 0x48,
   0x8b, 0x7f, 0x08, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0xd4, 0x00, 0x00, 0x00, 0x8d, 0x42, 0x01, 0x89,
   0x43, 0x10, 0xc6, 0x04, 0x17, 0x41, 0x48, 0x63, 0x53, 0x10, 0x3b, 0x53, 0x14, 0x74, 0x51, 0x48,
   0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x89, 0x4b, 0x10, 0xc6, 0x04, 0x10, 0xff, 0x48, 0x63, 0x53,
   0x10, 0x3b, 0x53, 0x14, 0x74, 0x62, 0x48, 0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x89, 0x4b, 0x10,
   0xc6, 0x04, 0x10, 0x55, 0x48, 0x63, 0x53, 0x10, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0xc7, 0x00, 0x00,
   0x00, 0x48, 0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x89, 0x4b, 0x10, 0x40, 0x88, 0x2c, 0x10, 0x48,
   0x83, 0xc4, 0x08, 0x5b, 0x5d, 0xc3, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xd2, 0x75, 0x5c, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53,
   0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0xb6, 0xa4, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89,
   0x43, 0x08, 0xeb, 0x8f, 0x0f, 0x1f, 0x40, 0x00, 0x85, 0xd2, 0x75, 0x24, 0xbe, 0x00, 0x10, 0x00,
   0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53, 0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0x8e, 0xa4,
   0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0xe9, 0x7b, 0xff, 0xff, 0xff, 0x90,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xdf, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xa7, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xd2, 0x74, 0x24, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0x89, 0x53, 0x14, 0xe8, 0x4f, 0xa4, 0xff,
   0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0x48, 0x89, 0xc7, 0xe9, 0x0b, 0xff, 0xff,
   0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10,
   0x00, 0x00, 0xeb, 0xd5, 0x0f, 0x1f, 0x40, 0x00, 0x85, 0xd2, 0x75, 0x24, 0xbe, 0x00, 0x10, 0x00,
   0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53, 0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0x0e, 0xa4,
   0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0xe9, 0x16, 0xff, 0xff, 0xff, 0x90,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xdf, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

theorem xcm_code : textCode ⊢ codeAt 0x40bc60#64 xcmCode := textCode_code (by decide +kernel)

section s1

set_option maxHeartbeats 8000000 in
theorem xcm_t1 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr}
    {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bc7c#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h0 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hlt : code.length < cap) (hN : Np 0x40bc86#64) :
    ⊢ codeAt 0x40bc60#64 xcmCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xpPost Gr s Np f'⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0x41#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (code.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (0x41#8 : BitVec 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0, h2])
  all_goals try (rw [hr 5 (by decide)])
  all_goals try pside
  have hpost : xpPost Gr s Np f := by
    refine ⟨hcfg, by rw [hrip]; exact hN, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
    · exact (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  subst hl1
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %hpost Hlen Bc


set_option maxHeartbeats 8000000 in
theorem xcm_g1 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {s j b : Addr} {nc : Nat} {code : List Byte} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bd59#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h7 : (f .GPR)[7]! = b)
    (hr : xpK Gr f) (hn : code.length < nc) (hn1 : nc < 2 ^ 31) (hN : Np 0x40bc86#64) :
    ⊢ codeAt 0x40bc60#64 xcmCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xpPost Gr s Np f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (code ++ [0x41#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := s - 8) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (j + 20#64) wc, ptsN_eq_bytes 8 (j + 8#64) b,
    ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 code.length), ptsN_eq_bytes 8 (s - 8) w1]
  obtain ⟨c1, hc1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 nc := ⟨_, rfl⟩
  have hx : gpr32 f 2 = c1 := by
    simp only [gpr32, hG, h2, hc1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hcap writes (bytesOf 4 c1)
  all_goals try (rw [h3])
  all_goals try (rw [hx])
  all_goals try pside
  have hs8 : (f .GPR)[4]! - 8 = s - 8 := by
    first | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]) | rw [h4]
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bd61#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = s - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = b := by
    first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7])
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6])
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])) <;> exact hr _ (by decide)
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := code.length) (n := nc) (bs := code) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show s - 8 - 144 = s - 152 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = j := by rw [hk2 3 (by decide), hk1 3 (by decide), hj]
  xstep Hc with Hlen (v := BitVec.ofNat 32 code.length)
  all_goals try (rw [h32])
  all_goals try pside
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hc1 hb2
  iapply xcm_t1 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := G2[0]!) (cap := nc) (code := code) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    hj
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega))
    (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        rw [hk2 _ (by decide), hk1 _ (by decide)])
    hn hN $$ Hc Hlen Bc
  iintro %f' %hp Hlen Bc
  iapply K $$ %f' %(G2[0]!) %hp Hs HW Hpb Hlen Hcap Bc


set_option maxHeartbeats 8000000 in
theorem xcm_s1 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bc6b#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h7 : (f .GPR)[7]! = j)
    (hr : xpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bc60#64 xcmCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40bc86#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [0x41#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  generalize hNp : (fun r => r = 0x40bc86#64) = Np at *
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h7])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h7])
  all_goals try mside
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; try bv_omega
  have hk3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hk7 : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  clear hgpr
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    ihave Hpb := ptsN_of_bytes $$ Hpb
    by_cases hz : bs.length = 0
    ·
      rw [if_pos (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      xstep Hc
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := 0x41#8) (nc := 4096) (by omega) (by omega)) $$ K
      iapply xcm_g1 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk7])
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
    ·
      rw [if_neg (by
        have : BitVec.ofNat 32 bs.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 bs.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * bs.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := 0x41#8) (nc := (2 * bs.length)) (by omega) (by omega)) $$ K
      iapply xcm_g1 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk7])
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave K := (xp_close_room (P := xpPost Gr s Np) (Ψ := fun f' => WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})
      (y := 0x41#8) (by omega) (by omega)) $$ Hs HW Hpb Hcap K
    iapply xcm_t1 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := b) (cap := cap) (code := bs) hcfg hrip
      hk4 hj hk7 hk2 hkr
      (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc Hlen Bc K

end s1
section s2

set_option maxHeartbeats 8000000 in
theorem xcm_t2 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr}
    {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bc93#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hlt : code.length < cap) (hN : Np 0x40bc9d#64) :
    ⊢ codeAt 0x40bc60#64 xcmCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xpPost Gr s Np f'⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0xff#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (code.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (0xff#8 : BitVec 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0, h2])
  all_goals try (rw [hr 5 (by decide)])
  all_goals try pside
  have hpost : xpPost Gr s Np f := by
    refine ⟨hcfg, by rw [hrip]; exact hN, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
    · exact (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  subst hl1
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %hpost Hlen Bc


set_option maxHeartbeats 8000000 in
theorem xcm_g2 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {s j b : Addr} {nc : Nat} {code : List Byte} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bcee#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hr : xpK Gr f) (hn : code.length < nc) (hn1 : nc < 2 ^ 31) (hN : Np 0x40bc9d#64) :
    ⊢ codeAt 0x40bc60#64 xcmCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xpPost Gr s Np f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (code ++ [0xff#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := s - 8) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (j + 20#64) wc, ptsN_eq_bytes 8 (j + 8#64) b,
    ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 code.length), ptsN_eq_bytes 8 (s - 8) w1]
  obtain ⟨c1, hc1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 nc := ⟨_, rfl⟩
  have hx : gpr32 f 2 = c1 := by
    simp only [gpr32, hG, h2, hc1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hcap writes (bytesOf 4 c1)
  all_goals try (rw [h3])
  all_goals try (rw [hx])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h3])
  all_goals try mside
  have hs8 : (f .GPR)[4]! - 8 = s - 8 := by
    first | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]) | rw [h4]
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bcfa#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = s - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6])
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])) <;> exact hr _ (by decide)
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := code.length) (n := nc) (bs := code) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show s - 8 - 144 = s - 152 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = j := by rw [hk2 3 (by decide), hk1 3 (by decide), hj]
  xstep Hc with Hlen (v := BitVec.ofNat 32 code.length)
  all_goals try (rw [h32])
  all_goals try pside
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hc1 hb2
  iapply xcm_t2 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := G2[0]!) (cap := nc) (code := code) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    hj
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega))
    (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        rw [hk2 _ (by decide), hk1 _ (by decide)])
    hn hN $$ Hc Hlen Bc
  iintro %f' %hp Hlen Bc
  iapply K $$ %f' %(G2[0]!) %hp Hs HW Hpb Hlen Hcap Bc


set_option maxHeartbeats 8000000 in
theorem xcm_s2 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bc86#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bc60#64 xcmCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40bc9d#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [0xff#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  generalize hNp : (fun r => r = 0x40bc9d#64) = Np at *
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h3])
  all_goals try pside
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; try bv_omega
  have hk3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  clear hgpr
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    ihave Hpb := ptsN_of_bytes $$ Hpb
    by_cases hz : bs.length = 0
    ·
      rw [if_neg (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := 0xff#8) (nc := 4096) (by omega) (by omega)) $$ K
      iapply xcm_g2 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
    ·
      rw [if_pos (by
        have : BitVec.ofNat 32 bs.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 bs.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; rfl)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * bs.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := 0xff#8) (nc := (2 * bs.length)) (by omega) (by omega)) $$ K
      iapply xcm_g2 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave K := (xp_close_room (P := xpPost Gr s Np) (Ψ := fun f' => WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})
      (y := 0xff#8) (by omega) (by omega)) $$ Hs HW Hpb Hcap K
    iapply xcm_t2 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := b) (cap := cap) (code := bs) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk2])
      (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
      (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc Hlen Bc K

end s2
section s3

set_option maxHeartbeats 8000000 in
theorem xcm_t3 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr}
    {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bcaa#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hlt : code.length < cap) (hN : Np 0x40bcb4#64) :
    ⊢ codeAt 0x40bc60#64 xcmCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xpPost Gr s Np f'⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0x55#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (code.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (0x55#8 : BitVec 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0, h2])
  all_goals try (rw [hr 5 (by decide)])
  all_goals try pside
  have hpost : xpPost Gr s Np f := by
    refine ⟨hcfg, by rw [hrip]; exact hN, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
    · exact (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  subst hl1
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %hpost Hlen Bc


set_option maxHeartbeats 8000000 in
theorem xcm_g3 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {s j b : Addr} {nc : Nat} {code : List Byte} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bd16#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hr : xpK Gr f) (hn : code.length < nc) (hn1 : nc < 2 ^ 31) (hN : Np 0x40bcb4#64) :
    ⊢ codeAt 0x40bc60#64 xcmCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xpPost Gr s Np f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (code ++ [0x55#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := s - 8) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (j + 20#64) wc, ptsN_eq_bytes 8 (j + 8#64) b,
    ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 code.length), ptsN_eq_bytes 8 (s - 8) w1]
  obtain ⟨c1, hc1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 nc := ⟨_, rfl⟩
  have hx : gpr32 f 2 = c1 := by
    simp only [gpr32, hG, h2, hc1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hcap writes (bytesOf 4 c1)
  all_goals try (rw [h3])
  all_goals try (rw [hx])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h3])
  all_goals try mside
  have hs8 : (f .GPR)[4]! - 8 = s - 8 := by
    first | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]) | rw [h4]
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bd22#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = s - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6])
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])) <;> exact hr _ (by decide)
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := code.length) (n := nc) (bs := code) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show s - 8 - 144 = s - 152 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = j := by rw [hk2 3 (by decide), hk1 3 (by decide), hj]
  xstep Hc with Hlen (v := BitVec.ofNat 32 code.length)
  all_goals try (rw [h32])
  all_goals try pside
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hc1 hb2
  iapply xcm_t3 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := G2[0]!) (cap := nc) (code := code) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    hj
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega))
    (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        rw [hk2 _ (by decide), hk1 _ (by decide)])
    hn hN $$ Hc Hlen Bc
  iintro %f' %hp Hlen Bc
  iapply K $$ %f' %(G2[0]!) %hp Hs HW Hpb Hlen Hcap Bc


set_option maxHeartbeats 8000000 in
theorem xcm_s3 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bc9d#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bc60#64 xcmCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40bcb4#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [0x55#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  generalize hNp : (fun r => r = 0x40bcb4#64) = Np at *
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h3])
  all_goals try pside
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; try bv_omega
  have hk3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  clear hgpr
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    ihave Hpb := ptsN_of_bytes $$ Hpb
    by_cases hz : bs.length = 0
    ·
      rw [if_neg (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := 0x55#8) (nc := 4096) (by omega) (by omega)) $$ K
      iapply xcm_g3 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
    ·
      rw [if_pos (by
        have : BitVec.ofNat 32 bs.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 bs.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; rfl)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * bs.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := 0x55#8) (nc := (2 * bs.length)) (by omega) (by omega)) $$ K
      iapply xcm_g3 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave K := (xp_close_room (P := xpPost Gr s Np) (Ψ := fun f' => WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})
      (y := 0x55#8) (by omega) (by omega)) $$ Hs HW Hpb Hcap K
    iapply xcm_t3 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := b) (cap := cap) (code := bs) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk2])
      (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
      (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc Hlen Bc K

end s3
section s4

set_option maxHeartbeats 8000000 in
theorem xcm_t4 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr}
    {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bcc5#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hlt : code.length < cap) (hN : Np 0x40bccf#64) :
    ⊢ codeAt 0x40bc60#64 xcmCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xpPost Gr s Np f'⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [(Gr[5]!.setWidth 8)]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (code.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 ((Gr[5]!.setWidth 8) : BitVec 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0, h2])
  all_goals try (rw [hr 5 (by decide)])
  all_goals try pside
  have hpost : xpPost Gr s Np f := by
    refine ⟨hcfg, by rw [hrip]; exact hN, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
    · exact (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  subst hl1
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %hpost Hlen Bc


set_option maxHeartbeats 8000000 in
theorem xcm_g4 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {s j b : Addr} {nc : Nat} {code : List Byte} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bd96#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hr : xpK Gr f) (hn : code.length < nc) (hn1 : nc < 2 ^ 31) (hN : Np 0x40bccf#64) :
    ⊢ codeAt 0x40bc60#64 xcmCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xpPost Gr s Np f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (code ++ [(Gr[5]!.setWidth 8)]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := s - 8) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (j + 20#64) wc, ptsN_eq_bytes 8 (j + 8#64) b,
    ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 code.length), ptsN_eq_bytes 8 (s - 8) w1]
  obtain ⟨c1, hc1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 nc := ⟨_, rfl⟩
  have hx : gpr32 f 2 = c1 := by
    simp only [gpr32, hG, h2, hc1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hcap writes (bytesOf 4 c1)
  all_goals try (rw [h3])
  all_goals try (rw [hx])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h3])
  all_goals try mside
  have hs8 : (f .GPR)[4]! - 8 = s - 8 := by
    first | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]) | rw [h4]
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bda2#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = s - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6])
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])) <;> exact hr _ (by decide)
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := code.length) (n := nc) (bs := code) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show s - 8 - 144 = s - 152 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = j := by rw [hk2 3 (by decide), hk1 3 (by decide), hj]
  xstep Hc with Hlen (v := BitVec.ofNat 32 code.length)
  all_goals try (rw [h32])
  all_goals try pside
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hc1 hb2
  iapply xcm_t4 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := G2[0]!) (cap := nc) (code := code) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    hj
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega))
    (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        rw [hk2 _ (by decide), hk1 _ (by decide)])
    hn hN $$ Hc Hlen Bc
  iintro %f' %hp Hlen Bc
  iapply K $$ %f' %(G2[0]!) %hp Hs HW Hpb Hlen Hcap Bc


set_option maxHeartbeats 8000000 in
theorem xcm_s4 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bcb4#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bc60#64 xcmCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40bccf#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [(Gr[5]!.setWidth 8)]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  generalize hNp : (fun r => r = 0x40bccf#64) = Np at *
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h3])
  all_goals try pside
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; try bv_omega
  have hk3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  clear hgpr
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    ihave Hpb := ptsN_of_bytes $$ Hpb
    by_cases hz : bs.length = 0
    ·
      rw [if_neg (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := (Gr[5]!.setWidth 8)) (nc := 4096) (by omega) (by omega)) $$ K
      iapply xcm_g4 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
    ·
      rw [if_pos (by
        have : BitVec.ofNat 32 bs.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 bs.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; rfl)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * bs.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := (Gr[5]!.setWidth 8)) (nc := (2 * bs.length)) (by omega) (by omega)) $$ K
      iapply xcm_g4 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave K := (xp_close_room (P := xpPost Gr s Np) (Ψ := fun f' => WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})
      (y := (Gr[5]!.setWidth 8)) (by omega) (by omega)) $$ Hs HW Hpb Hcap K
    iapply xcm_t4 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := b) (cap := cap) (code := bs) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk2])
      (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
      (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc Hlen Bc K

end s4

theorem xcm_bytes (off : Int) (h1 : -128 ≤ off) (h2 : off < 128) :
    SafeJIT.X86.Jit.callMB SafeJIT.X86.Jit.R_HELPERS off = [0x41#8, 0xff#8, 0x55#8, BitVec.ofInt 8 off] := by
  have hm : SafeJIT.X86.Jit.modOf 13 off = 1 := by
    unfold SafeJIT.X86.Jit.modOf
    rw [if_neg (fun h => h.2 (by decide)), if_pos ⟨h1, h2⟩]
  unfold SafeJIT.X86.Jit.callMB SafeJIT.X86.Jit.emitB SafeJIT.X86.Jit.memB
  simp only [SafeJIT.X86.Jit.R_HELPERS, SafeJIT.X86.Jit.R13] at hm ⊢
  simp [hm, SafeJIT.X86.Jit.rexOf, SafeJIT.X86.Jit.RSP]

theorem xcm_ofInt8 (off : Int) :
    ((BitVec.ofInt 32 off).setWidth 64).setWidth 8 = BitVec.ofInt 8 off := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem xcm_arith (sp : BitVec 64) :
    (sp - 8 - 8 = sp - 16) ∧
    (sp - 8 - 8 - 8 = sp - 24) ∧
    (sp - 24 + 8#64 = sp - 16) ∧
    (sp - 24 + 8#64 + 8#64 = sp - 8) ∧
    (sp - 24 + 8#64 + 8#64 + 8#64 = sp) ∧
    (sp - 16 + 8#64 = sp - 8) ∧
    (sp - 8 + 8#64 = sp) ∧
    (sp - 24 - 152 = sp - 192 + BitVec.ofNat 64 (8 * 2)) ∧
    (sp - 24 = sp - 192 + BitVec.ofNat 64 (8 * 21)) ∧
    (sp - 16 = sp - 192 + BitVec.ofNat 64 (8 * 22)) ∧
    (sp - 8 = sp - 192 + BitVec.ofNat 64 (8 * 23)) ∧
    (sp - 24 + 8#64 + 8 = sp - 8) ∧
    (sp - 24 + 8#64 + 8 + 8 = sp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem xcm_e8 (sp a b : BitVec 64) (ha : a = 8) (hb : b = 8) : sp - 24 + a + b = sp - 8 := by
  subst ha hb; bv_omega

theorem xcm_e16 (sp a : BitVec 64) (ha : a = 16) : sp - 24 + a = sp - 8 := by
  subst ha; bv_omega

theorem xcm_e0 (sp a b c : BitVec 64) (ha : a = 8) (hb : b = 8) (hc : c = 8) : sp - 24 + a + b + c = sp := by
  subst ha hb hc; bv_omega

theorem xcm_e24 (sp a : BitVec 64) (ha : a = 24) : sp - 24 + a = sp := by
  subst ha; bv_omega

set_option maxHeartbeats 8000000 in
spec_holds call_m_spec := by
  replace hrip : f .RIP = 0x40bc60#64 := hrip
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  obtain ⟨xe1, xe2, xe3, xe4, xe5, xe6, xe7, xc1, xc2, xc3, xc4, xe8, xe9⟩ := xcm_arith sp
  iintro #HR #HΦ Hs HW HB Hra K
  ihave #Hc := (rtCtx_text.trans xcm_code) $$ HR
  ihave ⟨Hs, Hs3⟩ := (slots_split (b := sp - 24) 21 3 xc2).1 $$ Hs
  ihave ⟨Hsub, Hs3⟩ := (slots_split (b := sp - 16) 1 2 (by clear h6 ho1 ho2 hl; bv_omega)).1 $$ Hs3
  ihave ⟨⟨%w1, S1⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 8) (by clear h6 ho1 ho2 hl; bv_omega) $$ Hs3
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs3
  ihave ⟨Hs2, Hs⟩ := (slots_split (b := sp - 24 - 152) 2 19 xc1).1 $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 8) w0]
  xstep Hc with S0 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have h6p : (f .GPR)[6]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  have h4a : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h3a : (f .GPR)[3]! = Gr[3]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  rw [ptsN_eq_bytes 8 (sp - 16) w1]
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [h4a])
  all_goals try (rw [h3a])
  all_goals try (rw [xe1])
  all_goals try mside
  xstep Hc
  xstep Hc
  obtain ⟨G1, hG1⟩ : ∃ G1, f .GPR = G1 := ⟨_, rfl⟩
  have hj : G1[3]! = j := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have h7' : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have h4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact xe2
  have h5 : G1[5]!.setWidth 8 = BitVec.ofInt 8 off := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    unfold gpr32; rw [h6p, h6]; exact xcm_ofInt8 off
  have hG1i : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → G1[i]! = Gr[i]! := by
    intro i hi h3 h5
    rw [← hG1, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h3 | exact absurd rfl h5 |
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply xcm_s1 (Gr := G1) (pm := pm) (bs := bs) hcfg hrip h4 hj h7' (fun i _ => by rw [hG1])
    (by omega) $$ Hc HR HΦ Hs HW HB
  iintro %f1 %⟨hc1, hr1, h41, hk1⟩ Hs HW HB
  clear hgpr hcfg hrip
  iapply xcm_s2 (Gr := G1) (pm := pm) hc1 hr1 h41 hj hk1
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HW HB
  iapply xcm_s3 (Gr := G1) (pm := pm) hc2 hr2 h42 hj hk2
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %f3 %⟨hc3, hr3, h43, hk3⟩ Hs HW HB
  iapply xcm_s4 (Gr := G1) (pm := pm) hc3 hr3 h43 hj hk3
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %f5 %⟨hcfg, hr5, h45, hk5⟩ Hs HW HB
  have hB : (bs ++ [0x41#8] ++ [0xff#8] ++ [0x55#8] ++ [G1[5]!.setWidth 8]) =
      bs ++ SafeJIT.X86.Jit.callMB SafeJIT.X86.Jit.R_HELPERS off := by
    rw [xcm_bytes off ho1 ho2, h5]; simp
  rw [hB]
  unfold xpK at hk5
  generalize hG5 : f5 .GPR = G5 at *
  have hrip : f5 .RIP = 0x40bccf#64 := hr5
  clear hr5 hr3 hr2 hr1
  xstep Hc
  have h4b : (f5 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h45]; exact xe3
  xstep Hc with S1 (v := Gr[3]!)
  all_goals try (rw [h4b])
  all_goals try (rw [h45, xe3])
  all_goals try mside
  have h4c : (f5 .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h45, h4b]
    first | exact xe6 | exact xe4 | exact xcm_e8 sp _ _ rfl rfl | exact xcm_e16 sp _ rfl
  xstep Hc with S0 (v := Gr[5]!)
  all_goals try (rw [h4c])
  all_goals try (rw [h45, xe4])
  all_goals try (rw [h45, xe8])
  all_goals try mside
  have h4d : (f5 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h45, h4c]
    first | exact xe9 | exact xe7 | exact xe5 | exact xcm_e0 sp _ _ _ rfl rfl rfl | exact xcm_e24 sp _ rfl
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4d])
  all_goals try (rw [h45, xe5])
  all_goals try (rw [h45, xe9])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f5 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h45, h4d]
      all_goals first | rw [xe9] | rw [xe5] | rw [xe7]
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        rw [hk5 _ (by decide), hG1i _ (by decide) (by decide) (by decide)]
  ihave S0 := ptsN_of_bytes $$ S0
  ihave S0 := slots_of_ptsN $$ S0
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave Hl := slots_cat 2 19 xc1 $$ Hs2 Hs
  ihave Hl := slots_cat 21 1 xc2 $$ Hl Hsub
  ihave Hl := slots_cat 22 1 xc3 $$ Hl S1
  ihave Hs := slots_cat 23 1 xc4 $$ Hl S0
  iapply K $$ %f5 %hret [Hs HW HB] Hra
  isplitl [Hs]
  · iexact Hs
  isplitl [HW]
  · iexact HW
  iexact HB


end SafeJIT.X86.Sep
