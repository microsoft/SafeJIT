/-
`branch_fwd` (`0x408550`, `src/x86_64/jit.c`): five inlined `put8`s appending `jmp rel32` / `jcc rel32`
with a zero `rel32`.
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

/-- The bytes of `branch_fwd`, `0x408550`–`0x4086cf`. -/
def xbfCode : List Byte :=
  [0x55, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0x48, 0x63, 0x57, 0x10, 0x8b, 0x47, 0x14,
   0x48, 0x8b, 0x7f, 0x08, 0x83, 0xfe, 0xff, 0x0f, 0x84, 0xfb, 0x00, 0x00, 0x00, 0x89, 0xf5, 0x39,
   0xc2, 0x0f, 0x84, 0x89, 0x00, 0x00, 0x00, 0x8d, 0x42, 0x01, 0x40, 0x80, 0xcd, 0x80, 0x89, 0x43,
   0x10, 0xc6, 0x04, 0x17, 0x0f, 0x48, 0x63, 0x53, 0x10, 0x3b, 0x53, 0x14, 0x74, 0x42, 0x48, 0x8b,
   0x43, 0x08, 0x8d, 0x4a, 0x01, 0x89, 0x4b, 0x10, 0x40, 0x88, 0x2c, 0x10, 0xbd, 0x04, 0x00, 0x00,
   0x00, 0x48, 0x63, 0x53, 0x10, 0x48, 0x8b, 0x7b, 0x08, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0x7e, 0x00,
   0x00, 0x00, 0x8d, 0x42, 0x01, 0x89, 0x43, 0x10, 0xc6, 0x04, 0x17, 0x00, 0x83, 0xed, 0x01, 0x75,
   0xe0, 0x8b, 0x43, 0x10, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0x83, 0xe8, 0x04, 0xc3, 0x66, 0x90,
   0x85, 0xd2, 0x0f, 0x85, 0xb8, 0x00, 0x00, 0x00, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10,
   0x00, 0x00, 0x89, 0x53, 0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0xc2, 0xdb, 0xff, 0xff, 0x48, 0x63,
   0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0xeb, 0x9a, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xd2, 0x75, 0x7c, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53,
   0x14, 0xe8, 0x9a, 0xdb, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0x48, 0x89,
   0xc7, 0xe9, 0x51, 0xff, 0xff, 0xff, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xd2, 0x74, 0x24, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0x89, 0x53, 0x14, 0xe8, 0x6f, 0xdb, 0xff,
   0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0x48, 0x89, 0xc7, 0xe9, 0x61, 0xff, 0xff,
   0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10,
   0x00, 0x00, 0xeb, 0xd5, 0x0f, 0x1f, 0x40, 0x00, 0x39, 0xc2, 0x74, 0x34, 0x8d, 0x42, 0x01, 0x89,
   0x43, 0x10, 0xc6, 0x04, 0x17, 0xe9, 0xe9, 0x21, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0x87, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xe9, 0x48, 0xff, 0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x85, 0xd2, 0x74, 0x1c, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0x89, 0x53, 0x14, 0xe8, 0xff, 0xda, 0xff,
   0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0x48, 0x89, 0xc7, 0xeb, 0xae, 0x66, 0x90,
   0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0xeb, 0xdd, 0x0f, 0x1f, 0x40, 0x00]

/-- The callee-saved registers after `or bpl, 0x80`. -/
def xbfG (Gr : Vector (BitVec 64) 16) : Vector (BitVec 64) 16 := Gr.set! 5 (Gr[5]! ||| 0x80#64)

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

theorem xbf_or80 (x : BitVec 64) :
    x &&& ~~~255#64 ||| BitVec.setWidth 64 (BitVec.setWidth 8 x ||| 128#8) = x ||| 0x80#64 := by
  bv_decide

theorem xbf_code : textCode ⊢ codeAt 0x408550#64 xbfCode := textCode_code (by decide +kernel)

section s1

set_option maxHeartbeats 8000000 in
theorem xbf_t1 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr}
    {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408577#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h0 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hlt : code.length < cap) (hN : Np 0x408585#64) :
    ⊢ codeAt 0x408550#64 xbfCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xpPost (xbfG Gr) s Np f'⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0xf#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc
  have h5a : gprAt f 5 = G0[5]! := by
    simp only [gprAt]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [h5a, xbf_or80] at hgpr
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (code.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 (0xf#8 : BitVec 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0, h2])
  all_goals try (rw [hr 5 (by decide)])
  all_goals try pside
  have hpost : xpPost (xbfG Gr) s Np f := by
    refine ⟨hcfg, by rw [hrip]; exact hN, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
    · exact (fun i hi => by
        rw [hgpr]; unfold xbfG
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
          rw [hr _ (by decide)])
  subst hl1
  rw [xp_byte code]
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %hpost Hlen Bc


set_option maxHeartbeats 8000000 in
theorem xbf_g1 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {s j b : Addr} {nc : Nat} {code : List Byte} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40860e#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h7 : (f .GPR)[7]! = b)
    (hr : xpK Gr f) (hn : code.length < nc) (hn1 : nc < 2 ^ 31) (hN : Np 0x408585#64) :
    ⊢ codeAt 0x408550#64 xbfCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xpPost (xbfG Gr) s Np f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (code ++ [0xf#8]) -∗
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408616#64 := ⟨_, rfl⟩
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
  iapply xbf_t1 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := G2[0]!) (cap := nc) (code := code) hcfg hrip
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
theorem xbf_s1 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte} {b : Addr} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40856f#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 cap) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hr : xpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x408550#64 xbfCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost (xbfG Gr) s (fun r => r = 0x408585#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [0xf#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  generalize hNp : (fun r => r = 0x408585#64) = Np at *
  unfold xpK at hr
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, h2]; apply BitVec.eq_of_toNat_eq; simp
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 cap := by
    simp only [gpr32, h0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  generalize hG : f .GPR = G0 at *
  xstep Hc
  rw [hx2, hx0] at hzf
  xstep Hc
  have hk4 : G0[4]! = s := h4
  have hk3 : G0[3]! = j := h3
  have hk2 : G0[2]! = BitVec.ofNat 64 bs.length := h2
  have hk7 : G0[7]! = b := h7
  have hkr : ∀ i ∈ calleeSaved, G0[i]! = Gr[i]! := hr
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    ihave Hpb := ptsN_of_bytes $$ Hpb
    by_cases hz : bs.length = 0
    ·
      rw [if_neg (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      ihave K := (xp_close_grow (P := xpPost (xbfG Gr) s Np) (y := 0xf#8) (nc := 4096) (by omega) (by omega)) $$ K
      iapply xbf_g1 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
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
      ihave K := (xp_close_grow (P := xpPost (xbfG Gr) s Np) (y := 0xf#8) (nc := (2 * bs.length)) (by omega) (by omega)) $$ K
      iapply xbf_g1 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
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
    ihave K := (xp_close_room (P := xpPost (xbfG Gr) s Np) (Ψ := fun f' => WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})
      (y := 0xf#8) (by omega) (by omega)) $$ Hs HW Hpb Hcap K
    iapply xbf_t1 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := b) (cap := cap) (code := bs) hcfg hrip
      (by rw [hgpr]; exact hk4) hj (by rw [hgpr]; exact hk7) (by rw [hgpr]; exact hk2) (by unfold xpK; rw [hgpr]; exact hkr)
      (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc Hlen Bc K

end s1
section s2

set_option maxHeartbeats 8000000 in
theorem xbf_t2 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr}
    {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408592#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hlt : code.length < cap) (hN : Np 0x40859c#64) :
    ⊢ codeAt 0x408550#64 xbfCode -∗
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
theorem xbf_g2 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {s j b : Addr} {nc : Nat} {code : List Byte} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4085e2#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hr : xpK Gr f) (hn : code.length < nc) (hn1 : nc < 2 ^ 31) (hN : Np 0x40859c#64) :
    ⊢ codeAt 0x408550#64 xbfCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4085ee#64 := ⟨_, rfl⟩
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
  iapply xbf_t2 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := G2[0]!) (cap := nc) (code := code) hcfg hrip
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
theorem xbf_s2 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408585#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x408550#64 xbfCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x40859c#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [(Gr[5]!.setWidth 8)]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  generalize hNp : (fun r => r = 0x40859c#64) = Np at *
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
      iapply xbf_g2 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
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
      iapply xbf_g2 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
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
    iapply xbf_t2 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := b) (cap := cap) (code := bs) hcfg hrip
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
theorem xbf_t3 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr}
    {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40866c#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h0 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hlt : code.length < cap) (hN : Np 0x408676#64) :
    ⊢ codeAt 0x408550#64 xbfCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xpPost Gr s Np f'⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0xe9#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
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
  xstep Hc with Hb writes (bytesOf 1 (0xe9#8 : BitVec 8))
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
theorem xbf_g3 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {s j b : Addr} {nc : Nat} {code : List Byte} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4086a9#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h7 : (f .GPR)[7]! = b)
    (hr : xpK Gr f) (hn : code.length < nc) (hn1 : nc < 2 ^ 31) (hN : Np 0x408676#64) :
    ⊢ codeAt 0x408550#64 xbfCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xpPost Gr s Np f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (code ++ [0xe9#8]) -∗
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4086b1#64 := ⟨_, rfl⟩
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
  iapply xbf_t3 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := G2[0]!) (cap := nc) (code := code) hcfg hrip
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
theorem xbf_s3 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte} {b : Addr} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408668#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 cap) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hr : xpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x408550#64 xbfCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x408676#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [0xe9#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  generalize hNp : (fun r => r = 0x408676#64) = Np at *
  unfold xpK at hr
  iintro #Hc #HR #HΦ Hs HW Hpb Hlen Hcap Bc K
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, h2]; apply BitVec.eq_of_toNat_eq; simp
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 cap := by
    simp only [gpr32, h0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  generalize hG : f .GPR = G0 at *
  xstep Hc
  rw [hx2, hx0] at hzf
  xstep Hc
  have hk4 : G0[4]! = s := h4
  have hk3 : G0[3]! = j := h3
  have hk2 : G0[2]! = BitVec.ofNat 64 bs.length := h2
  have hk7 : G0[7]! = b := h7
  have hkr : ∀ i ∈ calleeSaved, G0[i]! = Gr[i]! := hr
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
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
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := 0xe9#8) (nc := 4096) (by omega) (by omega)) $$ K
      iapply xbf_g3 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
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
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := 0xe9#8) (nc := (2 * bs.length)) (by omega) (by omega)) $$ K
      iapply xbf_g3 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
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
      (y := 0xe9#8) (by omega) (by omega)) $$ Hs HW Hpb Hcap K
    iapply xbf_t3 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := b) (cap := cap) (code := bs) hcfg hrip
      (by rw [hgpr]; exact hk4) hj (by rw [hgpr]; exact hk7) (by rw [hgpr]; exact hk2) (by unfold xpK; rw [hgpr]; exact hkr)
      (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc Hlen Bc K

end s3
section s4

set_option maxHeartbeats 8000000 in
theorem xbf_t4 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {s j b : Addr}
    {cap : Nat} {code : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4085b2#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h0 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (hr : xpK Gr f) (hlt : code.length < cap) (hN : Np 0x4085bc#64) :
    ⊢ codeAt 0x408550#64 xbfCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xpPost Gr s Np f'⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [0x0#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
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
  xstep Hc with Hb writes (bytesOf 1 (0x0#8 : BitVec 8))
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
theorem xbf_g4 {Np : BitVec 64 → Prop} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {s j b : Addr} {nc : Nat} {code : List Byte} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408639#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h7 : (f .GPR)[7]! = b)
    (hr : xpK Gr f) (hn : code.length < nc) (hn1 : nc < 2 ^ 31) (hN : Np 0x4085bc#64) :
    ⊢ codeAt 0x408550#64 xbfCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xpPost Gr s Np f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (code ++ [0x0#8]) -∗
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408641#64 := ⟨_, rfl⟩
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
  iapply xbf_t4 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := G2[0]!) (cap := nc) (code := code) hcfg hrip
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
theorem xbf_s4 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4085a1#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x408550#64 xbfCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost Gr s (fun r => r = 0x4085bc#64) f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [0x0#8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  generalize hNp : (fun r => r = 0x4085bc#64) = Np at *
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
  xstep Hc with Hpb (v := b)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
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
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := 0x0#8) (nc := 4096) (by omega) (by omega)) $$ K
      iapply xbf_g4 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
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
      ihave K := (xp_close_grow (P := xpPost Gr s Np) (y := 0x0#8) (nc := (2 * bs.length)) (by omega) (by omega)) $$ K
      iapply xbf_g4 (Np := Np) (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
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
      (y := 0x0#8) (by omega) (by omega)) $$ Hs HW Hpb Hcap K
    iapply xbf_t4 (Np := Np) (Gr := Gr) (s := s) (j := j) (b := b) (cap := cap) (code := bs) hcfg hrip
      hk4 hj hk7 hk2 hkr
      (by omega) (by subst hNp; first | rfl | exact Or.inl rfl | exact Or.inr rfl) $$ Hc Hlen Bc K

end s4

end SafeJIT.X86.Sep
