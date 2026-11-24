/-
`rt_binop`'s string concatenation (`+` with a string operand): both operands through
`to_string`, then a fresh string object of the joined bytes.
-/
import SafeJIT.X86.Sep.BinopNum
import SafeJIT.X86.Sep.Intf.ToStr
import SafeJIT.X86.Sep.Intf.Malloc
import SafeJIT.X86.Sep.Intf.Memcpy
import SafeJIT.X86.Sep.Intf.Stdio
import SafeJIT.X86.Sep.LooseEq

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_number_spec.Stmt] [SafeJIT.Holds to_int32_spec.Stmt]
variable [SafeJIT.Holds mk_number_spec.Stmt] [SafeJIT.Holds to_string_spec.Stmt]
variable [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds memcpy_spec.Stmt]
variable [SafeJIT.Holds gc_add_spec.Stmt] [SafeJIT.Holds js_error_lit.Stmt]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]

set_option hygiene false in
/-- A register fact carried over the last steps (`hgpr`). -/
macro "bs_reg " h:term : tactic => `(tactic| first
  | exact $h
  | (rw [hgpr]; exact $h)
  | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact $h))

theorem bo_split_ts {sp : Addr} {nj : Nat} :
    slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) ⊣⊢
      slots (sp - BitVec.ofNat 64 (8 * boWx nj)) 10 ∗ slots (sp - 96 - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj) := by
  rw [show t32Wx nj = 10 + tsWx nj by unfold t32Wx tnWx; omega]
  exact slots_split 10 (tsWx nj) (by unfold boWx t32Wx tnWx; bv_omega)

theorem bo_split_err {sp : Addr} {nj : Nat} :
    slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) ⊣⊢
      slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj - 196) ∗ slots (sp - 96 - 1568) 196 := by
  have e : t32Wx nj = t32Wx nj - 196 + 196 := by unfold t32Wx tnWx tsWx; omega
  conv => lhs; rw [e]
  exact slots_split _ 196 (by unfold boWx t32Wx tnWx tsWx; bv_omega)

theorem bs_b1 : bytesOf 1 (0 : BitVec (8 * 1)) = [0] := by decide

section heap
set_option maxRecDepth 100000

set_option maxHeartbeats 16000000 in
/-- `call to_string` (at `pc`) with the operand in RDI. -/
theorem bo_ts {E : CoPset} {Φ : Byte → IP} {sp : Addr} {nj : Nat}
    {pm : Perm} {f : Regs} {x : BitVec 64} {pc : Addr}
    (hpc : pc = 0x4077d3#64 ∨ pc = 0x4077de#64)
    (hsl : 8 * boWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 88) (h7 : (f .GPR)[7]! = x) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk x -∗
      slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) -∗ slots (sp - 96) 1 -∗ rtWorld -∗
      joinSt nj -∗
      (∀ f' cs, ⌜Cfg f' ∧ f' .RIP = pc + 5 ∧ (f' .GPR)[4]! = sp - 88 ∧
          ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗ objAt (f' .GPR)[0]! (.str cs) -∗
        slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) -∗ slots (sp - 96) 1 -∗ rtWorld -∗
        joinSt nj -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx A B HW HJ K
  ihave ⟨L, A⟩ := bo_split_ts.1 $$ A
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 96) w0]
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 96 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = pc + 5 := ⟨_, rfl⟩
  rcases hpc with rfl | rfl
  all_goals
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals bo_noniris (try (rw [hs8]))
    all_goals bo_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 96 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h7c := (g 7 (by decide)).trans h7
    have M := to_string_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (nj := nj) hcfg hrip rfl (by rw [h4c]; bv_omega)
      (by rw [h4c]; unfold boWx t32Wx tnWx at hsl; bv_omega)
    rw [h4c, h7c] at M
    iapply M $$ HC HΦ Hx A HW HJ B
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%cs, #Ho, A, HW, HJ⟩ B
    ihave B := bo_slot $$ B
    ihave A : slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) $$ [L A]
    · iapply bo_split_ts.2; iframe L A
    iapply K $$ %f3 %cs [] Ho A B HW HJ
    ipureintro
    refine ⟨hcfg3, by rw [hrip3, hra1], by rw [h43]; bv_omega,
      fun i hi => (hk3 i hi).trans (g i (by simp [calleeSaved] at hi; omega))⟩

theorem bo_lenMsg {pm : Perm} : rtCtx pm ⊢ bytesQ 0x418a38#64 .discard pm (strLenMsg ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

set_option maxHeartbeats 16000000 in
/-- `0x4079ad`: the joined string is too long, `js_error("RangeError: …")`. -/
theorem bo_catlen {E : CoPset} {Φ : Byte → IP} {sp : Addr} {nj : Nat} {os : OS}
    {pm : Perm} {f : Regs} (hsl : 8 * boWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hcfg : Cfg f) (hrip : f .RIP = 0x4079ad#64) (h4 : (f .GPR)[4]! = sp - 88) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗
      slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) -∗ slots (sp - 96) 1 -∗ osIs os -∗
      stdStreams os -∗ bnAt &x#64 -∗ anyBytes &edig#64 780 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc A B Hos HS Hb Hd
  ihave ⟨-, A⟩ := bo_split_err.1 $$ A
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 96) w0]
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc
  have hs8 : (f .GPR)[4]! - 8 = sp - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]; bv_omega
  have e1 := hgpr
  generalize hF1 : f .GPR = F1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4079b9#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals bo_noniris (try (rw [hs8]))
  all_goals bo_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = 0x418a38#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  ihave #Hm := bo_lenMsg $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  have M := js_error_lit' (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (os := os) (pf := pm) (dqf := .discard) (fs := strLenMsg) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; unfold boWx t32Wx tnWx tsWx at hsl; bv_omega) hpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [h4c, h7c] at M
  iapply M $$ HC A Hos HS Hm Hb Hd HΦ B

set_option maxHeartbeats 4000000 in
/-- The out-of-memory exit from its `stderr` load (`0x407997`), with RSP 8 below `sp`. -/
theorem bo_oomtail {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x407997#64)
    (h7 : (f .GPR)[7]! = 0x4183ec#64) (h2 : (f .GPR)[2]! = 14#64) (h6 : (f .GPR)[6]! = 1#64)
    (h4 : (f .GPR)[4]! = sp - 8) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (sp - 128) 16 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Ht #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  icases HR with ⟨#Hm, -⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 128) (b := sp - 16) 14 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 &stderr#64, ptsN_eq_bytes 8 (sp - 16) w0]
  ihave #Hc := rt_binop_code $$ Ht
  oomtail 0x4079a3#64 0x4079ad#64

theorem bo_split_oom {sp : Addr} {nj : Nat} :
    slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) ⊣⊢
      slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj - 14) ∗ slots (sp - 208) 14 := by
  have e : t32Wx nj = t32Wx nj - 14 + 14 := by unfold t32Wx tnWx tsWx; omega
  conv => lhs; rw [e]
  exact slots_split _ 14 (by unfold boWx t32Wx tnWx tsWx; bv_omega)

set_option maxHeartbeats 32000000 in
/-- After `malloc` (`0x40780d`): fill the fresh block with both strings, register it, return it. -/
theorem bo_catfill {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {op : BitVec 64} {os : OS}
    {p1 p2 v : Addr} {c1 c2 : List Byte} {d1 d2 : DFrac}
    (hpr' : pm'.r = true) (hop : ¬(19 ≤ op.toNat ∧ op.toNat ≤ 26))
    (hcfg : Cfg f) (hrip : f .RIP = 0x40780d#64) (h4 : (f .GPR)[4]! = sp - 88)
    (h0 : (f .GPR)[0]! = v) (h12 : (f .GPR)[12]! = p1) (h5 : (f .GPR)[5]! = p2)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 (c1.length + c2.length))
    (h14 : (f .GPR)[14]! = BitVec.ofNat 64 c1.length) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 c2.length)
    (hL : c1.length + c2.length ≤ maxStrLen) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗
      (⌜v = 0⌝ ∨ mblock v (c1.length + c2.length + 9) (List.replicate (c1.length + c2.length + 9) 0)) -∗
      ptsN (p1 + 4#64) d1 rwPerm 4 (BitVec.ofNat 32 c1.length) -∗ bytesQ (p1 + 8#64) d1 rwPerm (c1 ++ [0]) -∗
      ptsN (p2 + 4#64) d2 rwPerm 4 (BitVec.ofNat 32 c2.length) -∗ bytesQ (p2 + 8#64) d2 rwPerm (c2 ++ [0]) -∗
      (ptsN (p1 + 4#64) d1 rwPerm 4 (BitVec.ofNat 32 c1.length) -∗ bytesQ (p1 + 8#64) d1 rwPerm (c1 ++ [0]) -∗
        ptsN (p2 + 4#64) d2 rwPerm 4 (BitVec.ofNat 32 c2.length) -∗
        bytesQ (p2 + 8#64) d2 rwPerm (c2 ++ [0]) -∗ heapInv) -∗
      osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ bnAt &x#64 -∗ anyBytes &edig#64 780 -∗ sdWorld -∗
      boFr sp nj Gr -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc Hv L1 B1 L2 B2 Rt Hos HS He HA Hb Hd Hsd Fr HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  unfold boFr
  ihave ⟨A, B, L, Sv⟩ := Fr
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc; xstep Hc
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by rw [h0]; decide)] at hrip
    xstep Hc; xstep Hc; xstep Hc
    ihave ⟨-, A⟩ := bo_split_oom.1 $$ A
    ihave ⟨L, -⟩ := (slots_split (a := sp - 88) (b := sp - 80) 1 4 (by bv_omega)).1 $$ L
    ihave A := slots_cat 14 1 (by bv_omega) $$ A B
    ihave A := slots_cat 15 1 (by bv_omega) $$ A L
    ihave #HR := rtCtx_rt $$ HC
    iapply (bo_oomtail (sp := sp - 80) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]; bv_omega) hpm) $$
      Ht HR [A] Hos HS HΦ
    rw [show sp - 80 - 128 = sp - 208 by bv_omega]; iexact A
  rw [if_neg (by rw [h0, show (v == 0) = false by simpa using hv]; decide)] at hrip
  icases Hv with (%h0' | Hn)
  · exact absurd h0' hv
  ihave Hn := mblock_eq.1 $$ Hn
  icases Hn with ⟨%hmb, HbS, HbP, Hm⟩
  ihave ⟨Hty, Hl, Hm, Hn⟩ := str_blk $$ Hm
  ihave ⟨Hm1, Hm2⟩ := bytesAt_zeros_split (v + 8#64) (m := c1.length) (by omega) $$ Hm
  rw [Nat.add_sub_cancel_left]
  have b0 : (f .GPR)[0]! = v := by bs_reg h0
  have b3 : (f .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
  have b4 : (f .GPR)[4]! = sp - 88 := by bs_reg h4
  have b5 : (f .GPR)[5]! = p2 := by bs_reg h5
  have b12 : (f .GPR)[12]! = p1 := by bs_reg h12
  have b13 : (f .GPR)[13]! = BitVec.ofNat 64 (c1.length + c2.length) := by bs_reg h13
  have b14 : (f .GPR)[14]! = BitVec.ofNat 64 c1.length := by bs_reg h14
  have b15 : (f .GPR)[15]! = BitVec.ofNat 64 c2.length := by bs_reg h15
  have hl1 : c1.length < 2 ^ 30 := by unfold maxStrLen at hL; omega
  have hl2 : c2.length < 2 ^ 30 := by unfold maxStrLen at hL; omega
  clear hgpr h0 h4 h5 h12 h13 h14 h15
  generalize hF1 : f .GPR = F1 at *
  xstep Hc
  have e14 : gpr32 f 14 = BitVec.ofNat 32 (c1.length + c2.length) := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp only [gpr32, hF1, b14, b15]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have c0 : (f .GPR)[0]! = v := by bs_reg b0
  have c3 : (f .GPR)[3]! = v := by bs_reg b3
  have c4 : (f .GPR)[4]! = sp - 88 := by bs_reg b4
  have c5 : (f .GPR)[5]! = p2 := by bs_reg b5
  have c12 : (f .GPR)[12]! = p1 := by bs_reg b12
  have c13 : (f .GPR)[13]! = BitVec.ofNat 64 (c1.length + c2.length) := by bs_reg b13
  clear hgpr b0 b3 b4 b5 b12 b13 b14 b15
  generalize hF2 : f .GPR = F2 at *
  rw [ptsN_eq_bytes 4 v]
  xstep Hc with Hty writes (bytesOf 4 0)
  all_goals try (rw [c0])
  all_goals try pside
  xstep Hc; xstep Hc
  have d0 : (f .GPR)[0]! = v := by bs_reg c0
  have d3 : (f .GPR)[3]! = v := by bs_reg c3
  have d4 : (f .GPR)[4]! = sp - 88 := by bs_reg c4
  have d5 : (f .GPR)[5]! = p2 := by bs_reg c5
  have d12 : (f .GPR)[12]! = p1 := by bs_reg c12
  have d13 : (f .GPR)[13]! = BitVec.ofNat 64 (c1.length + c2.length) := by bs_reg c13
  have d7 : (f .GPR)[7]! = v + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c0]
  have d6 : (f .GPR)[6]! = p1 + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c12]
  have d14 : gpr32 f 14 = BitVec.ofNat 32 (c1.length + c2.length) := by
    unfold gpr32 at e14 ⊢; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hF2]; exact e14
  clear hgpr c0 c3 c4 c5 c12 c13 e14
  generalize hF3 : f .GPR = F3 at *
  rw [ptsN_eq_bytes 4 (v + 4#64)]
  xstep Hc with Hl writes (bytesOf 4 (BitVec.ofNat 32 (c1.length + c2.length)))
  all_goals try (rw [d0])
  all_goals try (rw [d14])
  all_goals try pside
  have ea : v + 8#64 + BitVec.ofNat 64 (c1.length + c2.length) = v + BitVec.ofNat 64 (c1.length + c2.length) + 8#64 := by
    ac_rfl
  rw [ptsN_eq_bytes 1 (v + 8#64 + BitVec.ofNat 64 (c1.length + c2.length)), ea]
  xstep Hc with Hn writes (bytesOf 1 0)
  all_goals try (rw [d0, d13])
  all_goals try pside
  rw [ptsN_eq_bytes 4 (p1 + 4#64)]
  xstep Hc with L1 (v := BitVec.ofNat 32 c1.length)
  all_goals try (rw [d12])
  all_goals try pside
  have e3 : (f .GPR)[3]! = v := by bs_reg d3
  have e4 : (f .GPR)[4]! = sp - 88 := by bs_reg d4
  have e5 : (f .GPR)[5]! = p2 := by bs_reg d5
  have e12 : (f .GPR)[12]! = p1 := by bs_reg d12
  have e7 : (f .GPR)[7]! = v + 8#64 := by bs_reg d7
  have e6 : (f .GPR)[6]! = p1 + 8#64 := by bs_reg d6
  have e2 : (f .GPR)[2]!.toNat = c1.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp; omega
  clear hgpr d0 d3 d4 d5 d6 d7 d12 d13 d14
  generalize hF4 : f .GPR = F4 at *
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 96) w0]
  have hs8 : F4[4]! - 8 = sp - 96 := by rw [e4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ w : BitVec 64, w = 0x40783f#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals bo_noniris (try (rw [hs8]))
  all_goals bo_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = v + 8#64 := by bs_reg e7
  have h6c : (f .GPR)[6]! = p1 + 8#64 := by bs_reg e6
  have h2c : (f .GPR)[2]!.toNat = c1.length := by bs_reg e2
  have h3c : (f .GPR)[3]! = v := by bs_reg e3
  have h5c : (f .GPR)[5]! = p2 := by bs_reg e5
  have h12c : (f .GPR)[12]! = p1 := by bs_reg e12
  ihave ⟨B1, B1z⟩ := (bytesQ_append c1 [0] (p1 + 8#64)).1 $$ B1
  have M := memcpy_spec (E := E) (Φ := Φ) (bs := c1) (ds := List.replicate c1.length 0) (ra := ra1)
    (dq := d1) (dq' := .own 1) (pm := rwPerm) (pd := rwPerm) (pm' := rwPerm) hcfg hrip h2c (by simp) rfl
    ⟨rfl, rfl⟩ rfl
  rw [h4c, h6c, h7c] at M
  iapply M $$ Ht B1 Hm1 B
  iintro %f %⟨hcfg, hrip, r1, r8, hg5⟩ B1 Hm1 B
  rw [h6c, h7c]
  rw [hra1] at hrip
  have k0 : (f .GPR)[0]! = v + 8#64 := by
    rw [hg5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7c]
  have k4 : (f .GPR)[4]! = sp - 88 := by
    rw [hg5]; simp (disch := decide) only [vector_set!_getElem!_self, h4c]; bv_omega
  have k3 : (f .GPR)[3]! = v := by
    rw [hg5]; simp (disch := decide) only [vector_set!_getElem!_ne, h3c]
  have k5 : (f .GPR)[5]! = p2 := by
    rw [hg5]; simp (disch := decide) only [vector_set!_getElem!_ne, h5c]
  have k12 : (f .GPR)[12]! = p1 := by
    rw [hg5]; simp (disch := decide) only [vector_set!_getElem!_ne, h12c]
  clear hg5 hgpr M h4c h7c h6c h2c h3c h5c h12c e2 e3 e4 e5 e6 e7 e12 hs8
  generalize hF5 : f .GPR = F5 at *
  rw [ptsN_eq_bytes 4 (p2 + 4#64)]
  xstep Hc with L2 (v := BitVec.ofNat 32 c2.length)
  all_goals try (rw [k5])
  all_goals try pside
  xstep Hc; xstep Hc
  have l2 : (f .GPR)[2]!.toNat = c2.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; simp; omega
  have l3 : (f .GPR)[3]! = v := by bs_reg k3
  have l4 : (f .GPR)[4]! = sp - 88 := by bs_reg k4
  have l5 : (f .GPR)[5]! = p2 := by bs_reg k5
  have l12 : (f .GPR)[12]! = p1 := by bs_reg k12
  have l6 : (f .GPR)[6]! = p2 + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k5]
  have l7 : (f .GPR)[7]! = v + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k0]
  clear hgpr k0 k3 k4 k5 k12
  generalize hF6 : f .GPR = F6 at *
  xstep Hc with L1 (v := BitVec.ofNat 32 c1.length)
  all_goals try (rw [l12])
  all_goals try pside
  xstep Hc
  have m7 : (f .GPR)[7]! = v + 8#64 + BitVec.ofNat 64 c1.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, l7]
    congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have m2 : (f .GPR)[2]!.toNat = c2.length := by bs_reg l2
  have m3 : (f .GPR)[3]! = v := by bs_reg l3
  have m4 : (f .GPR)[4]! = sp - 88 := by bs_reg l4
  have m6 : (f .GPR)[6]! = p2 + 8#64 := by bs_reg l6
  clear hgpr l2 l3 l4 l5 l6 l7 l12
  generalize hF7 : f .GPR = F7 at *
  have hs8 : F7[4]! - 8 = sp - 96 := by rw [m4]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ w : BitVec 64, w = 0x407856#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra2)
  all_goals bo_noniris (try (rw [hs8]))
  all_goals bo_noniris (try (subst hra2; mside))
  all_goals bo_noniris (try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _))
  all_goals bo_noniris (try (rw [← bytesOf_qword] at hdat; rw [hra2]; exact hdat.store (n := 8) (by simp) (by decide) _))
  rw [bytesOf_qword ra2]
  have h4c : (f .GPR)[4]! = sp - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = v + 8#64 + BitVec.ofNat 64 c1.length := by bs_reg m7
  have h6c : (f .GPR)[6]! = p2 + 8#64 := by bs_reg m6
  have h2c : (f .GPR)[2]!.toNat = c2.length := by bs_reg m2
  have h3c : (f .GPR)[3]! = v := by bs_reg m3
  ihave ⟨B2, B2z⟩ := (bytesQ_append c2 [0] (p2 + 8#64)).1 $$ B2
  have M := memcpy_spec (E := E) (Φ := Φ) (bs := c2) (ds := List.replicate c2.length 0) (ra := ra2)
    (dq := d2) (dq' := .own 1) (pm := rwPerm) (pd := rwPerm) (pm' := rwPerm) hcfg hrip h2c (by simp) rfl
    ⟨rfl, rfl⟩ rfl
  rw [h4c, h6c, h7c] at M
  iapply M $$ Ht B2 Hm2 B
  iintro %f %⟨hcfg, hrip, r1, r8, hg5⟩ B2 Hm2 B
  rw [h6c, h7c]
  rw [hra2] at hrip
  have k4 : (f .GPR)[4]! = sp - 88 := by
    rw [hg5]; simp (disch := decide) only [vector_set!_getElem!_self, h4c]; bv_omega
  have k3 : (f .GPR)[3]! = v := by
    rw [hg5]; simp (disch := decide) only [vector_set!_getElem!_ne, h3c]
  clear hg5 hgpr M h4c h7c h6c h2c h3c m2 m3 m4 m6 m7 hs8
  generalize hF8 : f .GPR = F8 at *
  ihave B1 := (bytesQ_append c1 [0] (p1 + 8#64)).2 $$ [B1 B1z]
  · isplitl [B1]
    · iexact B1
    · iexact B1z
  ihave B2 := (bytesQ_append c2 [0] (p2 + 8#64)).2 $$ [B2 B2z]
  · isplitl [B2]
    · iexact B2
    · iexact B2z
  rw [← ptsN_eq_bytes 4 (p1 + 4#64), ← ptsN_eq_bytes 4 (p2 + 4#64)]
  ihave HH := Rt $$ L1 B1 L2 B2
  rw [bs_b1, ← ea]
  ihave Hm := (bytesQ_append c1 c2 (v + 8#64)).2 $$ [Hm1 Hm2]
  · isplitl [Hm1]
    · iexact Hm1
    · iexact Hm2
  rw [show v + 8#64 + BitVec.ofNat 64 (c1.length + c2.length) =
    v + 8#64 + BitVec.ofNat 64 (c1 ++ c2).length by rw [List.length_append]]
  ihave Hm := (bytesQ_append (c1 ++ c2) [0] (v + 8#64)).2 $$ [Hm Hn]
  · isplitl [Hm]
    · iexact Hm
    · iexact Hn
  iapply wp_bytes_user (by simp [bytesOf_length]) $$ Hty
  iintro %hu Hty
  have hp : v.toNat % 16 = 0 ∧ 16 ≤ v.toNat ∧ v.toNat < 2 ^ 47 :=
    ⟨hmb.1, hmb.2.1, by
      have h1 := hmb.2.2.1
      have h2 : _ := (by simpa [UserAddr, SafeJIT.Proc.Sys.userTop] using hu)
      first | omega | (rw [Nat.mod_eq_of_lt (by omega)] at h2; omega)⟩
  ihave Hl := ptsN_of_bytes $$ Hl
  ihave Hty := ptsN_of_bytes $$ Hty
  ihave Hty := (show ptsN v (.own 1) rwPerm 4 0#32 ⊢ ptsN v (.own 1) rwPerm 4 (Kind.str (c1 ++ c2)).code
    from .rfl) $$ Hty
  xstep Hc
  have s7 : (f .GPR)[7]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, k3]
  have s3 : (f .GPR)[3]! = v := by bs_reg k3
  have s4 : (f .GPR)[4]! - 8 = sp - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k4]; bv_omega
  clear hgpr k3 k4
  generalize hF9 : f .GPR = F9 at *
  obtain ⟨ra3, hra3⟩ : ∃ w : BitVec 64, w = 0x40785e#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra3)
  all_goals bo_noniris (try (rw [s4]))
  all_goals bo_noniris (try (subst hra3; mside))
  all_goals bo_noniris (try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _))
  all_goals bo_noniris (try (rw [← bytesOf_qword] at hdat; rw [hra3]; exact hdat.store (n := 8) (by simp) (by decide) _))
  rw [bytesOf_qword ra3]
  have t4 : (f .GPR)[4]! = sp - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, s4]
  have t7 : (f .GPR)[7]! = v := by bs_reg s7
  have t3 : (f .GPR)[3]! = v := by bs_reg s3
  have GA := gc_add_spec (LS := []) (k := .str (c1 ++ c2)) (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl trivial (by rw [t7]; exact hp)
  rw [t4, t7] at GA
  iapply GA $$ Ht HH Hty [Hl Hm] [] [HbS HbP] B
  · simp only [objRest, List.length_append]
    isplitr
    · ipureintro; omega
    isplitl [Hl]
    · iexact Hl
    · iexact Hm
  · simp only [objBody]; iempintro
  · simp only [newBlk, Kind.bsz, List.length_append]; iframe
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨HH, #Ho⟩ B
  rw [hra3] at hrip4
  have u4 : (f4 .GPR)[4]! = sp - 88 := by rw [h44]; bv_omega
  have u3 : (f4 .GPR)[3]! = v := by rw [hk4 3 (by decide), t3]
  clear hgpr t3 t4 t7 s3 s4 s7 GA
  generalize hF10 : f4 .GPR = F10 at *
  xstep Hc; xstep Hc; xstep Hc
  have r4 : (f4 .GPR)[4]! = sp - 88 := by bs_reg u4
  have r0 : (f4 .GPR)[0]! = objTag ||| v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, u3]
    rfl
  ihave #Hv := objAt_valOk $$ Ho
  ihave B := bo_slot $$ B
  ihave Fr : boFr sp nj Gr $$ [A B L Sv]
  · unfold boFr; iframe
  ihave HW : rtWorld $$ [Hos HS He HA HH Hb Hd Hsd]
  · unfold rtWorld; iexists os; iframe
  have M := bo_ret (nj := nj) (Gr := Gr) (op := op) (E := E) (Φ := Φ) (ra := ra) (dq' := dq')
    hpr' hcfg hrip r4 (by rw [r0]; intro h; exact absurd h hop)
  rw [r0] at M
  iapply M $$ Hc Hv Fr HW HJ Hra K

end heap
end SafeJIT.X86.Sep
