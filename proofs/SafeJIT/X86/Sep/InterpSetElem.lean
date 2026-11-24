/-
The interpreter's `SET_ELEM` instruction (`0x4058a8`): an inline array fast path, else call
`rt_set_elem`.
-/
import SafeJIT.X86.Sep.InterpElem
import SafeJIT.X86.Sep.Intf.SetElem
import SafeJIT.Sep.Model.SetElem

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
/-- `0x4058f9`: store RCX over the array operand, pop index and value, and advance. -/
theorem vb_se_tail {HG0 : HeapGS} {HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr}
    {fi : FnInfo} (hfx : VbFx A p fi) {f : Regs} {pc k : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4058f9#64) (h4 : (f .GPR)[4]! = A.S - 120)
    (h12 : (f .GPR)[12]! = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 3)))
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 Op.SET_ELEM) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 pc)
    (h14 : (f .GPR)[14]! = fi.codeP) (h15 : (f .GPR)[15]! = p)
    (hls : ls.length = fi.fc.nlocals) (hd : fi.fc.depthAt (pc + 1) = st.length + 1)
    (hsm : st.length + 1 ≤ fi.fc.maxStack) (hpc : pc + 1 ≤ 65535)
    (hm : ls.length + st.length + 3 + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (f .GPR)[1]! -∗ vstk A.a (ls ++ st) -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (n + 3) -∗ slots (A.S - 96) 1 -∗
      vbEF HG0 E Φ A p fi k (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗ rtWorld -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HX #IH #Hr Hv Hsl H96 HF HW
  unfold vbEF
  icases HF with ⟨Hf, H104, Hk, H128, HJ, Hfc⟩
  ihave #HC := vbCx_C $$ HX
  ihave #Htx := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Htx
  ihave ⟨⟨%w, Ht⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  rw [ptsN_eq_bytes 8 (A.a + _) w, ptsN_eq_bytes 8 (A.S - 104)]
  generalize hR1 : (f .GPR)[1]! = r1 at *
  generalize hG : f .GPR = Gr at *
  have e1 : Gr[12]! + 18446744073709551592#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Ht writes (bytesOf 8 r1)
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try (rw [hR1]; pside))
  all_goals vc_side (try pside)
  xstep Hc with H104 (v := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
  all_goals vc_side (try rw [h4, show A.S - 120 + 16#64 = A.S - 104 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave Hv := vstk_push (a := A.a) (vs := ls ++ st)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ [Hv Ht]
  · iframe Hv Ht; iexact Hr
  ihave H104 := slots_of_ptsN $$ H104
  ihave Hfr := Hfc $$ Hf H96 Hk H128 HW HJ H104
  have hR : VbRS A p fi f pc (ls.length + (st ++ [r1]).length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · exact h4
    · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc]
    · exact h13
    · exact h14
    · exact h15
  iapply vb_adv (op := Op.SET_ELEM) (n := n + 2) hfx hR
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h3)
    (by decide) hpc hrip $$ HX IH
  unfold vbResE vbRes
  rw [show opSize Op.SET_ELEM = 1 from rfl, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by rw [hd]; omega, by omega, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 8000000 in
/-- `0x4058e1`: the slow path of `SET_ELEM`: record it in the feedback byte, call `rt_set_elem`. -/
theorem vb_se_slow [SafeJIT.Holds rt_set_elem_spec.Stmt] {HG0 : HeapGS} {HG1 : HeapGS} {E : CoPset}
    {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat} {va vb vc : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4058e1#64) (h4 : (f .GPR)[4]! = A.S - 120)
    (h12 : (f .GPR)[12]! = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 3)))
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 Op.SET_ELEM) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 pc)
    (h14 : (f .GPR)[14]! = fi.codeP) (h15 : (f .GPR)[15]! = p)
    (h5 : (f .GPR)[5]! = fi.fbP + BitVec.ofNat 64 pc) (h7 : (f .GPR)[7]! = va) (h6 : (f .GPR)[6]! = vb)
    (h1 : (f .GPR)[1]! = vc) (hpcl : pc < fi.fc.len)
    (hls : ls.length = fi.fc.nlocals) (hd : fi.fc.depthAt (pc + 1) = st.length + 1)
    (hsm : st.length + 1 ≤ fi.fc.maxStack) (hpc : pc + 1 ≤ 65535)
    (hm : ls.length + st.length + 3 + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ objAt p (.fn fi) -∗ □ valOk va -∗ □ valOk vb -∗
      □ valOk vc -∗ vstk A.a (ls ++ st) -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (n + 3) -∗ slots (A.S - 96) 1 -∗
      vbEF HG0 E Φ A p fi (seWx A.nj) (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HX #IH #Ho #Hva #Hvb #Hvc Hv Hsl H96 HF HW
  unfold vbEF
  icases HF with ⟨Hf, H104, Hk, H128, HJ, Hfc⟩
  have hal128 : (A.S - 128).toNat % 16 = 8 := by have := hfx.al; bv_omega
  have hW2 : seWx A.nj + 16 ≤ vcW A.nj A.d := by unfold vcW vcR; omega
  have hS : 8 * (seWx A.nj + 16) ≤ A.S.toNat := by have := hfx.sl; omega
  have hsl128 : 8 * seWx A.nj ≤ (A.S - 128).toNat := by bv_omega
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #Htx := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Htx
  ihave ⟨%b, Hb, Hbc⟩ := vb_rtWorld_fb hpcl $$ Ho HW
  ihave Hb := cell_ptsN1 $$ Hb
  rw [ptsN_eq_bytes 1]
  ihave ⟨⟨%w8, H128⟩, -⟩ := slots_succ.1 $$ H128
  ihave ⟨⟨%w96, H96⟩, -⟩ := slots_succ.1 $$ H96
  rw [ptsN_eq_bytes 8 (A.S - 128) w8, ptsN_eq_bytes 8 (A.S - 96) w96]
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have r0 : (f .GPR)[0]! = BitVec.setWidth 64 (BitVec.setWidth 32 Gr[0]! ||| 16#32) := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self, gpr32, hG]
  have gg0 : ∀ i, i ≠ 0 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF0 : f .GPR = F0 at *
  xstep Hc
  have gg2 : ∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne, gg0 i h0]
  have r2 : (f .GPR)[2]! = vc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gg0, h1]
  have r0' : (f .GPR)[0]! = BitVec.setWidth 64 (BitVec.setWidth 32 Gr[0]! ||| 16#32) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r0]
  clear hgpr
  generalize hF1 : f .GPR = F1 at *
  xstep Hc with H96 writes (bytesOf 8 vc)
  all_goals vc_side (try rw [gg2 4 (by decide) (by decide), h4, show A.S - 120 + 24#64 = A.S - 96 by bv_omega])
  all_goals vc_side (try rw [gg2 1 (by decide) (by decide), h1])
  all_goals vc_side (try pside)
  xstep Hc with Hb writes (bytesOf 1 (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 Gr[0]! ||| 16#32))))
  all_goals vc_side (try rw [BitVec.add_zero, gg2 5 (by decide) (by decide), h5])
  all_goals vc_side (try (simp only [BitVec.add_zero, gpr32, hF1, r0']))
  all_goals vc_side (try pside)
  ihave HW := Hbc $$ %(BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 Gr[0]! ||| 16#32))) [Hb]
  · iapply ptsN1_cell; rw [ptsN_eq_bytes 1]; iexact Hb
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x4058f4#64 := ⟨_, rfl⟩
  have hs8 : F1[4]! - 8 = A.S - 128 := by rw [gg2 4 (by decide) (by decide), h4]; bv_omega
  xstep Hc with H128 writes (bytesOf 8 ra1)
  all_goals vc_side (try rw [hs8])
  all_goals vc_side (try (subst hra1; pside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = A.S - 128 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have gg : ∀ i, i ≠ 4 → i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
    intro i h4 h0 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gg2 i h0 h2
  have h2c : (f .GPR)[2]! = vc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r2]
  have M := rt_set_elem_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := A.pm) (nj := A.nj) hcfg hrip rfl (by rw [h4c]; exact hal128) (by rw [h4c]; exact hsl128)
  rw [h4c, gg 7 (by decide) (by decide) (by decide), gg 6 (by decide) (by decide) (by decide), h7, h6,
    h2c] at M
  iapply M $$ HC HΦ Hva Hvb Hvc Hk HW HJ H128
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%-, Hk, HW, HJ⟩ H128
  subst hra1
  have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' : i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, gg i hi'.1 hi'.2.1 hi'.2.2]
  ihave H128 := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword 4217076#64) ⊢ slots (A.S - 128) 1 by
    rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ H128
  have q4 : (f3 .GPR)[4]! = A.S - 120 := by rw [h43]; bv_omega
  have q12 := (k3 12 (by decide)).trans h12
  have q3 := (k3 3 (by decide)).trans h3
  have q13 := (k3 13 (by decide)).trans h13
  have q14 := (k3 14 (by decide)).trans h14
  have q15 := (k3 15 (by decide)).trans h15
  clear k3 hk3 gg M
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc with H96 (v := vc)
  all_goals vc_side (try rw [q4, show A.S - 120 + 24#64 = A.S - 96 by bv_omega])
  all_goals vc_side (try pside)
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave H96 := slots_of_ptsN $$ H96
  have g1 : ∀ i, i ≠ 1 → (f3 .GPR)[i]! = F3[i]! := by
    intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave #Hr1 : valOk (f3 .GPR)[1]! $$ []
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; iexact Hvc
  iapply vb_se_tail hfx hcfg hrip (by rw [g1 4 (by decide), q4]) (by rw [g1 12 (by decide), q12])
    (by rw [g1 3 (by decide), q3]) (by rw [g1 13 (by decide), q13]) (by rw [g1 14 (by decide), q14])
    (by rw [g1 15 (by decide), q15]) hls hd hsm hpc hm $$ HX IH Hr1 Hv Hsl H96 [Hf H104 Hk H128 HJ Hfc] HW
  unfold vbEF; iframe

set_option hygiene false in
/-- Close a register goal of a branch to the slow path. -/
local macro "vb_se_rg" : tactic => `(tactic| (
  simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g2]; assumption))

set_option maxHeartbeats 16000000 in
/-- `0x405b40`: the array fast path of `SET_ELEM`, for an object `va`. -/
theorem vb_se_fast [SafeJIT.Holds rt_set_elem_spec.Stmt] {HG0 : HeapGS} {HG1 : HeapGS} {E : CoPset}
    {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat} {va vb vc : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x405b40#64) (h4 : (f .GPR)[4]! = A.S - 120)
    (h12 : (f .GPR)[12]! = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 3)))
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 Op.SET_ELEM) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 pc)
    (h14 : (f .GPR)[14]! = fi.codeP) (h15 : (f .GPR)[15]! = p)
    (h5 : (f .GPR)[5]! = fi.fbP + BitVec.ofNat 64 pc) (h7 : (f .GPR)[7]! = va) (h6 : (f .GPR)[6]! = vb)
    (h1 : (f .GPR)[1]! = vc) (hva : va >>> 48 = 0xFFFC#64) (hpcl : pc < fi.fc.len)
    (hls : ls.length = fi.fc.nlocals) (hd : fi.fc.depthAt (pc + 1) = st.length + 1)
    (hsm : st.length + 1 ≤ fi.fc.maxStack) (hpc : pc + 1 ≤ 65535)
    (hm : ls.length + st.length + 3 + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ objAt p (.fn fi) -∗ □ valOk va -∗ □ valOk vb -∗
      □ valOk vc -∗ vstk A.a (ls ++ st) -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (n + 3) -∗ slots (A.S - 96) 1 -∗
      vbEF HG0 E Φ A p fi (seWx A.nj) (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) -∗
      rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HX #IH #Ho #Hva #Hvb #Hvc Hv Hsl H96 HF HW
  ihave #HC := vbCx_C $$ HX
  ihave #Htx := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Htx
  ihave Hv' := valOk_open va $$ Hva
  icases Hv' with (%hn | %hs' | ⟨%k, %ht, #Hob⟩)
  · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
  · exfalso; obtain ⟨h1, -⟩ := hs'; bv_decide
  ihave ⟨%dqT, Hty, HretT⟩ := rtWorld_ty $$ HW Hob
  rw [ptsN_eq_bytes 4 (va &&& ptrMask)]
  generalize hG : f .GPR = Gr at *
  have eq : 281474976710655#64 &&& Gr[7]! = va &&& ptrMask := by
    rw [h7]; unfold ptrMask; bv_decide
  xstep Hc
  xstep Hc
  xstep Hc with Hty (v := k.code)
  all_goals vc_side (try rw [eq])
  all_goals vc_side (try pside)
  rw [← ptsN_eq_bytes 4 (va &&& ptrMask)]
  ihave HW := HretT $$ Hty
  xstep Hc
  split at hrip
  · iapply vb_se_slow hfx hcfg hrip ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hpcl hls hd hsm hpc hm
      $$ HX IH Ho Hva Hvb Hvc Hv Hsl H96 HF HW
    all_goals (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; assumption)
  rename_i hk1
  have hk : k = .arr := by cases k <;> simp [Kind.code] at hk1 ⊢
  subst hk
  have g2 : ∀ i, i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
    intro i h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have e2 : (f .GPR)[2]! = va &&& ptrMask := by
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_self]; exact eq
  clear hgpr
  generalize hF : f .GPR = F at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply vb_se_slow hfx hcfg hrip ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hpcl hls hd hsm hpc hm
      $$ HX IH Ho Hva Hvb Hvc Hv Hsl H96 HF HW
    all_goals vb_se_rg
  rename_i hv6
  ihave ⟨%b, %vs, Hfb, Hraw, #Hvs, Hcl⟩ := vb_rtWorld_fbArr hpcl $$ Ho Hob HW
  unfold arrRaw
  icases Hraw with ⟨%acap, %dd, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
  rw [ptsN_eq_bytes 4 ((va &&& ptrMask) + 4#64)]
  have e6 : gpr32 f 6 = BitVec.setWidth 32 vb := by
    unfold gpr32; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g2, h6]
  xstep Hc with Hal (v := BitVec.ofNat 32 vs.length)
  all_goals vc_side (try rw [e2])
  all_goals vc_side (try pside)
  rw [e6] at hzf hcf
  rw [← ptsN_eq_bytes 4 ((va &&& ptrMask) + 4#64)]
  xstep Hc
  split at hrip
  · ihave HW := Hcl $$ %b Hfb [Hal Hacap Hpad Hd Hdm]
    · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, dd, rest
      isplitr; · ipureintro; exact hac
      iframe
    iapply vb_se_slow hfx hcfg hrip ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hpcl hls hd hsm hpc hm
      $$ HX IH Ho Hva Hvb Hvc Hv Hsl H96 HF HW
    all_goals vb_se_rg
  rename_i hb
  have hlen : vs.length < 2 ^ 28 := by omega
  have hi : (BitVec.setWidth 32 vb).toNat < vs.length := by
    have h1 : BitVec.setWidth 32 vb < BitVec.ofNat 32 vs.length := by
      revert hb; generalize BitVec.setWidth 32 vb = a; generalize BitVec.ofNat 32 vs.length = c
      intro hb; bv_decide
    have := BitVec.lt_def.1 h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
  ihave Hfb := cell_ptsN1 $$ Hfb
  rw [ptsN_eq_bytes 1]
  have e5 : (f .GPR)[5]! = fi.fbP + BitVec.ofNat 64 pc := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g2, h5]
  have e0 : (f .GPR)[0]! = F[0]! := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  have e2f : (f .GPR)[2]! = va &&& ptrMask := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, e2]
  have e6f : (f .GPR)[6]! = vb := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g2, h6]
  have g1 : ∀ i, i ≠ 11 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
    intro i h1 h2; simp (disch := omega) only [hgpr, vector_set!_getElem!_ne, g2]
  clear hgpr
  generalize hF2 : f .GPR = F2 at *
  have e1F : F2[1]! = vc := (g1 1 (by decide) (by decide)).trans h1
  xstep Hc
  have e6o : gpr32 f 6 = BitVec.setWidth 32 vb := by
    unfold gpr32; simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, e6f]
  xstep Hc
  xstep Hc with Hfb writes (bytesOf 1 (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 F[0]! ||| 8#32))))
  all_goals vc_side (try (simp only [BitVec.add_zero, gpr32, hF2, e0, e5]))
  all_goals vc_side (try pside)
  ihave HW := Hcl $$ %(BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 F[0]! ||| 8#32))) [Hfb]
  · iapply ptsN1_cell; rw [ptsN_eq_bytes 1]; iexact Hfb
  have hse : BitVec.signExtend 64 (BitVec.setWidth 32 vb) = BitVec.ofNat 64 (BitVec.setWidth 32 vb).toNat := by
    rw [BitVec.ofNat_toNat]
    have hx : BitVec.setWidth 32 vb < 0x10000000#32 := by
      rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega
    revert hx; generalize BitVec.setWidth 32 vb = x; intro hx; bv_decide
  unfold mblock
  icases Hdm with ⟨%hdm, Hdh, Hdp, Hdb⟩
  ihave ⟨He, Hset⟩ := arr_set vs rest (BitVec.setWidth 32 vb).toNat dd hi $$ Hdb
  rw [ptsN_eq_bytes 8 ((va &&& ptrMask) + 16#64) dd]
  xstep Hc with Hd (v := dd)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
      vector_set!_getElem!_self, e2f]))
  all_goals vc_side (try pside)
  have hsh : BitVec.signExtend 64 (BitVec.setWidth 32 vb) <<< 3#2 =
      BitVec.ofNat 64 (8 * (BitVec.setWidth 32 vb).toNat) := by
    have key : ∀ x : BitVec 64, x <<< 3#2 = x * 8#64 := by intro x; bv_decide
    rw [key, hse]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
  have e1x : (f .GPR)[1]! = vc := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g1, h1]
  rw [ptsN_eq_bytes 8 (dd + _)]
  xstep Hc with He writes (bytesOf 8 vc)
  all_goals vc_side (try (rw [e6o, hsh]))
  all_goals vc_side (try (rw [e1F]))
  all_goals vc_side (try pside)
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave Hdb := Hset $$ %vc He
  have hl' : (wordsBytes (vs.set (BitVec.setWidth 32 vb).toNat vc) ++ rest).length = 8 * acap := by
    have := hdm.2.2.2
    simp only [List.length_append, wordsBytes_length, List.length_set] at this ⊢; exact this
  ihave HW := HW $$ [Hal Hacap Hpad Hd Hdh Hdp Hdb]
  · unfold arrBody arrRaw; iexists vs.set (BitVec.setWidth 32 vb).toNat vc
    isplitl [Hal Hacap Hpad Hd Hdh Hdp Hdb]
    · iexists acap, dd, rest
      rw [List.length_set]
      isplitr; · ipureintro; exact hac
      iframe; unfold mblock; iframe; ipureintro; exact ⟨hdm.1, hdm.2.1, hdm.2.2.1, hl'⟩
    iapply valOks_set vs (BitVec.setWidth 32 vb).toNat vc hi
    isplitl [Hvs]; · iexact Hvs
    iexact Hvc
  have gf : ∀ i, i ≠ 0 → i ≠ 6 → (f .GPR)[i]! = F2[i]! := by
    intro i h0 h6; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF3 : f .GPR = F3 at *
  xstep Hc
  ihave #Hr1 : valOk (f .GPR)[1]! $$ []
  · rw [hgpr, gf 1 (by decide) (by decide), e1F]; iexact Hvc
  iapply vb_se_tail hfx hcfg hrip ?_ ?_ ?_ ?_ ?_ ?_ hls hd hsm hpc hm $$ HX IH Hr1 Hv Hsl H96 HF HW
  all_goals (rw [hgpr, gf _ (by decide) (by decide), g1 _ (by decide) (by decide)]; assumption)

set_option hygiene false in
/-- Close a side goal of `vb_set_elem`. -/
local macro "vb_se_eg" : tactic => `(tactic| first
  | (unfold vbEF; iframe)
  | (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, gF, g017, e5, q1, q6, q7, h4, h3, h13,
      h14, h15]; done)
  | (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, gF, g017, h12]; bv_omega)
  | (rename_i hc; rw [e2] at hc; revert hc; generalize x = z; intro hc; bv_decide))

set_option maxHeartbeats 16000000 in
/-- The interpreter's `SET_ELEM` instruction (`0x4058a8`). -/
theorem vb_set_elem [SafeJIT.Holds rt_set_elem_spec.Stmt] {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP}
    {A : VbAct} {p : Addr} {fi : FnInfo} (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.SET_ELEM := by
  iintro #HX #IH
  unfold vbH
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, h0, hrip⟩ Hs
  rw [show vbEntry Op.SET_ELEM = 0x4058a8#64 from rfl] at hrip
  have he : fi.fc.effect pc = (3, 1) := by
    unfold FnCode.effect
    simp [hop, Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL,
      Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE, Op.JMP, Op.CALL,
      Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH]
  unfold vbResE vbRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hfb : pc < fi.fc.len := hpc
  have hw := wf_at hfx.fx.wf hd
  have hpop := hw.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1 (by rw [hop]; simp [Op.JMP, Op.RETURN, Op.SET_ELEM])
  simp only [he, hop, show opSize Op.SET_ELEM = 1 from rfl] at hpop hnext
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  ihave #HC := vbCx_C $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  obtain ⟨st, z, rfl⟩ := pop1 (show 1 ≤ st.length by omega)
  obtain ⟨st, y, rfl⟩ := pop1 (show 1 ≤ st.length by simp at hpop; omega)
  obtain ⟨st, x, rfl⟩ := pop1 (show 1 ≤ st.length by simp at hpop; omega)
  simp only [List.length_append, List.length_cons, List.length_nil] at h12 hm hsm hpop hnext hd
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
  ihave ⟨Hv, Hz, #Hzv⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 2)))
    (by simp; bv_omega) $$ Hv
  ihave ⟨Hv, Hy, #Hyv⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
    (by simp; bv_omega) $$ Hv
  ihave ⟨Hv, Hx, #Hxv⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  have hW2 : seWx A.nj + 16 ≤ vcW A.nj A.d := by unfold vcW vcR seWx; omega
  ihave ⟨#Ho, Hf, H104, H96, Hk, Hr, HW, HJ, Hfc⟩ :=
    vbFr_call (HG := HG1) (HG0 := HG0) (E := E) (Φ := Φ) hfx hW2 $$ Hfr
  ihave ⟨⟨%w104, H104⟩, -⟩ := slots_succ.1 $$ H104
  rw [ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) x,
    ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) y,
    ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 2))) z,
    ptsN_eq_bytes 8 (A.S - 112) fi.fbP, ptsN_eq_bytes 8 (A.S - 104) w104]
  generalize hG : f .GPR = Gr at *
  have e24 : Gr[12]! + 18446744073709551592#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  have e16 : Gr[12]! + 18446744073709551600#64 =
      A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) := by
    rw [h12]; bv_omega
  have e8 : Gr[12]! + 18446744073709551608#64 =
      A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 2)) := by
    rw [h12]; bv_omega
  xstep Hc
  xstep Hc with Hx (v := x)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, e24]))
  all_goals vc_side (try pside)
  xstep Hc with Hz (v := z)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, e8]))
  all_goals vc_side (try pside)
  have q4 : (f .GPR)[4]! + 16#64 = A.S - 104 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]; bv_omega
  have q4' : (f .GPR)[4]! + 8#64 = A.S - 112 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]; bv_omega
  have q12 : (f .GPR)[12]! + 18446744073709551600#64 =
      A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, e16]
  have q0 : (f .GPR)[0]! = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, e16]
  have g017 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h1 h7; simp (disch := omega) only [hgpr, vector_set!_getElem!_ne]
  have q7 : (f .GPR)[7]! = x := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q1 : (f .GPR)[1]! = z := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
  clear hgpr
  generalize hF : f .GPR = F at *
  xstep Hc with H104 writes (bytesOf 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))))
  all_goals vc_side (try rw [q4])
  all_goals vc_side (try rw [q0])
  all_goals vc_side (try pside)
  xstep Hc with Hf (v := fi.fbP)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, q4']))
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc with Hy (v := y)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, q12]))
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  have e5 : (f .GPR)[5]! = fi.fbP + BitVec.ofNat 64 pc := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self,
      g017, h5]; exact BitVec.add_comm _ _
  have e2 : (f .GPR)[2]! = x >>> 48 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self,
      q7]; bv_decide
  have q6 : (f .GPR)[6]! = y := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have gF : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 5 → i ≠ 6 → (f .GPR)[i]! = F[i]! := by
    intro i h0 h2 h5 h6; simp (disch := omega) only [hgpr, vector_set!_getElem!_ne]
  ihave ⟨%b, Hb, Hbc⟩ := vb_rtWorld_fb (HG := HG1) hfb $$ Ho HW
  ihave Hb := cell_ptsN1 $$ Hb
  rw [ptsN_eq_bytes 1]
  clear hgpr
  generalize hF2 : f .GPR = F2 at *
  xstep Hc with Hb (v := b)
  all_goals vc_side (try rw [BitVec.add_zero, e5])
  all_goals vc_side (try pside)
  ihave HW := Hbc $$ %b [Hb]
  · iapply ptsN1_cell; rw [ptsN_eq_bytes 1]; iexact Hb
  rw [← ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) x,
    ← ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) y,
    ← ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 2))) z,
    ← ptsN_eq_bytes 8 (A.S - 112) fi.fbP]
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave Hsl := slots_mv (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 2)) + 8)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega) $$ Hsl
  ihave Hsl := slots_succ.2 $$ [Hz Hsl]
  · iframe Hsl; iexists z; iexact Hz
  ihave Hsl := slots_mv (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) + 8)
    (by bv_omega) $$ Hsl
  ihave Hsl := slots_succ.2 $$ [Hy Hsl]
  · iframe Hsl; iexists y; iexact Hy
  ihave Hsl := slots_mv (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8)
    (by bv_omega) $$ Hsl
  ihave Hsl := slots_succ.2 $$ [Hx Hsl]
  · iframe Hsl; iexists x; iexact Hx
  have hd' : fi.fc.depthAt (pc + 1) = st.length + 1 := by
    rw [hnext]; congr 1
  have hpc1 : pc + 1 ≤ 65535 := by
    have := hfx.fx.wf.2.1; have := hw.2.1; simp only [hop] at this; omega
  xstep Hc
  xstep Hc
  split at hrip
  · iapply vb_se_fast (HG1 := HG1) (va := x) (vb := y) (vc := z) (n := n) hfx hcfg hrip ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfb hls hd' (by omega) hpc1 (by omega)
      $$ HX IH Ho Hxv Hyv Hzv Hv Hsl H96 [Hf H104 Hk Hr HJ Hfc] HW
    all_goals vb_se_eg
  · iapply vb_se_slow (HG1 := HG1) (va := x) (vb := y) (vc := z) (n := n) hfx hcfg hrip ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfb hls hd' (by omega) hpc1 (by omega)
      $$ HX IH Ho Hxv Hyv Hzv Hv Hsl H96 [Hf H104 Hk Hr HJ Hfc] HW
    all_goals vb_se_eg

end SafeJIT.X86.Sep
