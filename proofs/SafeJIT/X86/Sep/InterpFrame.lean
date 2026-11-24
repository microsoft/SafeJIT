/-
The interpreter's runtime calls: the frame's resources around a call from a handler, and the
common tails storing a call's result on the VM stack (`0x405699`, `0x405632`, `0x40594f`).
-/
import SafeJIT.X86.Sep.InterpOps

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

section
variable [HG : HeapGS]

/-- The mutable part of a live function. -/
theorem vb_rtWorld_fn {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ fnBody p fi ∗ (fnBody p fi -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  iframe Hb
  iintro Hb
  ihave HH := Hcl $$ [Hb Hi]
  · iframe
  iexists os; iframe

/-- Access to the feedback byte at `pc` of a live function. -/
theorem vb_rtWorld_fb {p : Addr} {fi : FnInfo} {pc : Nat} (hpc : pc < fi.fc.len) :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ ∃ b : Byte, (fi.fbP + BitVec.ofNat 64 pc) ↦ₘ{.own 1} ⟨rwPerm, b⟩ ∗
      (∀ b', (fi.fbP + BitVec.ofNat 64 pc) ↦ₘ{.own 1} ⟨rwPerm, b'⟩ -∗ rtWorld) := by
  iintro #Ho HW
  ihave ⟨Hb, Hcl⟩ := vb_rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hc, Hl, Hd, Hj, #Hjo, Hn, #Hcs⟩
  ihave ⟨Hx, Hw⟩ := bytesQ_write fb pc fi.fbP (by omega) $$ Hfb
  iexists fb.getD pc 0
  iframe Hx
  iintro %b' Hx
  ihave Hfb := Hw $$ %b' Hx
  iapply Hcl
  iexists fb.set pc b', calls, loops, deopts, j, nj
  iframe; isplitr; · ipureintro; simp [hfb]
  isplitr; · iexact Hjo
  iexact Hcs

/-- The frame's resources for a call from a handler with `k` words of callee stack: the
feedback pointer, the scratch slots, the callee's stack, the return address's slot, the world
and the joins. -/
theorem vbFr_call {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {k : Nat} (hk : k + 16 ≤ vcW A.nj A.d) :
    vbFr (HG := HG) HG0 E Φ A p fi ⊢ □ objAt (HG := HG) p (.fn fi) ∗ ptsN (A.S - 112) (.own 1) rwPerm 8 fi.fbP ∗
      slots (A.S - 104) 1 ∗ slots (A.S - 96) 1 ∗
      slots (A.S - 128 - BitVec.ofNat 64 (8 * k)) k ∗ slots (A.S - 128) 1 ∗ rtWorld (HG := HG) ∗ joinSt A.nj ∗
      (ptsN (A.S - 112) (.own 1) rwPerm 8 fi.fbP -∗ slots (A.S - 96) 1 -∗
        slots (A.S - 128 - BitVec.ofNat 64 (8 * k)) k -∗ slots (A.S - 128) 1 -∗ rtWorld (HG := HG) -∗
        joinSt A.nj -∗ slots (A.S - 104) 1 -∗ vbFr (HG := HG) HG0 E Φ A p fi) := by
  have hsl := hfx.sl
  iintro Hfr
  unfold vbFr
  icases Hfr with ⟨Ht, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H48, Hsv, Hst, ⟨HW, HGl, HJ, HD⟩, Hra, K⟩
  ihave ⟨H68, H60⟩ := (slots_split (a := A.S - 104) (b := A.S - 96) 1 1 (by bv_omega)).1 $$ H68
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k := vcW A.nj A.d - 15) (k' := (vcW A.nj A.d - 16 - k) + (k + 1)) rfl (by omega) $$ Hst
  ihave ⟨Hlo, Hst⟩ := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 128 - BitVec.ofNat 64 (8 * k)) (vcW A.nj A.d - 16 - k) (k + 1) (by bv_omega)).1 $$ Hst
  ihave ⟨Hk, Hr⟩ := (slots_split (a := A.S - 128 - BitVec.ofNat 64 (8 * k)) (b := A.S - 128) k 1
    (by bv_omega)).1 $$ Hst
  iframe Ho Hf H68 H60 Hk Hr HW HJ
  iintro Hf H60 Hk Hr HW HJ H68
  ihave Hst := slots_cat (a := A.S - 128 - BitVec.ofNat 64 (8 * k)) (b := A.S - 128) k 1
    (by bv_omega) $$ Hk Hr
  ihave Hst := slots_cat (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 128 - BitVec.ofNat 64 (8 * k)) (vcW A.nj A.d - 16 - k) (k + 1) (by bv_omega) $$ Hlo Hst
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k := (vcW A.nj A.d - 16 - k) + (k + 1)) (k' := vcW A.nj A.d - 15) rfl (by omega) $$ Hst
  ihave H68 := slots_cat (a := A.S - 104) (b := A.S - 96) 1 1 (by bv_omega) $$ H68 H60
  ihave H68 := slots_mvk (a := A.S - 104) (k := 1 + 1) (k' := 2) rfl rfl $$ H68
  try unfold vmWorld
  iframe
  iexact Hcs

end

set_option maxHeartbeats 8000000 in
/-- `0x405699`: replace the top of the VM stack with RAX and advance. -/
theorem vb_put {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {HG1 : HeapGS} {f : Regs} {pc op : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hrs : VbRS A p fi f pc (ls.length + st.length + 1)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 op)
    (hop : op < 45) (hpc : pc + opSize op ≤ 65535) (hrip : f .RIP = 0x405699#64)
    (hls : ls.length = fi.fc.nlocals) (hd : fi.fc.depthAt (pc + opSize op) = st.length + 1)
    (hsm : st.length + 1 ≤ fi.fc.maxStack) (hm : ls.length + st.length + 1 + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ □ valOk (HG := HG1) (f .GPR)[0]! -∗
      vstk (HG := HG1) A.a (ls ++ st) -∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) 1 -∗
      slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) n -∗
      vbFr (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HX #IH #Hr Hv Ht Hsl Hfr
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  ihave #HC := vbCx_C $$ HX
  ihave #Htx := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Htx
  ihave ⟨⟨%w, Ht⟩, -⟩ := slots_succ.1 $$ Ht
  rw [ptsN_eq_bytes 8 (A.a + _) w]
  have hal := hfx.fx.al
  generalize hR0 : (f .GPR)[0]! = r0 at *
  generalize hG : f .GPR = Gr at *
  have e1 : Gr[12]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Ht writes (bytesOf 8 r0)
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try (rw [hR0]; pside))
  all_goals vc_side (try pside)
  xstep Hc
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave Hv := vstk_push (HG := HG1) (a := A.a) (vs := ls ++ st)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ [Hv Ht]
  · iframe Hv Ht; iexact Hr
  have hR : VbRS A p fi f pc (ls.length + (st ++ [r0]).length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr]
    · exact h4
    · simp only [h12, List.length_append, List.length_cons, List.length_nil]; rfl
    · exact h13
    · exact h14
    · exact h15
  iapply vb_adv (op := op) (n := n) hfx hR (by rw [hgpr]; exact h3) hop hpc hrip $$ HX IH
  unfold vbResE vbRes
  rw [← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by rw [hd]; simp, by omega, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; rfl

end SafeJIT.X86.Sep
