/-
`__fmt`: the loop head, literal runs and the call to `out`.
-/
import SafeJITX86.Sep.PrintfBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.out_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `0x40eed4`: emit the `n` bytes at `fmt + i` with `out` and go back to the loop head. -/
theorem f_out {P : FP} (hP : FOk P) {i n k' js' : Nat} {out : List Byte} {c' : VaCur} {os' : OS} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40eed4#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 n)
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (i + n))
    (hin : i + n ≤ P.fs.length) (hm : out.length + n ≤ P.m) (hos : SameFds P.os os')
    (hI : FInv P (i + n) k' js' (out ++ (P.fs.drop i).take n) c') (hL : fLoopAt P (i + n)) :
    ⊢ textCode -∗ codeAt 0x40ee80#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      slots (P.sp - 88) 7 -∗ fRes P out c' os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hfr ⟨Hs, Hos, Hk, Hva, HK⟩
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.sp - 96) 148 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := P.sp - 208) 134 14 (by bv_omega)).1 $$ Hs
  ihave ⟨%w, Hra⟩ := slots1_word _ $$ Hs2
  rw [ptsN_eq_bytes 8 (P.sp - 96) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40eedf#64 := ⟨_, rfl⟩
  xstep Hc with Hra writes (bytesOf 8 ra1)
  all_goals try rw [hF.s, show P.sp - 88 - 8 = P.sp - 96 by bv_omega]
  all_goals try (subst hra1; mside)
  have q4 : (f .GPR)[4]! = P.sp - 96 := by xreg; rw [hF.s]; bv_omega
  have q7 : (f .GPR)[7]! = P.o := by xreg; exact hF.o
  have q6 : (f .GPR)[6]! = P.fmt + BitVec.ofNat 64 i := by xreg; exact h7
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 n := by xreg; exact h2
  have qS : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[j]! = G1[j]! := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> xreg
  have hsl := fs_seg_len hin
  have M := out_spec (E := P.E) (Φ := P.Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os')
    (acc := P.acc ++ out) (dq := P.dqf) (p := P.pf) (bs := (P.fs.drop i).take n) (r := P.r - out.length)
    hcfg hrip rfl (by rw [hsl, q2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hP.fsl; omega)]) hP.pf (by have := hP.mr; omega)
  rw [q4, q7, q6, show P.sp - 96 - 112 = P.sp - 208 by bv_omega] at M
  ihave ⟨HB1, HB2⟩ := (bytesQ_split (P.fs ++ [0]) i P.fmt).1 $$ HB
  ihave ⟨HB2, HB3⟩ := (bytesQ_split ((P.fs ++ [0]).drop i) n _).1 $$ HB2
  rw [fs_seg hin]
  simp only [List.length_append, List.length_singleton, Nat.min_eq_left (show i ≤ P.fs.length + 1 by omega)]
  ihave Hra : bytesQ (P.sp - 96) (.own 1) rwPerm (qword ra1) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  iapply M $$ Ht Hs1 Hos Hk HB2 Hra
  iintro %f' %hx ⟨%os2, %hs, Hs1, Hos, Hk, HB2⟩ Hra
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  have hF' : FR P (f' .GPR) := FR.ret hF (by rw [h4']; bv_omega) (fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rw [hcs' j (by simp [calleeSaved]; omega), qS j (by simp; omega)])
  have h13' : (f' .GPR)[13]! = P.fmt + BitVec.ofNat 64 (i + n) := by
    rw [hcs' 13 (by simp [calleeSaved]), qS 13 (by simp), h13]
  ihave HB2 := (bytesQ_split ((P.fs ++ [0]).drop i) n _).2 $$ [HB2 HB3]
  · rw [fs_seg hin]; iframe HB2; iexact HB3
  ihave HB := (bytesQ_split (P.fs ++ [0]) i P.fmt).2 $$ [HB1 HB2]
  · simp only [List.length_append, List.length_singleton, Nat.min_eq_left (show i ≤ P.fs.length + 1 by omega)]
    iframe HB1; iexact HB2
  ihave Hra : slots (P.sp - 96) 1 $$ [Hra]
  · iapply slots_of_ptsN (w := ra1); rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
  ihave Hs := slots_cat 134 14 (by bv_omega) $$ Hs Hs1
  ihave Hs := slots_cat 148 1 (by bv_omega) $$ Hs Hra
  iapply (hL k' js' (out ++ (P.fs.drop i).take n) c' os2 f' hI (hos.trans hs) hcfg' (by rw [hrip', hra1]) hF' h13')
    $$ Ht Hc HR HB Hfr
  simp only [fRes, List.append_assoc, List.length_append, hsl,
    show P.r - out.length - n = P.r - (out.length + n) by omega]
  iframe
