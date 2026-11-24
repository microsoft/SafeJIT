/-
`__fmt`: the `field` call of `%c`/`%s` (`0x409844`) and the `%c` directive (`0x409810`).
-/
import SafeJIT.X86.Sep.PrintfIntF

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.field_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x409844`: `field(o, spec, "", 0, 0, body, nbody)` with `body` at R9 and `nbody` pushed; RSP is
`sp - 104`.  `Q` is what `body` was taken from. -/
theorem f_fcall {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409844#64)
    (h3 : (f .GPR)[3]! = P.o) (h4 : (f .GPR)[4]! = P.sp - 104) (h5 : (f .GPR)[5]! = 0)
    (h12 : (f .GPR)[12]! = P.ap) (h14 : (f .GPR)[14]! = P.Gr[14]!) (h15 : (f .GPR)[15]! = P.Gr[15]!)
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hne : (parseDir (P.fs.drop (i + 1))).conv ≠ 101)
    {dqb : DFrac} {pb : Perm} {body : List Byte} {Q : IP} (hpb : pb.r = true)
    (hbl : max ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k)).toNat body.length ≤ b) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      (∃ l z : BitVec 32, specAt (P.sp - 72) l z ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))) -∗
      ptsN (P.sp - 72 + 16) (.own 1) rwPerm 4 ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) -∗
      (∃ j : BitVec 32, ptsN (P.sp - 72 + 16 + 4) (.own 1) rwPerm 4 j) -∗
      word8 (P.sp - 88) -∗ word8 (P.sp - 48) -∗ word8 (P.sp - 40) -∗
      slots (P.sp - 1296) 149 -∗ ptsN (P.sp - 104) (.own 1) rwPerm 8 (BitVec.ofNat 64 body.length) -∗
      word8 (P.sp - 96) -∗ osIs os' -∗ sinkAt os' P.o (P.acc ++ out) (P.r - out.length) -∗
      vaAt P.ap P.rsa P.ov c' P.dqr P.pr P.dqa P.pa P.R P.O -∗
      bytesQ (f .GPR)[9]! dqb pb body -∗ Q -∗ (bytesQ (f .GPR)[9]! dqb pb body -∗ Q -∗ word8 (P.sp - 80) ∗ fKeep P) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  have hm := hD.hm
  have hmr := hP.mr
  have hal := hP.al
  have hr64 := hP.r64
  generalize hW : (parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k) = W at *
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨%l, %z, Hsp⟩ Hpv Hj H88 H48 H40 Hs H104 H96 Hos HK Hva Hb HQ Hw
  ihave ⟨-, -, -, -, -, -, -, -, #Hpad⟩ := HR
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.sp - 112) 148 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs0, Hs⟩ := (slots_split (b := P.sp - 368) 116 32 (by bv_omega)).1 $$ Hs
  ihave ⟨%w, Hra⟩ := slots1_word _ $$ Hs2
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  rw [ptsN_eq_bytes 8 (P.sp - 112) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40985b#64 := ⟨_, rfl⟩
  xstep Hc with Hra writes (bytesOf 8 ra1)
  all_goals try rw [h4, show P.sp - 104 - 8 = P.sp - 112 by bv_omega]
  all_goals try (subst hra1; mside)
  have q4 : (f .GPR)[4]! = P.sp - 112 := by pfxreg; rw [h4]; bv_omega
  have q7 : (f .GPR)[7]! = P.o := by pfxreg; exact h3
  have q6 : (f .GPR)[6]! = P.sp - 72 := by pfxreg; rw [h4]; bv_omega
  have q1 : (f .GPR)[1]! = BitVec.ofNat 64 ([] : List Byte).length := by pfxreg; rfl
  have q8 : (f .GPR)[8]! = BitVec.ofNat 64 0 := by pfxreg
  have q9 : (f .GPR)[9]! = G1[9]! := by pfxreg
  have qS : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[j]! = G1[j]! := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> pfxreg
  have M := field_spec (E := P.E) (Φ := P.Φ) (os := os') (acc := P.acc ++ out) (r := P.r - out.length)
    (left := l) (zero := z) (width := W) (dqp := .own 1) (pp := rwPerm) (pre := []) (zeros := 0)
    (dqb := dqb) (pb := pb) (body := body) (dqn := .own 1) (pn := rwPerm) (pm := P.pm) (ra := ra1)
    (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (by rw [q4]; bv_omega) hP.pm rfl hpb rfl q1 q8
    (by simp; omega) (by rw [fieldOut_len']; simp [fieldFill]; omega)
  rw [q4, q7, q6, q9, show P.sp - 112 - 256 = P.sp - 368 by bv_omega,
    show P.sp - 112 + 8 = P.sp - 104 by bv_omega] at M
  ihave Hra : bytesQ (P.sp - 112) (.own 1) rwPerm (qword ra1) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  ihave Hpre : bytesQ (f .GPR)[2]! (.own 1) rwPerm [] $$ []
  · simp only [bytesQ_nil]; iempintro
  iapply M $$ Ht Hpad Hs Hos HK Hsp Hpre Hb H104 Hra
  iintro %f %hx ⟨%os2, %hs, Hs, Hos, HK, Hsp, -, Hb, H104⟩ Hra
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  rw [hra1] at hrip'
  clear M hgpr
  generalize hG2 : f .GPR = G2 at *
  ihave Hra : slots (P.sp - 112) 1 $$ [Hra]
  · iapply slots_of_ptsN (w := ra1); rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
  ihave Hs := slots_cat 116 32 (by bv_omega) $$ Hs0 Hs
  ihave Hs := slots_cat 148 1 (by bv_omega) $$ Hs Hra
  ihave ⟨%w96, H96⟩ := H96
  rw [ptsN_eq_bytes 8 (P.sp - 104), ptsN_eq_bytes 8 (P.sp - 96)]
  xstep Hc with H104 (v := BitVec.ofNat 64 body.length)
  all_goals try rw [h4', show P.sp - 112 + 8 = P.sp - 104 by bv_omega]
  all_goals try mside
  xstep Hc with H96 (v := w96)
  all_goals try rw [h4', show P.sp - 112 + 8 + 8 = P.sp - 96 by bv_omega]
  all_goals try mside
  xstep Hc
  have hF' : FR P (f .GPR) := by
    rw [hgpr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · rw [hcs' 3 (by simp [calleeSaved]), qS 3 (by simp)]; exact h3
    · rw [h4']; bv_omega
    · rw [hcs' 5 (by simp [calleeSaved]), qS 5 (by simp)]; exact h5
    · rw [hcs' 12 (by simp [calleeSaved]), qS 12 (by simp)]; exact h12
    · rw [hcs' 14 (by simp [calleeSaved]), qS 14 (by simp)]; exact h14
    · rw [hcs' 15 (by simp [calleeSaved]), qS 15 (by simp)]; exact h15
  have h13' : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hcs' 13 (by simp [calleeSaved]), qS 13 (by simp)]; exact h13
  ihave H104 := ptsN_of_bytes $$ H104
  ihave H96 := ptsN_of_bytes $$ H96
  ihave H104 := slots_of_ptsN $$ H104
  ihave H96 := slots_of_ptsN $$ H96
  ihave Hs := slots_cat 149 1 (by bv_omega) $$ Hs H104
  ihave Hs := slots_cat 150 1 (by bv_omega) $$ Hs H96
  ihave ⟨H80, Hkp⟩ := Hw $$ Hb HQ
  ihave Hfr : fFr P.sp W ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) $$ [Hsp Hpv Hj H88 H80 H48 H40]
  · isplitl [Hsp]; · iexists l, z; iexact Hsp
    isplitl [Hpv]; · iexact Hpv
    iframe Hj H88 H80 H48 H40
  ihave Hfr := fFr_close _ _ _ $$ Hfr
  iapply (f_fin hD hIH (fieldOut l z W [] 0 body) (by rw [fieldOut_len']; simp [fieldFill]; omega)
    (fun h => absurd h hne) (hos.trans hs) hcfg hrip hF' h13')
    $$ Ht Hc HR HB Hfr
  isplitl [Hs]; · iexact Hs
  isplitl [Hos]; · iexact Hos
  isplitr [Hva Hkp]
  · rw [List.append_assoc, show P.r - (out ++ fieldOut l z W [] 0 body).length =
      P.r - out.length - (fieldOut l z W [] 0 body).length by rw [List.length_append]; omega]
    iexact HK
  iframe Hva Hkp

end SafeJIT.X86.Sep
