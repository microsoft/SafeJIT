/-
`__fmt`: the loop by induction, and the prologue (`fmt_spec`).
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.PrintfP10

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.stdio_write_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.fmt_e_spec.Stmt]

/-- The loop head at every format position, by induction on the remaining length. -/
theorem f_loop {P : FP} (hP : FOk P) : ∀ d i, P.fs.length + 1 - i = d → fLoopAt P i := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i hd
    have hIH : fIH P i := fun i' hi' => by
      by_cases h : i' ≤ P.fs.length
      · exact ih _ (by omega) i' rfl
      · intro k js out c os' f hI; exact absurd hI.1 h
    exact f_head hP hIH (f_dir hP hIH)

set_option maxHeartbeats 8000000 in
spec_holds fmt_spec := by
  replace hrip : f .RIP = 0x4094e0#64 := hrip
  generalize hG : f .GPR = Gr at *
  let P : FP := ⟨E, Φ, ra, dq', pm', Gr, os, acc, r, m, dqf, pf, fs, dqr, pr, dqa, pa, rsa, ov, R, O, args, ss, pm⟩
  have hP : FOk P :=
    ⟨hpr', hal, hpf, hprr, hpa, h0, hmr, hr64, hfs, hpm⟩
  clear hpf
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #HR Hs Hos Hk HB Hva Hstr Hbn Hd Hra K
  ihave #Hc := fmt_code $$ Ht
  xstep Hc with HB (v := (fs ++ [0]).getD 0 0)
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (simpa using hdat.load1 (i := 0) (by simp))
  all_goals try (simpa using hdat.readable hfit hP.pf (n := 1) (off := 0) (by simp))
  xstep Hc
  xstep Hc
  have hz := cstr_getD_eq_zero h0 (j := 0) (Nat.zero_le _)
  by_cases hl : fs.length = 0
  · rw [hz.2 hl.symm, if_pos (by decide)] at hrip
    xstep Hc with Hra (v := ra)
    all_goals try rw [hgpr]
    all_goals try simp (disch := decide) only [vector_set!_getElem!_ne]
    all_goals try rw [hsp]
    all_goals try exact hdat.load8 hfit
    all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
    have hx : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, fun j hj => ?_⟩
      · pfxreg; rw [hsp]
      · rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    iapply K $$ %f %hx [Hs Hos Hk HB Hva Hstr Hbn Hd] Hra
    iexists os, [], c
    isplitr
    · ipureintro
      refine ⟨SameFds.refl os, by simp, fun h => ?_⟩
      rw [List.length_eq_zero_iff.1 hl] at h; exact absurd h EObA.not_nil
    simp only [List.append_nil, List.length_nil, Nat.sub_zero]
    iframe
  rw [if_neg (by rw [beq_eq_false_iff_ne.2 (mt hz.1 (by omega))]; decide)] at hrip
  ihave ⟨Hs, H4⟩ := (slots_split (a := sp - 1296) (b := sp - 32) 158 4 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hfr⟩ := (slots_split (a := sp - 1296) (b := sp - 88) 151 7 (by bv_omega)).1 $$ Hs
  ihave ⟨H4, H8, -⟩ := slots_pick (b := sp - 8) 3 0 rfl (by bv_omega) rfl $$ H4
  ihave ⟨H4, H16, -⟩ := slots_pick (b := sp - 16) 2 0 rfl (by bv_omega) rfl $$ H4
  ihave ⟨H4, H24, -⟩ := slots_pick (b := sp - 24) 1 0 rfl (by bv_omega) rfl $$ H4
  ihave ⟨-, H32, -⟩ := slots_pick (b := sp - 32) 0 0 rfl (by bv_omega) rfl $$ H4
  ihave ⟨%w, H8⟩ := H8
  rw [ptsN_eq_bytes 8 (sp - 8) w]
  xstep Hc with H8 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try rw [hsp]
  all_goals try mside
  ihave ⟨%w, H16⟩ := H16
  rw [ptsN_eq_bytes 8 (sp - 16) w]
  xstep Hc with H16 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try rw [hsp]
  all_goals try rw [show sp - 8 - 8 = sp - 16 by bv_omega]
  all_goals try mside
  xstep Hc
  ihave ⟨%w, H24⟩ := H24
  rw [ptsN_eq_bytes 8 (sp - 24) w]
  xstep Hc with H24 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try rw [hsp]
  all_goals try rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega]
  all_goals try mside
  xstep Hc
  ihave ⟨%w, H32⟩ := H32
  rw [ptsN_eq_bytes 8 (sp - 32) w]
  xstep Hc with H32 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try rw [hsp]
  all_goals try rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega]
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  subst hsp
  have hF : FR P (f .GPR) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    · rfl
    · show _ = Gr[4]! - 88; bv_omega
    all_goals rfl
  have h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp [P]
  have h0' : (f .GPR)[0]! = BitVec.setWidth 64 ((P.fs ++ [0]).getD 0 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hI : FInv P 0 0 0 [] c := by
    obtain ⟨mr, h1, h2⟩ := hV
    refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simpa using hva, ⟨mr, by simpa using h1, by simpa using h2⟩, ?_⟩
    simp only [List.drop_zero]; exact .inr (Classical.em _)
  have hIH : fIH P 0 := fun i' _ => f_loop hP _ i' rfl
  ihave H8 := ptsN_of_bytes $$ H8
  ihave H16 := ptsN_of_bytes $$ H16
  ihave H24 := ptsN_of_bytes $$ H24
  ihave H32 := ptsN_of_bytes $$ H32
  iapply (f_body hP (SameFds.refl os) hI hIH (f_dir hP hIH) hcfg hrip hF h7 h0' (by show 0 < fs.length; omega))
    $$ Ht Hc HR HB Hfr [Hs Hos Hk Hva H8 H16 H24 H32 Hstr Hbn Hd Hra K]
  simp only [P, fRes, fKeep, fSaves, fK, fPost, List.append_nil, List.length_nil, Nat.sub_zero]
  iframe

end SafeJIT.X86.Sep
