import SafeJIT.RV.Jit.Intf.ObjRt
import SafeJIT.RV.Jit.Intf.NewArr
import SafeJIT.RV.Jit.Intf.ArrElem
import SafeJIT.RV.Jit.ObjExec
import SafeJIT.RV.Sep.Intf.InterpProp

set_option linter.unusedSectionVars false

/-!
# JIT code for `NEW_OBJECT`, `GET_PROP` and `SET_PROP`
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem chS_cf {h : Nat} {k : Int} {i : JIn} {q : Nat} {s : JS} (hs : StW s)
    (hc : CF i q s (exec (callHelper h >>= fun _ => storeStack A0 k AT_UNKNOWN) i s).2) :
    CF i q s (exec (callHelper h) i s).2 ∧ CF i q (exec (callHelper h) i s).2
      (exec (storeStack A0 k AT_UNKNOWN) i (exec (callHelper h) i s).2).2 :=
  CF.bindK (fun σ => callHelper_spec h σ) (fun σ => storeStack_spec A0 k AT_UNKNOWN σ) hs hc

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_pushF.Stmt]
variable [Holds SafeJIT.Jit.wp_rtCallG.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.rt_new_object_spec.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- The root shape, out of the globals' invariant in `jRes`. -/
theorem jResM_root : jResM ε Φ ls st ⊢ □ shapeAt rootShapeA [] ∗ jResM ε Φ ls st := by
  unfold jResM
  iintro ⟨%hN, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩
  ihave ⟨HS, HL, Hcl⟩ := globalsInv_ic $$ HG
  ihave ⟨#Hr, HS⟩ := shapesInv_root $$ HS
  ihave HG := Hcl $$ HS HL
  isplitl []; · iexact Hr
  isplitl []; · ipureintro; exact hN
  iframe
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  isplitl [HJ]; · iexact HJ
  iexact HD

theorem jRes_root : jRes ε Φ ls st ⊢ □ shapeAt rootShapeA [] ∗ jRes ε Φ ls st := by
  unfold jRes
  iintro ⟨%lm, %hl, R, #Hl⟩
  ihave ⟨#Hr, R⟩ := jResM_root $$ R
  isplitl []; · iexact Hr
  iexists lm
  iframe R
  isplitr
  · ipureintro; exact hl
  iexact Hl

omit G HG in
theorem noW_le : 18 ≤ jeW - 14 + vcW ε.nj (ε.d + 1) := by
  unfold vcW vcR; omega

spec_holds wp_NO := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  rw [exec_OBJ (show 42 ≤ 42 by decide) (show 42 ≤ 44 by decide)] at hc ⊢
  have eO := exec_genObjOp pc (st.length : Int) ε.i s
  simp only [hop, ↓reduceIte] at eO
  simp only [eO] at hc ⊢
  obtain ⟨c3, c4⟩ := chS_cf hs hc
  have s4 := (ch_ext H_NEW_OBJECT ε.i hs).sw
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_NEW_OBJECT ε.i s
  simp only [exec_bind]
  generalize hS4 : (exec (callHelper H_NEW_OBJECT) ε.i s).2 = SD at s4 c4 e1 e2 e3 ⊢
  have hvD : SD.virt = false := by rw [← hS4, callHelper_virt, hvf]
  rw [exec_storeStackM (show A0 < 32 by decide) _ _ hvD (by omega) (by omega)] at c4 ⊢
  ihave ⟨#Hsh, R⟩ := jRes_root $$ R
  iapply (wp_rtCallG (W := 18) (Q := iprop(□ shapeAt rootShapeA []))
    (Q2 := fun x' => iprop(∃ p, ⌜x' 10 = objTag ||| p⌝ ∗ objAt p .obj))
    (show H_NEW_OBJECT < 11 by decide) noW_le
    (fun y h0 h3 h16 hsl h10 h11 h12 => by
      iintro #HC #HΦ #Hsh Hl HW K
      rw [show helperFn H_NEW_OBJECT = &rt_new_object#64 by decide]
      iapply (rt_new_object_spec (pm := ε.pm) (f := f) h0 h3 h16 (by omega)) $$ HC HΦ Hsh [Hl] HW
      · iexact Hl
      iintro %x' %p %hcl %hp Hob Hl HW
      iapply K $$ %x' %hcl [Hob] [Hl] HW
      · iexists p; iframe; ipureintro; exact hp
      iexact Hl)
    hr hls hs c3) $$ Hj R
  iintro !> R
  imodintro
  ihave ⟨Hl, HW, HJ, Hcl⟩ := jResM_rt noW_le $$ R
  isplitl []; · iexact Hsh
  iframe Hl HW HJ
  rw [hS4]
  iintro %x' %hr' ⟨%p, %hp, #Hob⟩ Hl HW HJ
  ihave R := Hcl $$ Hl HW HJ
  ihave R := jRes_ofM $$ R
  have hC := CF.app' s4 (ws := sdxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c4
  iapply (wp_pushF (ls := ls) (st := st) (rs := A0) (show A0 < 32 by decide) (by decide) hC hr'
    (by rw [hls]; push_cast; rfl) (by omega) (by omega)) $$ Hj R []
  · rw [show x' A0 = x' 10 from rfl, hp]; imodintro; iapply objAt_valOk $$ Hob
  iintro !> R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %f %ls %(st ++ [x' A0]) %⟨hr'.scr _ _, hf, hls, by simp, rfl, _, rfl⟩ [] R HV
  iapply (tyOk_pushT (s := SD) (t := AT_UNKNOWN) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr e1 e2 e3) $$ Ht
  · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

end

end SafeJIT.Jit
