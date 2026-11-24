/-
The entry of `parse_int` (`0x40aeb0`): the prologue and the first whitespace test, then
the block lemmas of `SafeJIT.X86.Sep.StrtolParse`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.StrtolParse

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option maxHeartbeats 8000000 in
spec_holds parse_int_spec := by
  replace hrip : f .RIP = 0x40aeb0#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #Ht Hs Herr HE Hn Ho HS Hr K
  ihave #Hc := parse_int_code $$ Ht
  ihave ⟨Hs, ⟨%w2, H2⟩, -⟩ := slots_pick (b := G0[4]! - 8) 2 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w1, H1⟩, -⟩ := slots_pick (b := G0[4]! - 16) 1 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨-, ⟨%w0, H0⟩, -⟩ := slots_pick (b := G0[4]! - 24) 0 0 rfl (by bv_omega) rfl $$ Hs
  rw [ptsN_eq_bytes 8 (G0[4]! - 8) w2, ptsN_eq_bytes 8 (G0[4]! - 16) w1,
    ptsN_eq_bytes 8 (G0[4]! - 24) w0]
  xstep Hc
  have e0 := hgpr
  xstep Hc
  have hs : (f .GPR)[4]! = G0[4]! := by kept rfl
  have q : (f .GPR)[12]! = G0[12]! := by kept rfl
  xstep Hc with H2 writes (bytesOf 8 G0[12]!)
  all_goals try rw [q]
  all_goals try pside hs
  xstep Hc
  have h10 : (f .GPR)[10]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with HS (v := (str ++ [0]).getD 0 0)
  · exact canonical_at (huser 0 (by simp)).canonical (by (try rw [h10]); bv_omega)
  · exact load_at (by (try rw [h10]); bv_omega) (hdat.load1 (i := 0) (by simp))
  · exact readable_at (hdat.readable hfit hr (off := 0) (n := 1) (by simp)) (by (try rw [h10]); bv_omega)
  have e1 := hgpr
  have hs : (f .GPR)[4]! = G0[4]! - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hG]
  have q : (f .GPR)[5]! = G0[5]! := by kept rfl
  xstep Hc with H1 writes (bytesOf 8 G0[5]!)
  all_goals try rw [q]
  all_goals try pside hs
  have eP := hgpr
  xstep Hc
  have eM := hgpr
  have q : (f .GPR)[3]! = G0[3]! := by kept rfl
  have hs : (f .GPR)[4]! = G0[4]! - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      bv_omega
  xstep Hc with H0 writes (bytesOf 8 G0[3]!)
  all_goals try rw [q]
  all_goals try pside hs
  have hs3 : (f .GPR)[4]! = G0[4]! - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; (try rw [hs]); bv_omega
  have eB := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  have hP : PInv G0 (f .GPR) := by
    constructor <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self, eB, e2, e3, eM, eP, e1, e0, hG] <;> (try rfl) <;> (try bv_omega))
  have h6 : (f .GPR)[6]! = G0[7]! + BitVec.ofNat 64 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self, eB, e2, e3, eM, eP, e1, e0, hG] <;> bv_omega
  have h1 : (f .GPR)[1]! = G0[1]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self, eB, e2, e3, eM, eP, e1, e0, hG]
  have h2 : (f .GPR)[2]!.setWidth 8 = (str ++ [0]).getD 0 0 := by
    rw [hgpr]; simp (disch := decide) only [gpr32, vector_set!_getElem!_ne,
      vector_set!_getElem!_self, eB, e2, e3, eM, eP, e1, e0, hG]
    generalize (str ++ [0]).getD 0 0 = b; bv_decide
  have hW : pWsAt E Φ ra dq' pm' dq ps str G0 0 :=
    p_wsloop (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (dq := dq) (ps := ps)
      (str := str) (G0 := G0) hpr' hr str.length 0 (by omega)
  have hPo := hP
  have h6o := h6
  have h1o := h1
  xstep Hc
  have hk : f .GPR = _ := hgpr.trans e4.symm
  have hP : PInv G0 (f .GPR) := by rw [hk]; exact hP
  have h6 : (f .GPR)[6]! = G0[7]! + BitVec.ofNat 64 0 := by rw [hk]; exact h6
  have h1 : (f .GPR)[1]! = G0[1]! := by rw [hk]; exact h1
  have h2 : (f .GPR)[2]!.setWidth 8 = (str ++ [0]).getD 0 0 := by rw [hk]; exact h2
  split at hrip
  · iapply p_sp hpr' hr 0 (by omega) (fun _ => hW) hcfg hrip hP h6 h1 h2 $$ Hc HS Hn Ho HE Herr
    simp only [pFrame, ptsN_eq_bytes]
    isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [Hr]; · iexact Hr
    iexact K
  rename_i hc
  have hlen : 0 < str.length := by
    rcases Nat.lt_or_ge 0 str.length with hh | hh
    · exact hh
    exfalso
    have hl : 0 = str.length := by omega
    simp (disch := decide) only [gpr32, e2, e3, e4, eB, eM, eP, e1, e0, vector_set!_getElem!_self,
      vector_set!_getElem!_ne] at hc
    have hz : (str ++ [0]).getD 0 0 = 0 := by rw [hl, getD_len_zero]
    rw [hz] at hc
    revert hc; decide
  xstep Hc
  have hk : f .GPR = _ := hgpr.trans e4.symm
  iapply hW f hcfg hrip (by rw [hk]; exact hPo) (by rw [hk]; exact h6o)
    (by rw [hk]; exact h1o) hlen $$ Hc HS Hn Ho HE Herr
  simp only [pFrame, ptsN_eq_bytes]
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [Hr]; · iexact Hr
  iexact K

end SafeJIT.X86.Sep
