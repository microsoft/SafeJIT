import SafeJIT.X86.Sep.ToStrArr6

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s array case (`0x406670`): the cycle check over the `joining` stack, the depth
check and the join's setup. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
  [SafeJIT.Holds str_new_spec.Stmt] [SafeJIT.Holds free_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]
  [SafeJIT.Holds js_error_lit.Stmt]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `0x4066aa`: the array is already being joined (a cycle); tail-call `str_new("", 0)`. -/
theorem tsj_cyc {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4066aa#64) (h4 : (f .GPR)[4]! = sp - 216) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, H12, H8, H1, HW, HJ, Fr⟩
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  ihave #Hc := ts_code $$ Ht
  unfold tsFr tsSaved
  icases Fr with ⟨⟨H3, H5, H12', H13, H14, H15⟩, Hd, Hra, K⟩
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with H3 (v := Gr[3]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  all_goals try rw [show sp - 216 + 168#64 = sp - 48 by bv_omega]
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  xstep Hc with H5 (v := Gr[5]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  all_goals try rw [show sp - 216 + 168#64 + 8 = sp - 40 by bv_omega]
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  xstep Hc with H12' (v := Gr[12]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  all_goals try rw [show sp - 216 + 168#64 + 8 + 8 = sp - 32 by bv_omega]
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  xstep Hc with H13 (v := Gr[13]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  all_goals try rw [show sp - 216 + 168#64 + 8 + 8 + 8 = sp - 24 by bv_omega]
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  xstep Hc with H14 (v := Gr[14]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  all_goals try rw [show sp - 216 + 168#64 + 8 + 8 + 8 + 8 = sp - 16 by bv_omega]
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  xstep Hc with H15 (v := Gr[15]!)
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  all_goals try rw [show sp - 216 + 168#64 + 8 + 8 + 8 + 8 + 8 = sp - 8 by bv_omega]
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
  xstep Hc
  have k4 : (f .GPR)[4]! = sp := by tsrfact [h4]
  have k6 : (f .GPR)[6]! = 0#64 := by first | (rw [hgpr]; done) | tsrfact []
  have k7 : (f .GPR)[7]! = 0x418399#64 := by first | (rw [hgpr]; done) | tsrfact []
  have kcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hgpr
  have M := str_new_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (ps := rwPerm) (dq := .own 1) (bs := []) hcfg (by rw [hrip]; try rfl) hpr' (by rw [k4]; exact hal)
    (by rw [k4]; have := tsWx_ge nj; omega) rfl (by rw [k6]; rfl)
  rw [k4, k7] at M
  ihave Hs := slots_cat 198 1 (by bv_omega) $$ Hs Hr
  ihave Hs := slots_cat 199 12 (by bv_omega) $$ Hs H12
  ihave Hs := slots_cat 211 8 (by bv_omega) $$ Hs H8
  ihave Hs := slots_cat 219 1 (by bv_omega) $$ Hs H1
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 1808) (b := sp - 1600) 26 194 (by bv_omega)).1 $$ Hs
  ihave H3 := ts_slot1 $$ H3
  ihave H5 := ts_slot1 $$ H5
  ihave H12' := ts_slot1 $$ H12'
  ihave H13 := ts_slot1 $$ H13
  ihave H14 := ts_slot1 $$ H14
  ihave H15 := ts_slot1 $$ H15
  ihave Hs2 := slots_cat 194 1 (by bv_omega) $$ Hs2 H3
  ihave Hs2 := slots_cat 195 1 (by bv_omega) $$ Hs2 H5
  ihave Hs2 := slots_cat 196 1 (by bv_omega) $$ Hs2 H12'
  ihave Hs2 := slots_cat 197 1 (by bv_omega) $$ Hs2 H13
  ihave Hs2 := slots_cat 198 1 (by bv_omega) $$ Hs2 H14
  ihave Hs2 := slots_cat 199 1 (by bv_omega) $$ Hs2 H15
  ihave He := (show ⊢ bytesQ (0x418399#64 : Addr) (.own 1) rwPerm ([] : List Byte) from .rfl)
  iapply M $$ HC HΦ Hs2 HW He Hra
  iintro %f' %hx ⟨Ho, -, Hs2, HW⟩ Hra
  iapply K $$ %f' %(hx.mono kcs) [Ho Hs Hs2 Hd HW HJ] Hra
  unfold tsQ
  iexists []
  iframe Ho
  ihave Hs := slots_cat 26 200 (by bv_omega) $$ Hs Hs2
  ihave Hd := slots_cat (tsWx nj - 226) 226 (ts_deep_top hsl) $$ Hd Hs
  rw [Nat.sub_add_cancel (tsWx_ge nj)]
  iframe Hd; iframe HW; iexact HJ

end heap

end SafeJIT.X86.Sep
