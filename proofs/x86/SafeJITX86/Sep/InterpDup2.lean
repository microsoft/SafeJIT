/-
The interpreter's `DUP2` instruction (a 16-byte SSE copy).
-/
import SafeJITX86.Sep.InterpOps
import SafeJITX86.Sep.Heap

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

/-- Two adjacent words as 16 bytes. -/
theorem vb_pair16 (a : Addr) (x y : BitVec 64) :
    ptsN a (.own 1) rwPerm 8 x ∗ ptsN (a + 8) (.own 1) rwPerm 8 y ⊣⊢
      bytesQ a (.own 1) rwPerm (bytesOf 16 (y ++ x)) := by
  rw [bytesOf_16', show (y ++ x).extractLsb' 0 64 = x by bv_decide,
    show (y ++ x).extractLsb' 64 64 = y by bv_decide]
  refine .trans ?_ (bytesQ_append _ _ _).symm
  rw [bytesOf_length, ptsN_eq_bytes, ptsN_eq_bytes]
  exact .rfl

set_option maxHeartbeats 4000000 in
theorem vb_dup2 {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.DUP2 := by
  vb_pre 0x4057a0#64
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by have := hfx.fx.fits; omega⟩
  obtain ⟨st, y, rfl⟩ := pop1 (show 1 ≤ st.length by omega)
  obtain ⟨st, x, rfl⟩ := pop1 (show 1 ≤ st.length by simp at hpop; omega)
  simp only [List.length_append, List.length_cons, List.length_nil] at h12 hm hnext hsm hpop hd1
  rw [← List.append_assoc, ← List.append_assoc]
  ihave ⟨Hv, Hy, #Hyv⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
    (by simp; bv_omega) $$ Hv
  ihave ⟨Hv, Hx, #Hxv⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  ihave ⟨⟨%w1, Hw1⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  ihave ⟨⟨%w2, Hw2⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  ihave Hw := (vb_pair16 _ w1 w2).1 $$ [Hw1 Hw2]
  · iframe
  rw [show A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) =
    A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 by bv_omega]
  ihave Hxy := (vb_pair16 _ x y).1 $$ [Hx Hy]
  · iframe
  have hal := hfx.fx.al
  have e1 : Gr[12]! + 18446744073709551600#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Hxy (v := y ++ x)
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try pside)
  xstep Hc
  have e2 : Gr[12]! + 16#64 + 18446744073709551600#64 =
      A.a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [x] ++ [y]).length)) := by
    rw [h12]; simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  obtain ⟨V, hVz⟩ : ∃ V : BitVec 128, V = ((f .ZMM)[0]!).extractLsb' 0 128 := ⟨_, rfl⟩
  have hV : V = y ++ x := by
    rw [hVz, hzmm]; simp (disch := decide) only [vector_set!_getElem!_self]; exact setXmm_lo _ _
  xstep Hc with Hw writes (bytesOf 16 V)
  all_goals vc_side (try rw [setXmm_lo, ← hV])
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
  all_goals vc_side (try rw [e2])
  all_goals vc_side (first
    | (simpa using (huser 0 (by simp)).canonical)
    | (simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp))
    | (simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp))
    | exact writes_store _
    | exact hdat.store (by simp) (by decide) V)
  trace_state

  sorry

end SafeJIT.X86.Sep
