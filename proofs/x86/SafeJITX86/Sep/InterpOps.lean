/-
The interpreter's stack and variable instructions: `CONST`, `POP`, `DUP`, `DUP2`,
`GET_LOCAL`, `SET_LOCAL`, `GET_GLOBAL`, `SET_GLOBAL`.
-/
import SafeJITX86.Sep.InterpDisp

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

theorem u16_sh {k : Nat} (h : k < 65536) :
    BitVec.setWidth 64 (BitVec.ofNat 16 k) <<< 3#2 = BitVec.ofNat 64 (8 * k) := by
  have key : ∀ x : BitVec 16, BitVec.setWidth 64 x <<< 3#2 = BitVec.setWidth 64 x * 8#64 := by
    intro x; bv_decide
  rw [key]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

set_option hygiene false in
/-- Enter the handler at `addr`: introduce the state and open the context. -/
macro "vb_pre " addr:term : tactic => `(tactic| (
  iintro #HX #IH
  unfold vbH
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, hrip⟩ Hs
  replace hrip : f .RIP = $addr := by rw [hrip]; rfl
  unfold vbResE vbRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.fx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL,
    Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  ihave #HC := vbCx_C $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  generalize hG : f .GPR = Gr at *))

set_option hygiene false in
/-- The registers at the advance. -/
macro "vb_rs" : tactic => `(tactic| (
  refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
      vector_set!_getElem!_self, h4, h12, h13, h14, h15]))

set_option maxHeartbeats 8000000 in
theorem vb_pop {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.POP := by
  iintro #HX #IH
  unfold vbH
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, hrip⟩ Hs
  replace hrip : f .RIP = 0x405808#64 := by rw [hrip]; rfl
  unfold vbResE vbRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hw := wf_at hfx.fx.wf hd
  have hlen := hw.2.1
  have hpop := hw.2.2.1
  have hd1 := hw.2.2.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1
  simp only [FnCode.effect, hop, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL,
    Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hlen hpop hd1 hnext
  simp at hlen hpop hd1 hnext
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  ihave #HC := vbCx_C $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h12 hm hnext hsm hpop
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, -⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  have hb : A.a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [v]).length)) =
      A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  ihave Hsl := slots_mv hb $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Ht Hsl]
  · iframe
  have hR : VbRS A p fi f pc (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, h4, h12, h13, h14, h15]
    bv_omega
  iapply vb_adv (op := Op.POP) (n := n + 1) hfx hR (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    (by decide) (by have := hfx.fx.wf.2.1; show pc + 1 ≤ 65535; omega) hrip $$ HX IH
  unfold vbResE vbRes
  rw [show opSize Op.POP = 1 from rfl]
  isplitr
  · ipureintro; simp at hm hnext hsm ⊢
    exact ⟨hls, by simpa using hnext, by omega, by omega⟩
  iframe Hv Hfr Hsl

set_option maxHeartbeats 8000000 in
theorem vb_dup {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.DUP := by
  vb_pre 0x4057f0#64
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fx.fits; omega⟩
  have hu : ls.length + st.length - 1 < (ls ++ st).length := by simp; omega
  ihave ⟨Ht, #Htv, Hvc⟩ := vstk_read (HG := HG1) (a := A.a) (ls ++ st) _ hu $$ Hv
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  rw [ptsN_eq_bytes 8 (A.a + _) (ls ++ st)[_], ptsN_eq_bytes 8 (A.a + _) w]
  have hal := hfx.fx.al
  have e1 : Gr[12]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length - 1)) := by
    rw [h12]; bv_omega
  xstep Hc with Ht (v := (ls ++ st)[ls.length + st.length - 1])
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try pside)
  xstep Hc
  have e2 : Gr[12]! + 8#64 + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Hw writes (bytesOf 8 (ls ++ st)[ls.length + st.length - 1])
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
  all_goals vc_side (try rw [e2])
  all_goals vc_side (try pside)
  xstep Hc
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave Hv := Hvc $$ Ht
  ihave Hv := vstk_push (HG := HG1) (a := A.a) (vs := ls ++ st)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ [Hv Hw]
  · iframe Hv Hw; iexact Htv
  have hR : VbRS A p fi f pc (ls.length + (st ++ [(ls ++ st)[ls.length + st.length - 1]]).length) := by
    vb_rs
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  iapply vb_adv (op := Op.DUP) (n := n) hfx hR (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    (by decide) (by have := hfx.fx.wf.2.1; show pc + 1 ≤ 65535; omega) hrip $$ HX IH
  unfold vbResE vbRes
  rw [show opSize Op.DUP = 1 from rfl, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by omega, by omega, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 8000000 in
theorem vb_get_local {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.GET_LOCAL := by
  vb_pre 0x405780#64
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fx.fits; omega⟩
  have hidx : fi.fc.u16 (pc + 1) < fi.fc.nlocals := hw.2.2.2.2.2.2.2.1 (by rw [hop]; simp [Op.GET_LOCAL])
  have hu : fi.fc.u16 (pc + 1) < (ls ++ st).length := by simp; omega
  have hu16 : fi.fc.u16 (pc + 1) < 65536 := by
    unfold FnCode.u16 FnCode.byte; have := (fi.fc.code.getD (pc + 1) 0).isLt
    have := (fi.fc.code.getD (pc + 1 + 1) 0).isLt; omega
  ihave ⟨#Ho, Hfr⟩ := vbFr_obj (HG := HG1) $$ Hfr
  ihave ⟨Ha, Hfc⟩ := vbFr_a (HG := HG1) $$ Hfr
  ihave #Hu := code_u16 (HG := HG1) (i := pc + 1) (by omega) $$ Ho
  ihave ⟨Hl, #Hlv, Hvc⟩ := vstk_read (HG := HG1) (a := A.a) (ls ++ st) _ hu $$ Hv
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  rw [ptsN_eq_bytes 8 (A.a + _) (ls ++ st)[_], ptsN_eq_bytes 8 (A.a + _) w, ptsN_eq_bytes 8 (A.S - _) A.a]
  have hal := hfx.fx.al
  have ec : Gr[14]! + Gr[5]! + 1#64 = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [h14, h5]; bv_omega
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals vc_side (try rw [ec])
  all_goals vc_side (try pside)
  xstep Hc with Ha (v := A.a)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]))
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc with Hl (v := (ls ++ st)[fi.fc.u16 (pc + 1)])
  all_goals vc_side (try rw [u16_sh hu16])
  all_goals vc_side (try pside)
  have e2 : Gr[12]! + 8#64 + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Hw writes (bytesOf 8 (ls ++ st)[fi.fc.u16 (pc + 1)])
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
  all_goals vc_side (try rw [e2])
  all_goals vc_side (try pside)
  xstep Hc
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave Hv := Hvc $$ Hl
  ihave Hfr := Hfc $$ Ha
  ihave Hv := vstk_push (HG := HG1) (a := A.a) (vs := ls ++ st)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ [Hv Hw]
  · iframe Hv Hw; iexact Hlv
  have hR : VbRS A p fi f pc (ls.length + (st ++ [(ls ++ st)[fi.fc.u16 (pc + 1)]]).length) := by
    vb_rs
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  iapply vb_adv (op := Op.GET_LOCAL) (n := n) hfx hR (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    (by decide) (by have := hfx.fx.wf.2.1; show pc + 3 ≤ 65535; omega) hrip $$ HX IH
  unfold vbResE vbRes
  rw [show opSize Op.GET_LOCAL = 3 from rfl, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by simpa [opSize, opArgBytes, Op.GET_LOCAL] using hnext, hd1, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

end SafeJIT.X86.Sep
