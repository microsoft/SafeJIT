/-
The interpreter's stack and variable instructions: `CONST`, `POP`, `DUP`, `DUP2`,
`GET_LOCAL`, `SET_LOCAL`, `GET_GLOBAL`, `SET_GLOBAL`.
-/
import SafeJIT.X86.Sep.InterpDisp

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

theorem vb_u16_sh {k : Nat} (h : k < 65536) :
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
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, h0, hrip⟩ Hs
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
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, h0, hrip⟩ Hs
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
  ihave #Hu := vb_code_u16 (HG := HG1) (i := pc + 1) (by omega) $$ Ho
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
  all_goals vc_side (try rw [vb_u16_sh hu16])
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

set_option maxHeartbeats 8000000 in
theorem vb_set_local {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.SET_LOCAL := by
  vb_pre 0x405760#64
  have hidx : fi.fc.u16 (pc + 1) < fi.fc.nlocals := hw.2.2.2.2.2.2.2.1 (by rw [hop]; simp [Op.SET_LOCAL])
  have hu16 : fi.fc.u16 (pc + 1) < 65536 := by
    unfold FnCode.u16 FnCode.byte; have := (fi.fc.code.getD (pc + 1) 0).isLt
    have := (fi.fc.code.getD (pc + 1 + 1) 0).isLt; omega
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h12 hm hnext hsm hpop hd1
  rw [← List.append_assoc]
  ihave ⟨Hv, Hp, #Hpv⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  have hu : fi.fc.u16 (pc + 1) < (ls ++ st).length := by simp; omega
  ihave ⟨#Ho, Hfr⟩ := vbFr_obj (HG := HG1) $$ Hfr
  ihave ⟨Ha, Hfc⟩ := vbFr_a (HG := HG1) $$ Hfr
  ihave #Hu := vb_code_u16 (HG := HG1) (i := pc + 1) (by omega) $$ Ho
  ihave ⟨Hl, #Hlv, Hvc⟩ := vstk_get (HG := HG1) (ls ++ st) _ A.a hu $$ Hv
  rw [ptsN_eq_bytes 8 (A.a + _) (ls ++ st)[_], ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) v,
    ptsN_eq_bytes 8 (A.S - _) A.a]
  have hal := hfx.fx.al
  have e1 : Gr[12]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Hp (v := v)
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try pside)
  have ec : Gr[14]! + Gr[5]! + 1#64 = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [h14, h5]; bv_omega
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
  all_goals vc_side (try rw [ec])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc with Ha (v := A.a)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]))
  all_goals vc_side (try pside)
  xstep Hc with Hl writes (bytesOf 8 v)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
  all_goals vc_side (try rw [vb_u16_sh hu16])
  all_goals vc_side (try pside)
  xstep Hc
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave Hv := Hvc $$ %v Hl Hpv
  ihave Hfr := Hfc $$ Ha
  ihave Hsl := slots_mv (show A.a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [v]).length)) =
      A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 by
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega) $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Hp Hsl]
  · iframe
  have hR : VbRS A p fi f pc ((ls.set (fi.fc.u16 (pc + 1)) v).length + st.length) := by
    vb_rs
    simp only [List.length_set]; bv_omega
  iapply vb_adv (op := Op.SET_LOCAL) (n := n + 1) hfx hR (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    (by decide) (by have := hfx.fx.wf.2.1; show pc + 3 ≤ 65535; omega) hrip $$ HX IH
  unfold vbResE vbRes
  rw [show opSize Op.SET_LOCAL = 3 from rfl, ← List.set_append_left _ _ (by omega)]
  isplitr
  · ipureintro; simp only [List.length_set]
    exact ⟨hls, by simpa [opSize, opArgBytes, Op.SET_LOCAL] using hnext, by omega, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp

set_option maxHeartbeats 8000000 in
theorem vb_const {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.CONST := by
  vb_pre 0x405818#64
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fx.fits; omega⟩
  have hidx : fi.fc.u16 (pc + 1) < fi.consts.length := by
    have := hw.2.2.2.2.2.2.1 (by rw [hop]); have := hfx.fx.ncs; omega
  have hu16 : fi.fc.u16 (pc + 1) < 65536 := by
    unfold FnCode.u16 FnCode.byte; have := (fi.fc.code.getD (pc + 1) 0).isLt
    have := (fi.fc.code.getD (pc + 1 + 1) 0).isLt; omega
  ihave ⟨#Ho, Hfr⟩ := vbFr_obj (HG := HG1) $$ Hfr
  ihave ⟨#Hcs, Hfr⟩ := vbFr_cs (HG := HG1) $$ Hfr
  ihave #Hu := vb_code_u16 (HG := HG1) (i := pc + 1) (by omega) $$ Ho
  ihave ⟨Hcp, Hce⟩ := vb_const_cell (HG := HG1) hidx $$ Ho
  ihave #Hcv := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk (HG := HG1) v)
    (List.getElem?_eq_getElem hidx)) $$ Hcs
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  rw [ptsN_eq_bytes 8 (A.a + _) w, ptsN_eq_bytes 8 (p + _) fi.constsP, ptsN_eq_bytes 8 (fi.constsP + _) _]
  have hal := hfx.fx.al
  have ec : Gr[14]! + Gr[5]! + 1#64 = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [h14, h5]; bv_omega
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals vc_side (try rw [ec])
  all_goals vc_side (try pside)
  xstep Hc with Hcp (v := fi.constsP)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]))
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc with Hce (v := fi.consts[fi.fc.u16 (pc + 1)])
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
  all_goals vc_side (try rw [vb_u16_sh hu16])
  all_goals vc_side (try pside)
  have e2 : Gr[12]! + 8#64 + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Hw writes (bytesOf 8 fi.consts[fi.fc.u16 (pc + 1)])
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
  all_goals vc_side (try rw [e2])
  all_goals vc_side (try pside)
  xstep Hc
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave Hv := vstk_push (HG := HG1) (a := A.a) (vs := ls ++ st)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ [Hv Hw]
  · iframe Hv Hw; iexact Hcv
  have hR : VbRS A p fi f pc (ls.length + (st ++ [fi.consts[fi.fc.u16 (pc + 1)]]).length) := by
    vb_rs
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  iapply vb_adv (op := Op.CONST) (n := n) hfx hR (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    (by decide) (by have := hfx.fx.wf.2.1; show pc + 3 ≤ 65535; omega) hrip $$ HX IH
  unfold vbResE vbRes
  rw [show opSize Op.CONST = 3 from rfl, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by simpa [opSize, opArgBytes, Op.CONST] using hnext, hd1, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

theorem vb_g_addr {k : Nat} (h : k < 65536) :
    BitVec.setWidth 64 (BitVec.ofNat 16 k) <<< 3#2 + 4412192#64 = gVals + BitVec.ofNat 64 (8 * k) := by
  rw [vb_u16_sh h, BitVec.add_comm, show (gVals : Addr) = 0x435320#64 from rfl]

set_option maxHeartbeats 8000000 in
theorem vb_get_global {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.GET_GLOBAL := by
  vb_pre 0x405740#64
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hfx.fx.fits; omega⟩
  have hidx : fi.fc.u16 (pc + 1) < 4096 := hw.2.2.2.2.2.2.2.2.1 (by rw [hop]; simp [Op.GET_GLOBAL])
  have hu16 : fi.fc.u16 (pc + 1) < 65536 := by omega
  ihave ⟨#Ho, Hfr⟩ := vbFr_obj (HG := HG1) $$ Hfr
  ihave ⟨Hgl, Hfc⟩ := vbFr_gl (HG := HG1) $$ Hfr
  ihave #Hu := vb_code_u16 (HG := HG1) (i := pc + 1) (by omega) $$ Ho
  ihave ⟨%g, Hg, #Hgv, Hgc⟩ := vb_globals_get (HG := HG1) hidx $$ Hgl
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  rw [ptsN_eq_bytes 8 (A.a + _) w, ptsN_eq_bytes 8 (gVals + _) g]
  have hal := hfx.fx.al
  have ec : Gr[14]! + Gr[5]! + 1#64 = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [h14, h5]; bv_omega
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals vc_side (try rw [ec])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc with Hg (v := g)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
  all_goals vc_side (try rw [vb_g_addr hu16])
  all_goals vc_side (try pside)
  have e2 : Gr[12]! + 8#64 + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Hw writes (bytesOf 8 g)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
  all_goals vc_side (try rw [e2])
  all_goals vc_side (try pside)
  xstep Hc
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave Hgl := Hgc $$ Hg
  ihave Hfr := Hfc $$ Hgl
  ihave Hv := vstk_push (HG := HG1) (a := A.a) (vs := ls ++ st)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ [Hv Hw]
  · iframe Hv Hw; iexact Hgv
  have hR : VbRS A p fi f pc (ls.length + (st ++ [g]).length) := by
    vb_rs
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  iapply vb_adv (op := Op.GET_GLOBAL) (n := n) hfx hR (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    (by decide) (by have := hfx.fx.wf.2.1; show pc + 3 ≤ 65535; omega) hrip $$ HX IH
  unfold vbResE vbRes
  rw [show opSize Op.GET_GLOBAL = 3 from rfl, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by simpa [opSize, opArgBytes, Op.GET_GLOBAL] using hnext, hd1, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 8000000 in
theorem vb_set_global {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.SET_GLOBAL := by
  vb_pre 0x405888#64
  have hidx : fi.fc.u16 (pc + 1) < 4096 := hw.2.2.2.2.2.2.2.2.1 (by rw [hop]; simp [Op.SET_GLOBAL])
  have hu16 : fi.fc.u16 (pc + 1) < 65536 := by omega
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h12 hm hnext hsm hpop hd1
  rw [← List.append_assoc]
  ihave ⟨Hv, Hp, #Hpv⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  ihave ⟨#Ho, Hfr⟩ := vbFr_obj (HG := HG1) $$ Hfr
  ihave ⟨Hgl, Hfc⟩ := vbFr_gl (HG := HG1) $$ Hfr
  ihave #Hu := vb_code_u16 (HG := HG1) (i := pc + 1) (by omega) $$ Ho
  ihave ⟨%g, Hg, Hgc⟩ := globalsInv_set (HG := HG1) _ hidx $$ Hgl
  rw [ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) v, ptsN_eq_bytes 8 (gVals + _) g]
  have hal := hfx.fx.al
  have e1 : Gr[12]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  xstep Hc with Hp (v := v)
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try pside)
  have ec : Gr[14]! + Gr[5]! + 1#64 = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [h14, h5]; bv_omega
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
  all_goals vc_side (try rw [ec])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc with Hg writes (bytesOf 8 v)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]))
  all_goals vc_side (try rw [vb_g_addr hu16])
  all_goals vc_side (try pside)
  xstep Hc
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave Hgl := Hgc $$ %v Hpv Hg
  ihave Hfr := Hfc $$ Hgl
  ihave Hsl := slots_mv (show A.a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [v]).length)) =
      A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) + 8 by
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega) $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Hp Hsl]
  · iframe
  have hR : VbRS A p fi f pc (ls.length + st.length) := by
    vb_rs
    bv_omega
  iapply vb_adv (op := Op.SET_GLOBAL) (n := n + 1) hfx hR (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    (by decide) (by have := hfx.fx.wf.2.1; show pc + 3 ≤ 65535; omega) hrip $$ HX IH
  unfold vbResE vbRes
  rw [show opSize Op.SET_GLOBAL = 3 from rfl]
  isplitr
  · ipureintro
    exact ⟨hls, by simpa [opSize, opArgBytes, Op.SET_GLOBAL] using hnext, by omega, by omega⟩
  iframe Hv Hfr Hsl

end SafeJIT.X86.Sep
