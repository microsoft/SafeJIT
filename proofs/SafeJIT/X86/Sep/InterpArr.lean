/-
The interpreter's `NEW_ARRAY` instruction (`0x405960`): call `rt_new_array` on the top `k` values.
-/
import SafeJIT.X86.Sep.InterpOps
import SafeJIT.X86.Sep.InterpFrame
import SafeJIT.X86.Sep.Intf.Array
import SafeJIT.Sep.Model.InterpArr

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

private theorem vb_nwa_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 38) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 3 ∧ fc.u16 (pc + 1) ≤ k ∧
      fc.depthAt (pc + 3) = ((k - fc.u16 (pc + 1) + 1 : Nat) : Int) ∧
      k - fc.u16 (pc + 1) + 1 ≤ fc.maxStack ∧ pc + 3 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, -, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega

theorem vb_u16_sh8 {k : Nat} (h : k < 65536) :
    BitVec.setWidth 64 (BitVec.ofNat 16 k) <<< (3#8 &&& 63#8) = BitVec.ofNat 64 (8 * k) := by
  have key : ∀ x : BitVec 16, BitVec.setWidth 64 x <<< (3#8 &&& 63#8) = BitVec.setWidth 64 x * 8#64 := by
    intro x; bv_decide
  rw [key]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds rt_new_array_spec.Stmt]

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem vb_new_array {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.NEW_ARRAY := by
  iintro #HX #IH
  unfold vbH
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, h0, hrip⟩ Hs
  replace hrip : f .RIP = 0x405960#64 := by rw [hrip]; rfl
  unfold vbResE vbRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨hsz, hk, hnext, hd1, hlen⟩ := vb_nwa_wf hop (wf_at hfx.fx.wf hd)
  have hlen' : fi.fc.len ≤ 65535 := hfx.fx.wf.2.1
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  have hu16 : fi.fc.u16 (pc + 1) < 65536 := by
    unfold FnCode.u16 FnCode.byte; have := (fi.fc.code.getD (pc + 1) 0).isLt
    have := (fi.fc.code.getD (pc + 1 + 1) 0).isLt; omega
  obtain ⟨s, es, rfl, hes⟩ : ∃ s es, st = s ++ es ∧ es.length = fi.fc.u16 (pc + 1) :=
    ⟨st.take (st.length - fi.fc.u16 (pc + 1)), st.drop (st.length - fi.fc.u16 (pc + 1)),
      by simp, by simp; omega⟩
  simp only [List.length_append] at h12 hd hm hsm hnext hd1 hk
  have hW2 : 22 + 16 ≤ vcW A.nj A.d := by unfold vcW vcR; omega
  have hal128 : (A.S - 128).toNat % 16 = 8 := by have := hfx.al; bv_omega
  have hS : 8 * (22 + 16) ≤ A.S.toNat := by have := hfx.sl; omega
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave ⟨#Ho, Hfr⟩ := vbFr_obj (HG := HG1) $$ Hfr
  ihave #Hu := vb_code_u16 (HG := HG1) (i := pc + 1) (by omega) $$ Ho
  rw [← List.append_assoc]
  ihave ⟨Hv, He⟩ := (vstk_split (ls ++ s) es (b := A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)))
    (by simp)).1 $$ Hv
  ihave ⟨He, #Hes⟩ := vstk_valOk es _ $$ He
  ihave He := vstk_bytes es _ $$ He
  ihave ⟨#Ho', Hf, H104, H96, Hk, Hr, HW, HJ, Hfc⟩ :=
    vbFr_call (HG := HG1) (HG0 := HG0) (E := E) (Φ := Φ) (k := 22) hfx hW2 $$ Hfr
  ihave ⟨⟨%w8, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (A.S - 128) w8]
  generalize hG : f .GPR = Gr at *
  have ec : Gr[14]! + Gr[5]! + 1#64 = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [h14, h5]; bv_omega
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals vc_side (try rw [ec])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have eB : Gr[12]! - BitVec.setWidth 64 (BitVec.ofNat 16 (fi.fc.u16 (pc + 1))) <<< (3#8 &&& 63#8) =
      A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) := by
    rw [vb_u16_sh8 hu16, h12, ← hes]; bv_omega
  have g5 : (f .GPR)[5]! = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, eB]
  have g7 : (f .GPR)[7]! = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, eB]
  have g12 : (f .GPR)[12]! = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, eB]
  have g6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 es.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hes]; apply BitVec.eq_of_toNat_eq; simp; omega
  have gs : ∀ i : Nat, i ≠ 0 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 12 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h5 h6 h7 h12; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF : f .GPR = F at *
  have g4 := gs 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x40597f#64 := ⟨_, rfl⟩
  have hs8 : F[4]! - 8 = A.S - 128 := by rw [g4, h4]; bv_omega
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals vc_side (try rw [hs8])
  all_goals vc_side (try (subst hra1; pside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = A.S - 128 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have gg : ∀ i, i ≠ 4 → (f .GPR)[i]! = F[i]! := by
    intro i h4; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have M := rt_new_array_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := A.pm) (ps := rwPerm) (dq := .own 1) (vs := es) hcfg hrip rfl rfl (by omega)
    (by rw [gg 6 (by decide)]; exact g6)
  rw [h4c, gg 7 (by decide), g7] at M
  ihave Hk := slots_mv (b := A.S - 128 - 176) (by bv_omega) $$ Hk
  iapply M $$ HC HΦ Hes Hk HW He Hr
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%q, %hq, #Hq, He, Hk, HW⟩ Hr
  subst hra1
  have k3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = F[i]! := by
    intro i hi
    have hi' : i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, gg i hi']
  have q3 : (f3 .GPR)[3]! = BitVec.ofNat 64 Op.NEW_ARRAY :=
    (k3 3 (by decide)).trans ((gs 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3)
  have q5 := (k3 5 (by decide)).trans g5
  have q12 := (k3 12 (by decide)).trans g12
  have q13 := (k3 13 (by decide)).trans
    ((gs 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13)
  have q14 := (k3 14 (by decide)).trans
    ((gs 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14)
  have q15 := (k3 15 (by decide)).trans
    ((gs 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15)
  have q4 : (f3 .GPR)[4]! = A.S - 120 := by rw [h43]; bv_omega
  clear k3 hk3 gg gs M
  generalize hF3 : f3 .GPR = F3 at *
  ihave Hr := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword 4217215#64) ⊢ slots (A.S - 128) 1 by
    rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ Hr
  ihave Hk := slots_mv (b := A.S - 128 - BitVec.ofNat 64 (8 * 22)) (by bv_omega) $$ Hk
  ihave Hfr := Hfc $$ Hf H96 Hk Hr HW HJ H104
  ihave He := bytes_slots es.length _ (wordsBytes es) (wordsBytes_length es) $$ He
  ihave Hsl := (slots_split (a := A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)))
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + (s.length + es.length)))) es.length n
    (by rw [show 8 * (ls.length + (s.length + es.length)) = 8 * (ls.length + s.length) + 8 * es.length
      by omega, BitVec.ofNat_add, BitVec.add_assoc])).2 $$ [He Hsl]
  · iframe He; rw [show s.length + es.length = (s ++ es).length by simp]; iexact Hsl
  obtain ⟨n', hn'⟩ : ∃ n', es.length + n = n' + 1 := ⟨es.length + n - 1, by have := hfx.fx.fits; omega⟩
  rw [hn']
  ihave ⟨⟨%w, Hw⟩, Hsl⟩ := slots_succ.1 $$ Hsl
  rw [ptsN_eq_bytes 8 _ w]
  xstep Hc with Hw writes (bytesOf 8 F3[0]!)
  all_goals vc_side (try rw [q5])
  all_goals vc_side (try rw [BitVec.add_zero])
  all_goals vc_side (try pside)
  ihave Hw := ptsN_of_bytes $$ Hw
  ihave Hv := vstk_push (a := A.a) (vs := ls ++ s) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)))
    (by simp) $$ [Hv Hw]
  · iframe Hv Hw; rw [hq]; iapply objAt_valOk $$ Hq
  xstep Hc
  have hR : VbRS A p fi f3 pc (ls.length + (s ++ [F3[0]!]).length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp (disch := decide) only [hgpr]
    · exact q4
    · rw [q12]; simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
    · exact q13
    · exact q14
    · exact q15
  iapply vb_adv (op := Op.NEW_ARRAY) (n := n') hfx hR (by rw [hgpr]; exact q3)
    (by decide) (by have := hfx.fx.wf.2.1; show pc + 3 ≤ 65535; omega) hrip $$ HX IH
  unfold vbResE vbRes
  rw [show opSize Op.NEW_ARRAY = 3 from rfl, ← List.append_assoc]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil] at hsm hm hd1 ⊢
    refine ⟨hls, by rw [hnext]; congr 1; omega, by omega, by omega⟩
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

end SafeJIT.X86.Sep
