/-
The interpreter's `CALL` instruction (`0x4057c0`): a nested `vm_call`.
-/
import SafeJIT.X86.Sep.InterpFrame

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

section
variable [HG : HeapGS]

/-- The frame's resources for a nested `vm_call` with `k` words of callee stack: the lower
roots, the function, the callee's stack, the return address's slot and the world, given
back in any later epoch `HG'`. -/
theorem vbFr_vc {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {k : Nat} (hk : k + 16 ≤ vcW A.nj A.d) :
    vbFr (HG := HG) HG0 E Φ A p fi ⊢ epT HG0 HG A.rs ∗ vstk (HG := HG) A.B A.rs ∗
      □ ([∗list] v ∈ fi.consts, valOk (HG := HG) v) ∗
      slots (A.S - 128 - BitVec.ofNat 64 (8 * k)) k ∗ slots (A.S - 128) 1 ∗
      vmWorld (HG := HG) A.nj (A.d + 1) ∗
      (∀ HG' : HeapGS, epT HG0 HG' A.rs -∗ vstk (HG := HG') A.B A.rs -∗
        □ objAt (HG := HG') p (.fn fi) -∗ □ ([∗list] v ∈ fi.consts, valOk (HG := HG') v) -∗
        slots (A.S - 128 - BitVec.ofNat 64 (8 * k)) k -∗ slots (A.S - 128) 1 -∗
        vmWorld (HG := HG') A.nj (A.d + 1) -∗ vbFr (HG := HG') HG0 E Φ A p fi) := by
  have hsl := hfx.sl
  iintro Hfr
  unfold vbFr
  icases Hfr with ⟨Ht, Hrs, #Ho, #Hcs, Ha, Hf, H68, Hp, H50, H48, Hsv, Hst, Hw, Hra, K⟩
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k := vcW A.nj A.d - 15) (k' := (vcW A.nj A.d - 16 - k) + (k + 1)) rfl (by omega) $$ Hst
  ihave ⟨Hlo, Hst⟩ := (slots_split (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 128 - BitVec.ofNat 64 (8 * k)) (vcW A.nj A.d - 16 - k) (k + 1) (by bv_omega)).1 $$ Hst
  ihave ⟨Hk, Hr⟩ := (slots_split (a := A.S - 128 - BitVec.ofNat 64 (8 * k)) (b := A.S - 128) k 1
    (by bv_omega)).1 $$ Hst
  iframe Ht Hrs Hcs Hk Hr Hw
  iintro %HG' Ht Hrs #Ho' #Hcs' Hk Hr Hw
  ihave Hst := slots_cat (a := A.S - 128 - BitVec.ofNat 64 (8 * k)) (b := A.S - 128) k 1
    (by bv_omega) $$ Hk Hr
  ihave Hst := slots_cat (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (b := A.S - 128 - BitVec.ofNat 64 (8 * k)) (vcW A.nj A.d - 16 - k) (k + 1) (by bv_omega) $$ Hlo Hst
  ihave Hst := slots_mvk (a := A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d))
    (k := (vcW A.nj A.d - 16 - k) + (k + 1)) (k' := vcW A.nj A.d - 15) rfl (by omega) $$ Hst
  iframe Ho' Hcs'
  iframe

end

omit G J in
theorem vb_call_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 36) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 2 ∧ fc.byte (pc + 1) + 1 ≤ k ∧
      fc.depthAt (pc + 2) = ((k - (fc.byte (pc + 1) + 1) + 1 : Nat) : Int) ∧
      k - (fc.byte (pc + 1) + 1) + 1 ≤ fc.maxStack ∧ pc + 2 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, -, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega

set_option maxHeartbeats 16000000 in
/-- The interpreter's `CALL` instruction (`0x4057c0`). -/
theorem vb_call {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi Op.CALL := by
  iintro #HX #IH
  unfold vbH
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, h0, hrip⟩ Hs
  replace hrip : f .RIP = 0x4057c0#64 := by rw [hrip]; rfl
  unfold vbResE vbRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨hsz, hk, hnext, hd1, hlen⟩ := vb_call_wf hop (wf_at hfx.fx.wf hd)
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  obtain ⟨s, c, args, rfl, has⟩ : ∃ s c args, st = s ++ c :: args ∧ args.length = fi.fc.byte (pc + 1) :=
    ⟨st.take (st.length - (fi.fc.byte (pc + 1) + 1)), st[st.length - (fi.fc.byte (pc + 1) + 1)]'(by omega),
      st.drop (st.length - fi.fc.byte (pc + 1)),
      by
        conv => lhs; rw [← List.take_append_drop (st.length - (fi.fc.byte (pc + 1) + 1)) st]
        congr 1
        rw [show st.length - fi.fc.byte (pc + 1) = (st.length - (fi.fc.byte (pc + 1) + 1)) + 1 by omega,
          List.drop_eq_getElem_cons],
      by simp; omega⟩
  simp only [List.length_append, List.length_cons] at h12 hd hm hsm hnext hd1 hk
  have hb8 : fi.fc.byte (pc + 1) < 256 := by
    unfold FnCode.byte; exact (fi.fc.code.getD (pc + 1) 0).isLt
  have hal := hfx.fx.al
  have htop := hfx.fx.top
  have hE := hfx.fx.E47
  ihave #HC := vbCx_C $$ HX
  ihave #HΦ := vbCx_Φ $$ HX
  ihave #HRo := vbCx_Ro $$ HX
  ihave #HV := vbCx_V $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave ⟨#Ho, Hfr⟩ := vbFr_obj (HG := HG1) $$ Hfr
  ihave #Hb1 := code_cell (HG := HG1) (i := pc + 1) (by omega) $$ Ho
  ihave #Hb1 := cell_ptsN1 $$ Hb1
  rw [ptsN_eq_bytes 1]
  rw [← List.append_assoc]
  ihave ⟨Hv, Hca⟩ := (vstk_split (HG := HG1) (ls ++ s) (c :: args)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + s.length))) (by simp)).1 $$ Hv
  simp only [vstk]
  icases Hca with ⟨Hcl, #Hcv, Has⟩
  have hW : vcW A.nj (A.d + 1) + 16 ≤ vcW A.nj A.d := by have := hfx.d; unfold vcW vcL vcF jeW; omega
  ihave ⟨Ht0, HL, #Hcs, Hst, H128, Hw, Hfc⟩ :=
    vbFr_vc (HG := HG1) (HG0 := HG0) (E := E) (Φ := Φ) hfx hW $$ Hfr
  ihave ⟨⟨%w8, H128⟩, -⟩ := slots_succ.1 $$ H128
  rw [ptsN_eq_bytes 8 (A.S - 128) w8, ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + s.length))) c]
  generalize hG : f .GPR = Gr at *
  have ec : Gr[14]! + Gr[5]! + 1#64 = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [h14, h5]; bv_omega
  xstep Hc with Hb1 (v := fi.fc.code.getD (pc + 1) 0)
  all_goals vc_side (try rw [ec])
  all_goals vc_side (try pside)
  have hbn : (fi.fc.code.getD (pc + 1) 0).toNat = args.length := has.symm
  generalize fi.fc.code.getD (pc + 1) 0 = bb at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have eS : BitVec.setWidth 64 bb <<< (3#8 &&& 63#8) = BitVec.ofNat 64 (8 * args.length) := by
    have key : ∀ x : BitVec 8, BitVec.setWidth 64 x <<< (3#8 &&& 63#8) = BitVec.setWidth 64 x * 8#64 := by
      intro x; bv_decide
    rw [key]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, hbn]; simp; omega
  have eP : Gr[12]! - BitVec.setWidth 64 bb <<< (3#8 &&& 63#8) =
      A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) + 8 := by
    rw [eS, h12]; bv_omega
  have r5 : (f .GPR)[5]! = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) + 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, eP]
  have r2 : (f .GPR)[2]! = BitVec.ofNat 64 args.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    apply BitVec.eq_of_toNat_eq; simp [hbn]
  have g025 : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h2 h5; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF : f .GPR = F at *
  have eC : F[5]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) := by
    rw [r5]; bv_omega
  xstep Hc with Hcl (v := c)
  all_goals vc_side (try rw [eC])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ r : BitVec 64, r = 0x4057e2#64 := ⟨_, rfl⟩
  have hs8 : F[4]! - 8 = A.S - 128 := by
    rw [g025 4 (by decide) (by decide) (by decide), h4]; bv_omega
  xstep Hc with H128 writes (bytesOf 8 ra1)
  all_goals vc_side (try rw [hs8])
  all_goals vc_side (try (subst hra1; pside))
  all_goals vc_side (try pside)
  have q7 : (f .GPR)[7]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q6 : (f .GPR)[6]! = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) + 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, r5]
  have q4 : (f .GPR)[4]! = A.S - 128 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 args.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r2]
  have qs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = (if i = 5 ∨ i = 12 then
      A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) + 8 else Gr[i]!) := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, r5, g025] <;> rfl
  have hBa : A.B.toNat + 8 * A.rs.length = A.a.toNat := hfx.blo
  rw [← ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + s.length))) c]
  simp only [bytesAt]
  rw [bytesOf_qword]
  unfold VC VCAt
  iapply HV $$ %HG1 %E %Φ %ra1 %(DFrac.own 1) %rwPerm %f %A.nj %(A.d + 1) %n %A.pm %A.Ee %A.ob %args
    %(A.rs ++ (ls ++ s ++ [c])) %A.B [] HC HΦ HRo [] [HL Hv Hcl] [Has] [Hsl] [Hst] [Hw] [H128]
  · ipureintro
    have hsl := hfx.sl
    have hal' := hfx.al
    refine ⟨⟨hcfg, ?_, ?_, hfx.nj, by have := hfx.d; omega, q2, by omega, ?_, ?_, hfx.bal, ?_, ?_⟩,
      by rw [hrip]; try rfl, rfl⟩
    · rw [q4]; bv_omega
    · rw [q4]; bv_omega
    · rw [q6]; bv_omega
    · rw [q6]; bv_omega
    · rw [q6]; simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
    · have := hfx.bsz; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · rw [q7]; iexact Hcv
  · iapply (vstk_roots (HG := HG1) A.rs (ls ++ s ++ [c]) (a := A.a) hBa).1
    iframe HL
    iapply vstk_push (HG := HG1) (a := A.a) (vs := ls ++ s)
      (b := A.a + BitVec.ofNat 64 (8 * (ls.length + s.length))) (by simp) $$ [Hv Hcl]
    iframe Hv Hcl; iexact Hcv
  · rw [q6]; iexact Has
  · rw [q6]; iapply slots_mv ?_ $$ Hsl
    simp only [List.length_append, List.length_cons]; bv_omega
  · rw [q4]; iexact Hst
  · iexact Hw
  · rw [q4]; iexact H128
  rw [q4, q6]
  iintro %f' %hx HQ Hr
  unfold vcQ
  icases HQ with ⟨%HG', #T, #Hr0, HL, Hsl, Hst, Hw⟩
  ihave H128 := (show bytesQ (A.S - 128) (.own 1) rwPerm (qword ra1) ⊢ slots (A.S - 128) 1 by
    rw [← bytesOf_qword]; iintro H; ihave H := ptsN_of_bytes $$ H; iapply slots_of_ptsN $$ H) $$ Hr
  ihave ⟨HL, Hv⟩ := (vstk_roots (HG := HG') A.rs (ls ++ s ++ [c]) (a := A.a) hBa).2 $$ HL
  ihave ⟨Hv, Hcl, -⟩ := vstk_pop (HG := HG') (a := A.a) (vs := ls ++ s)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + s.length))) (by simp) $$ Hv
  ihave #T1 := epT_mono (HG := HG1) (HG' := HG') (R := A.rs) (R' := A.rs ++ (ls ++ s ++ [c]))
    (fun v h => List.mem_append_left _ h) $$ T
  ihave #T0 := epT_trans (HG := HG0) (HG' := HG1) (HG'' := HG') (R := A.rs) $$ Ht0 T1
  ihave #Ho' := epT_fn (HG := HG1) (HG' := HG') $$ T Ho
  ihave #Hcs' := epT_consts (HG := HG1) (HG' := HG') $$ T Ho Hcs
  ihave Hfr := Hfc $$ %HG' T0 HL Ho' Hcs' Hst H128 Hw
  obtain ⟨hcfg', hrip', h4', hk'⟩ := hx
  rw [hra1] at hrip'
  have k5 : (f' .GPR)[5]! = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) + 8 := by
    rw [hk' 5 (by decide), qs 5 (by decide)]; simp
  have k12 : (f' .GPR)[12]! = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) + 8 := by
    rw [hk' 12 (by decide), qs 12 (by decide)]; simp
  have k3 : (f' .GPR)[3]! = BitVec.ofNat 64 Op.CALL := by
    rw [hk' 3 (by decide), qs 3 (by decide)]; simpa using h3
  have k13 : (f' .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hk' 13 (by decide), qs 13 (by decide)]; simpa using h13
  have k14 : (f' .GPR)[14]! = fi.codeP := by
    rw [hk' 14 (by decide), qs 14 (by decide)]; simpa using h14
  have k15 : (f' .GPR)[15]! = p := by
    rw [hk' 15 (by decide), qs 15 (by decide)]; simpa using h15
  have k4 : (f' .GPR)[4]! = A.S - 120 := by rw [h4']; bv_omega
  clear hk' qs hgpr
  generalize hR0 : (f' .GPR)[0]! = r at *
  generalize hF' : f' .GPR = F' at *
  rw [ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + s.length))) c]
  have eW : F'[5]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + s.length)) := by
    rw [k5]; bv_omega
  xstep Hc with Hcl writes (bytesOf 8 r)
  all_goals vc_side (try rw [eW])
  all_goals vc_side (try rw [hR0])
  all_goals vc_side (try pside)
  xstep Hc
  simp only [bytesAt, ← ptsN_eq_bytes]
  ihave Hv := vstk_push (HG := HG') (a := A.a) (vs := ls ++ s)
    (b := A.a + BitVec.ofNat 64 (8 * (ls.length + s.length))) (by simp) $$ [Hv Hcl]
  · iframe Hv Hcl; iexact Hr0
  have hR : VbRS A p fi f pc (ls.length + (s ++ [r]).length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr]
    · exact k4
    · rw [k12]; simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
    · exact k13
    · exact k14
    · exact k15
  iapply vb_adv (HG1 := HG') (op := Op.CALL) (n := args.length + n) hfx hR (by rw [hgpr]; exact k3)
    (by decide) (by have := hfx.fx.wf.2.1; show pc + 2 ≤ 65535; omega) hrip $$ HX IH
  unfold vbResE vbRes
  rw [show opSize Op.CALL = 2 from rfl]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    refine ⟨hls, ?_, by omega, by omega⟩
    rw [hnext]; congr 1; omega
  rw [show ls ++ (s ++ [r]) = ls ++ s ++ [r] by simp]
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

end SafeJIT.X86.Sep
