/-
The interpreter's binary operators (`0x405590`, ops 8..26): load the operands, then dispatch on
their tags to the int fast path or a call of `rt_binop`.
-/
import SafeJIT.X86.Sep.InterpBinD
import SafeJIT.Sep.Model.InterpBin

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

private theorem vb_effect_bin {m : FnCode} {pc : Nat} (h1 : 8 ≤ m.byte pc) (h2 : m.byte pc ≤ 26) :
    m.effect pc = (2, 1) := by
  unfold FnCode.effect
  simp only [Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL,
    Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY,
    Op.GET_ELEM, Op.SET_ELEM]
  repeat rw [if_neg (by omega)]
  rw [if_pos (by omega)]

private theorem vb_opSize_bin {c : Nat} (h1 : 8 ≤ c) (h2 : c ≤ 32) : opSize c = 1 := by
  unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds rt_binop_spec.Stmt]

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem vb_binop {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {op : Nat} (hop' : 8 ≤ op ∧ op ≤ 26) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ vbH HG0 E Φ A p fi op := by
  iintro #HX #IH
  have hW2 : boWx A.nj + 16 ≤ vcW A.nj A.d := by unfold vcW vcR; omega
  have hE : vbEntry op = 0x405590#64 := by
    unfold vbEntry; rw [if_pos (by omega), vbJt]
    have : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨
      op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨
      op = 26 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (subst h; rfl)
  unfold vbH
  iintro %HG1 %f %pc %ls %st %n %⟨hrs, hop, h3, h5, h0, hrip⟩ Hs
  rw [hE] at hrip
  have he : fi.fc.effect pc = (2, 1) := vb_effect_bin (by omega) (by omega)
  have hsz : opSize op = 1 := vb_opSize_bin (by omega) (by omega)
  unfold vbResE vbRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  have hfb : pc < fi.fc.len := hpc
  have hw := wf_at hfx.fx.wf hd
  have hpop := hw.2.2.1
  have hnext := hw.2.2.2.2.2.2.2.2.2.2.1 (by
    rw [hop]; simp only [Op.JMP, Op.RETURN]; omega)
  simp only [he, hop, hsz] at hpop hnext
  have hlen := hw.2.1
  simp only [hop, hsz] at hlen
  have hlen' : fi.fc.len ≤ 65535 := hfx.fx.wf.2.1
  obtain ⟨hcfg, h4, h12, h13, h14, h15⟩ := hrs
  ihave #HC := vbCx_C $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  obtain ⟨st, va, vb, rfl⟩ := pop2 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h12 hm hsm hpop hnext hd
  rw [show ls ++ (st ++ [va, vb]) = (ls ++ st ++ [va]) ++ [vb] by simp]
  ihave ⟨Hv, Hxb, #Hokb⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
    (by simp [Nat.add_assoc]) $$ Hv
  ihave ⟨Hv, Hxa, #Hoka⟩ := vstk_pop (HG := HG1) (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  ihave ⟨#Ho, Hf, H104, H96, Hk, Hr, HW, HJ, Hfc⟩ :=
    vbFr_call (HG := HG1) (HG0 := HG0) (E := E) (Φ := Φ) (k := boWx A.nj) hfx hW2 $$ Hfr
  ihave ⟨⟨%w104, H104⟩, -⟩ := slots_succ.1 $$ H104
  rw [ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) va,
    ptsN_eq_bytes 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) vb,
    ptsN_eq_bytes 8 (A.S - 104) w104]
  generalize hG : f .GPR = Gr at *
  have e1 : Gr[12]! + 18446744073709551600#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [h12]; bv_omega
  have e2 : Gr[12]! + 18446744073709551608#64 = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) := by
    rw [h12]; bv_omega
  xstep Hc with Hxa (v := va)
  all_goals vc_side (try rw [e1])
  all_goals vc_side (try pside)
  xstep Hc with Hxb (v := vb)
  all_goals vc_side (try rw [e2])
  all_goals vc_side (try pside)
  xstep Hc
  have g4 : (f .GPR)[4]! + 16#64 = A.S - 104 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have g1 : (f .GPR)[1]! = A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e2]
  have gs : ∀ i : Nat, i ≠ 1 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
    intro i h1 h6 h7; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have m7 : (f .GPR)[7]! = va := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have m6 : (f .GPR)[6]! = vb := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hgpr
  generalize hF : f .GPR = F at *
  xstep Hc with H104 writes (bytesOf 8 (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))))
  all_goals vc_side (try rw [g4])
  all_goals vc_side (try rw [g1])
  all_goals vc_side (try pside)
  simp only [bytesAt, ← ptsN_eq_bytes]
  have hR : VbBR A p fi f pc op (ls.length + st.length) := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr]
    · rw [gs 3 (by decide) (by decide) (by decide), h3]
    · rw [gs 4 (by decide) (by decide) (by decide), h4]
    · rw [gs 5 (by decide) (by decide) (by decide), h5]
    · rw [gs 12 (by decide) (by decide) (by decide), h12]; congr 2
    · rw [gs 13 (by decide) (by decide) (by decide), h13]
    · rw [gs 14 (by decide) (by decide) (by decide), h14]
    · rw [gs 15 (by decide) (by decide) (by decide), h15]
  have hP : VbBP A fi pc op ls st n := by
    refine ⟨hls, ?_, by omega, by omega, by omega, hfb, by omega, hsz⟩
    rw [hnext]; omega
  have VP := vb_btag (HG0 := HG0) (E := E) (Φ := Φ) (HG1 := HG1) hfx hR hP
    (by rw [hgpr, gs 0 (by decide) (by decide) (by decide), h0]) hop'.1 hop'.2 hrip
  rw [hgpr, m7, m6] at VP
  ihave Ha := slots_of_ptsN $$ Hxa
  ihave Hsl := slots_mv (b := A.a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) + 8)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega) $$ Hsl
  ihave Hsl := slots_succ.2 $$ [Hxb Hsl]
  · iframe Hsl; iexists vb; iexact Hxb
  iapply VP $$ HX IH Hoka Hokb Hv Ha Hsl
  unfold vbBF
  iframe Ho Hf H104 H96 Hk Hr HW HJ Hfc

end SafeJIT.X86.Sep
