import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjGF
import SafeJITX86.Jit.XJcFin

/-! # `xji_case` for `SET_PROP`: the model

`genSetProp` cut at the points where the binary's code is split into segments, the segments'
models, and the reads and writes of the abstract slot types. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- `loadStack RDI ko; LI RSI ic; loadStack RDX kv; genIcCheck RDI RSI`. -/
def xo10SpA (pc : Nat) (d : Int) : JM (List Nat) := do
  loadStack RDI (d - 2)
  LI RSI (icAddr (← read) pc)
  loadStack RDX (d - 1)
  genIcCheck RDI RSI

/-- `LOAD32 RCX RSI IC_SLOT; LOAD T1 T0 OB_SLOTS; shl rcx, (3)` without the immediate. -/
def xo10SpB : JM Unit := do
  LOAD32 RCX RSI IC_SLOT
  LOAD T1 T0 OB_SLOTS
  emit 0 1 0xc1 SH_SHL false RCX 0

/-- `add T1, rcx; mov [T1], rdx; mov rcx, [rsi + IC_NEXT]; test rcx, rcx; je`. -/
def xo10SpC : JM Nat := do
  ALU ALU_ADD 1 T1 RCX
  STORE T1 0 RDX
  LOAD RCX RSI IC_NEXT
  TEST 1 RCX RCX
  branchFwd (some CC_E)

/-- `mov [T0 + OB_SHAPE], rcx; patch same`. -/
def xo10SpD (same : Nat) : JM Unit := do
  STORE T0 OB_SHAPE RCX
  patchHere same

/-- `mov rax, rdx; jmp`. -/
def xo10SpE : JM Nat := do
  MOV RAX RDX
  jumpFwd

/-- `call [r13 + H_SET_PROP*8]; patch done; storeStack RAX ko t`. -/
def xo10SpF (ko : Int) (t done : Nat) : JM Unit := do
  callHelper H_SET_PROP
  patchHere done
  storeStack RAX ko t

theorem xjo10_gen44 (pc : Nat) (d : Int) (i : JIn) (s : JS) (h : i.fc.byte pc = 44) :
    jexec (genObjOp pc d) i s =
      let rA := jexec (xo10SpA pc d) i s
      let sB := (jexec xo10SpB i rA.2).2
      let rC := jexec xo10SpC i { sB with buf := sB.buf ++ [3] }
      let sD := (jexec (xo10SpD rC.1) i rC.2).2
      let rE := jexec xo10SpE i sD
      jexec (xo10SpF (d - 2) (s.stype.getD (d - 1).toNat 0) rE.1) i (jexec (patchAll rA.1) i rE.2).2 := by
  simp only [genObjOp, genSetProp, xo10SpA, xo10SpB, xo10SpC, xo10SpD, xo10SpE, xo10SpF, SHIFTI,
    stypeAt, jexec_bind, jexec_read, jexec_get, h, Sep.Op.NEW_OBJECT, Sep.Op.GET_PROP, bind_assoc,
    jexec_pure, jexec_put8, ↓reduceIte, if_true, show (44 : Nat) ≠ 42 by decide,
    show (44 : Nat) ≠ 43 by decide]
  rfl

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- A stack cell split into its low byte and the rest. -/
theorem xjo10_cell17 {a : Addr} {w : BitVec 64} :
    bytesAt a rwPerm (bytesOf 8 w) ⊢ (∃ v : BitVec (8 * 1), bytesAt a rwPerm (bytesOf 1 v)) ∗ anyBytes (a + 1#64) 7 := by
  iintro H
  have e := (List.take_append_drop 1 (bytesOf 8 w)).symm
  rw [e]
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ a).1 $$ H
  have h1 : (List.take 1 (bytesOf 8 w)).length = 1 := by simp [bytesOf_length]
  rw [h1]
  obtain ⟨v, hv⟩ := bytesOf_surj (n := 1) h1
  isplitl [H1]
  · iexists v; rw [hv]; iexact H1
  · unfold anyBytes
    iexists List.drop 1 (bytesOf 8 w); isplitr; · ipureintro; rw [List.length_drop, bytesOf_length]
    iexact H2

theorem xjo10_uncell17 {a : Addr} {v : BitVec (8 * 1)} :
    ⊢ bytesAt a rwPerm (bytesOf 1 v) -∗ anyBytes (a + 1#64) 7 -∗ slots a 1 := by
  iintro H1 H2
  unfold anyBytes
  icases H2 with ⟨%cs, %h2, H2⟩
  have h1 : (bytesOf 1 v).length = 1 := bytesOf_length _ _
  ihave H := (bytesQ_append (bytesOf 1 v) cs a).2 $$ [H1 H2]
  · rw [h1]; iframe
  iapply bytes_slots 1 a (bytesOf 1 v ++ cs) (by simp [h1, h2]) $$ H

variable [HG : HeapGS]

/-- Reading the abstract type of slot `k`. -/
theorem xjo10_styR {j pmp : Addr} {s : Jit.JS} {k : Nat} (hk : k < s.stype.length) :
    xjSt j pmp s ⊢ ∃ ps : Addr, bytesAt (j + 320#64) rwPerm (bytesOf 8 ps) ∗
      bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 (BitVec.ofNat 8 (s.stype.getD k 0) : BitVec (8 * 1))) ∗
      (bytesAt (j + 320#64) rwPerm (bytesOf 8 ps) -∗
        bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 (BitVec.ofNat 8 (s.stype.getD k 0) : BitVec (8 * 1))) -∗
        xjSt j pmp s) := by
  iintro HS
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ k ps (by simp; omega) $$ Ms
  have ev : ((s.stype.map (BitVec.ofNat 8))[k]! : BitVec (8 * 1)) = BitVec.ofNat 8 (s.stype.getD k 0) := by
    simp [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, hk]
  rw [ev, ptsN_eq_bytes 8 (j + 320#64) ps]
  iexists ps
  iframe Pps Bk
  iintro Pps Bk
  ihave Ms := Kb $$ %_ Bk
  have es : (s.stype.map (BitVec.ofNat 8)).set k (BitVec.ofNat 8 (s.stype.getD k 0) : BitVec (8 * 1)) =
      s.stype.map (BitVec.ofNat 8) := by
    apply List.ext_getElem (by simp); intro n h1 h2
    simp only [List.getElem_set, List.getElem_map, List.getD_eq_getElem?_getD]
    split <;> simp_all
  rw [es]
  ihave Pps := ptsN_of_bytes $$ Pps
  have e0 : ({ s with stype := s.stype, ssrc := s.ssrc, ltype := s.ltype } : Jit.JS) = s := rfl
  rw [← e0]
  iapply Hback
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv
  iframe Pps Ppq Ppl Mq Ml
  iframe Ms1 Ms2 Ms
  ipureintro; exact hms

theorem xjo10_tyinvT {st : List Nat} {ss : List Int} {lt : List Nat} {k t : Nat} (ht : t < 256)
    (h : xjTyInv st ss lt) : xjTyInv (st.set k t) (ss.set k (-1)) lt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [h1], by simpa using h2, h3, h4, ?_, h6, ?_⟩
  · intro t' ht'
    rcases List.mem_or_eq_of_mem_set ht' with ht' | rfl
    · exact h5 t' ht'
    · exact ht
  · intro t ht
    rcases List.mem_or_eq_of_mem_set ht with ht | rfl
    · exact h7 t ht
    · omega

/-- `store_stack`'s update of the abstract types with type `t`: the cells `stype[k]` and `ssrc[k]`. -/
theorem xjo10_sstT {j pmp : Addr} {s : Jit.JS} {k t : Nat} (hk : k < s.stype.length) (ht : t < 256) :
    xjSt j pmp s ⊢ ∃ ps pq : Addr, bytesAt (j + 320#64) rwPerm (bytesOf 8 ps) ∗
      bytesAt (j + 328#64) rwPerm (bytesOf 8 pq) ∗
      (∃ v : BitVec (8 * 1), bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 v)) ∗
      (∃ w : BitVec 32, bytesAt (pq + BitVec.ofNat 64 (4 * k)) rwPerm (bytesOf 4 w)) ∗
      (bytesAt (j + 320#64) rwPerm (bytesOf 8 ps) -∗ bytesAt (j + 328#64) rwPerm (bytesOf 8 pq) -∗
        bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 (BitVec.ofNat 8 t : BitVec (8 * 1))) -∗
        bytesAt (pq + BitVec.ofNat 64 (4 * k)) rwPerm (bytesOf 4 (BitVec.ofInt 32 (-1))) -∗
        xjSt j pmp { s with stype := s.stype.set k t, ssrc := s.ssrc.set k (-1) }) := by
  iintro HS
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  have hinv' := xjo10_tyinvT (k := k) ht hinv
  obtain ⟨hTsl, -⟩ := hinv
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ k ps (by simp; omega) $$ Ms
  ihave ⟨Wk, Kw⟩ := xgi_word_at _ k pq (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 8 (j + 320#64) ps, ptsN_eq_bytes 8 (j + 328#64) pq]
  iexists ps, pq
  iframe Pps Ppq
  isplitl [Bk]
  · iexists _; iexact Bk
  isplitl [Wk]
  · iexists _; iexact Wk
  iintro Pps Ppq Bk Wk
  ihave Ms := Kb $$ %_ Bk
  ihave Mq := Kw $$ %_ Wk
  iapply Hback
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv'
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  iframe Pps Ppq Ppl Ml
  have e1 : (s.stype.map (BitVec.ofNat 8)).set k (BitVec.ofNat 8 t : BitVec (8 * 1)) = (s.stype.set k t).map (BitVec.ofNat 8) := by
    rw [List.map_set]
  have e2 : (s.ssrc.map (BitVec.ofInt 32)).set k (BitVec.ofInt 32 (-1)) = (s.ssrc.set k (-1)).map (BitVec.ofInt 32) := by
    rw [List.map_set]
  rw [e1, e2, List.length_set, List.length_set]
  isplitl [Ms1 Ms2 Ms]
  · iframe Ms1 Ms2
    isplitr
    · ipureintro; simpa using hms
    iexact Ms
  · iframe Mq1 Mq2
    isplitr
    · ipureintro; refine ⟨hmq.1, hmq.2.1, by simpa using hmq.2.2.1, ?_⟩; rw [xjo10_i32_len]; simp
    iexact Mq

end SafeJIT.X86.Sep
