import SafeJIT.RV.Jit.GObj
import SafeJIT.RV.Jit.GGetL
import SafeJIT.RV.Jit.GSetLMain
import SafeJIT.RV.Jit.GGen
import SafeJIT.RV.Jit.GCond
import SafeJIT.RV.Jit.GLen
import SafeJIT.RV.Jit.GElem
import SafeJIT.RV.Jit.GSetElem
import SafeJIT.RV.Jit.GConst

/-! `gen_insn`: the code of one instruction, a jump-table dispatch on the opcode. -/

set_option linter.unusedSimpArgs false

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ### The model, per opcode -/

section
variable {pc : Nat} {d : Int} {i : JIn} {s : JS}

theorem gi_const : exec (genInsn pc 0 d) i s = (0, (exec (genConst (i.consts.getD (i.fc.u16 (pc + 1)) 0) d) i s).2) := by
  simp +decide [genInsn, genConst, constTy, exec_bind, exec_read, exec_map, -exec_put]
  try (split <;> rfl)

theorem gi_pop : exec (genInsn pc 1 d) i s = (0, s) := by
  simp +decide [genInsn, exec_bind, exec_read, exec_map]

theorem gi_dup : exec (genInsn pc 2 d) i s = (0, (exec (genDup d) i s).2) := by
  simp +decide [genInsn, genDup, dupStep, exec_bind, exec_read, exec_map, -exec_put]

theorem gi_dup2 : exec (genInsn pc 3 d) i s = (0, (exec (genDup2 d) i s).2) := by
  simp +decide [genInsn, genDup2, dupStep, exec_bind, exec_read, exec_map, -exec_put]

theorem gi_getl : exec (genInsn pc 4 d) i s = (0, (exec (genGetLocal (i.fc.u16 (pc + 1)) d) i s).2) := by
  simp +decide [genInsn, genGetLocal, exec_bind, exec_read, exec_map, -exec_put]
  try (split <;> rfl)

theorem gi_setl : exec (genInsn pc 5 d) i s = (0, (exec (genSetLocal (i.fc.u16 (pc + 1)) d) i s).2) := by
  simp +decide [genInsn, genSetLocal, exec_bind, exec_read, exec_map, -exec_put]
  split <;> rfl

theorem gi_getg : exec (genInsn pc 6 d) i s = (0, (exec (genGetGlobal (i.fc.u16 (pc + 1)) d) i s).2) := by
  simp +decide [genInsn, genGetGlobal, exec_bind, exec_read, exec_map, -exec_put]

theorem gi_setg : exec (genInsn pc 7 d) i s = (0, (exec (genSetGlobal (i.fc.u16 (pc + 1)) d) i s).2) := by
  simp +decide [genInsn, genSetGlobal, exec_bind, exec_read, exec_map, -exec_put]

theorem gi_call : exec (genInsn pc 36 d) i s = (0, (exec (genCall (i.fc.byte (pc + 1)) d) i s).2) := by
  simp +decide [genInsn, genCall, exec_bind, exec_read, exec_map, -exec_put]

theorem gi_ret : exec (genInsn pc 37 d) i s = (0, (exec (genReturn d) i s).2) := by
  simp +decide [genInsn, genReturn, exec_bind, exec_read, exec_map, -exec_put]

theorem gi_newarr : exec (genInsn pc 38 d) i s = (0, (exec (genNewArray (i.fc.u16 (pc + 1)) d) i s).2) := by
  simp +decide [genInsn, genNewArray, exec_bind, exec_read, exec_map, -exec_put]

theorem gi_setelem (hfb : fbAt i pc ≠ 0) : exec (genInsn pc 40 d) i s = (0, (exec (genSetElem pc d) i s).2) := by
  simp_all +decide [genInsn, exec_bind, exec_read, exec_map]

theorem gi_nofb {op : Nat} (hcf : collectsFeedback op = true) (hfb : fbAt i pc = 0) :
    exec (genInsn pc op d) i s = (0, (exec (deoptIf BEQ ZERO ZERO) i s).2) := by
  simp [genInsn, exec_bind, exec_read, exec_map, hcf, hfb]

theorem gi_jmp : exec (genInsn pc 33 d) i s = (0, (exec (jumpToPc (i.fc.u16 (pc + 1))) i s).2) := by
  simp +decide [genInsn, exec_bind, exec_read, exec_map]

theorem gi_cj {op : Nat} (hop : op = 34 ∨ op = 35) (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc op d) i s = (0, (exec (genCondJump pc op d (i.fc.u16 (pc + 1))) i s).2) := by
  rcases hop with rfl | rfl <;> simp +decide [genInsn, exec_bind, exec_read, exec_map, hfb]

theorem gi_getelem (hfb : fbAt i pc ≠ 0) : exec (genInsn pc 39 d) i s = (0, (exec (genGetElem pc d) i s).2) := by
  simp_all +decide [genInsn, exec_bind, exec_read, exec_map]

theorem gi_len (hfb : fbAt i pc ≠ 0) : exec (genInsn pc 41 d) i s = (0, (exec (genGetLength pc d) i s).2) := by
  simp_all +decide [genInsn, exec_bind, exec_read, exec_map]

theorem gi_obj {op : Nat} (h1 : 42 ≤ op) (h2 : op ≤ 44) :
    exec (genInsn pc op d) i s = (0, (exec (genObjOp pc d) i s).2) := by
  rcases (by omega : op = 42 ∨ op = 43 ∨ op = 44) with rfl | rfl | rfl <;>
    simp +decide [genInsn, exec_bind, exec_read, exec_map]

theorem gi_un {op : Nat} (h1 : 27 ≤ op) (h2 : op ≤ 32) (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc op d) i s = (0, (exec (genUnop pc op d) i s).2) := by
  have h : op = 27 ∨ op = 28 ∨ op = 29 ∨ op = 30 ∨ op = 31 ∨ op = 32 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all +decide [genInsn, exec_bind, exec_read, exec_map]

/-- The fusion test of a binary operator with the following conditional jump. -/
def giFused (i : JIn) (pc op : Nat) : Prop :=
  isCompare op ∧ pc + 1 < i.fc.len ∧ (i.fc.byte (pc + 1) = 34 ∨ i.fc.byte (pc + 1) = 35) ∧
    i.tgts.getD (pc + 1) 0 = 0

theorem gi_binN {op : Nat} (h1 : 8 ≤ op) (h2 : op ≤ 26) (hfb : fbAt i pc ≠ 0) (hn : ¬ giFused i pc op) :
    exec (genInsn pc op d) i s = (0, (exec (genBinop pc op d none) i s).2) := by
  unfold giFused at hn
  have h : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all +decide [genInsn, exec_bind, exec_read, exec_map, opSize, opArgBytes, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE]

theorem gi_binF {op : Nat} (h1 : 8 ≤ op) (h2 : op ≤ 26) (hfb : fbAt i pc ≠ 0) (hu : giFused i pc op) :
    exec (genInsn pc op d) i s =
      (1 + opArgBytes (i.fc.byte (pc + 1)),
        (exec (setPcMap (pc + 1) (-1)) i
          (exec (genBinop pc op d (some (i.fc.byte (pc + 1), i.fc.u16 (pc + 2)))) i s).2).2) := by
  unfold giFused at hu
  have h : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all +decide [genInsn, setPcMap, exec_bind, exec_read, exec_map, opSize, opArgBytes, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE]

end

theorem genBinop_keep' (pc op : Nat) (d : Int) (br : Option (Nat × Nat)) (i : JIn) (s : JS) (hw : FixW s)
    (hg : ∀ g ∈ s.guards, g < s.buf.length) : (exec (genBinop pc op d br) i s).2.pcMap = s.pcMap := by
  have h0 : Pre { snap s s.pcMap.length with G := s.guards } s :=
    ⟨pfx_snap s _ hw, List.prefix_refl _, by simp, hg⟩
  obtain ⟨⟨-, hP, hL, -⟩, -⟩ := triple_exec (genBinop_spec pc op d br _) i s h0
  simp only [snap, List.take_length] at hP hL
  exact (hP.eq_of_length hL.symm).symm

theorem shl2_nat (k : Nat) : BitVec.ofNat 64 k <<< (2#6) = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mul_mod]

theorem u16_bv (m : FnCode) (j : Nat) :
    BitVec.setWidth 64 (m.code.getD (j + 1) 0) <<< 8#6 ||| BitVec.setWidth 64 (m.code.getD j 0) =
      BitVec.ofNat 64 (m.u16 j) := by
  have e : ∀ a b : BitVec 8, BitVec.setWidth 64 b <<< 8#6 ||| BitVec.setWidth 64 a =
      BitVec.setWidth 64 a + BitVec.setWidth 64 b * 256#64 := by intro a b; bv_decide
  rw [e]
  unfold FnCode.u16 FnCode.byte
  apply BitVec.eq_of_toNat_eq
  have := (m.code.getD j 0).isLt; have := (m.code.getD (j + 1) 0).isLt
  simp; omega

/-- `op_operand_bytes` at `40019ad0`. -/
def oabT (k : Nat) : BitVec 32 := BitVec.ofNat 32 (opArgBytes k)

theorem oabT_img : (postText.drop 6864).take (tblB oabT 45).length = tblB oabT 45 := by
  decide +kernel

theorem oabT_sx : ∀ op < 45, BitVec.signExtend 64 (oabT op) = BitVec.ofNat 64 (opArgBytes op) := by
  decide

/-- The jump table of `gen_insn`'s `switch (op)` at `4001a5e0`. -/
def giJT (k : Nat) : BitVec 32 :=
  ([&gen_insn+0x300#32, &gen_insn+0xa8#32, &gen_insn+0x334#32, &gen_insn+0x1e0#32, &gen_insn+0x1f4#32,
    &gen_insn+0x1bc#32, &gen_insn+0x248#32, &gen_insn+0x26c#32] ++ List.replicate 25 &gen_insn+0xdc#32 ++
   [&gen_insn+0x290#32, &gen_insn+0x164#32, &gen_insn+0x164#32, &gen_insn+0x2e8#32, &gen_insn+0x2b0#32,
    &gen_insn+0x2c4#32, &gen_insn+0x218#32, &gen_insn+0x230#32, &gen_insn+0x1a4#32]).getD k 0

theorem giJT_img : (postText.drop 9696).take (tblB giJT 42).length = tblB giJT 42 := by
  decide +kernel

theorem giJT_ar : ∀ op < 42, 8 ≤ op → op ≤ 32 →
    BitVec.signExtend 64 (giJT op) &&& 18446744073709551614#64 = &gen_insn+0xdc#64 := by decide

/-- The mask of `collects_feedback` for `op < 42`. -/
theorem gi_fbm : ∀ op < 42, ((455#64 <<< 33#6) + 18446744073709551360#64) >>>
    BitVec.extractLsb' 0 6 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op))) &&& 1#64 = 0#64 ↔
    collectsFeedback op = false := by
  decide

/-- The result of `gen_insn`: the size of a fused conditional jump. -/
def insnRes (k : Nat) (v : BitVec 64) : Prop := v = BitVec.ofNat 64 k

variable [G : EngineGS] [GDeps]

theorem gRo_tgts {e : GEnv} : gRo e ⊢ ptsN (e.fp + 72#64) .discard rwPerm 8 e.fi.tgtP ∗
    bytesQ e.fi.tgtP .discard rwPerm e.fi.tgts := by
  unfold gRo fnRo
  iintro ⟨⟨-, -, -, -, -, -, -, -, -, Hp, -, -, -, -, Ht, -⟩, -⟩
  iframe Hp Ht

theorem gRo_len {e : GEnv} : gRo e ⊢ ptsN (e.fp + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.len) := by
  unfold gRo fnRo
  iintro ⟨⟨-, -, -, -, -, Hp, -⟩, -⟩
  iexact Hp

theorem gRo_pure {e : GEnv} : gRo e ⊢ ⌜e.fi.tgts.length = e.fi.fc.len ∧ e.fi.consts.length = e.fi.fc.nconsts⌝ := by
  unfold gRo fnRo
  iintro ⟨⟨%h, -⟩, -⟩
  ipureintro; exact ⟨h.2.2.2.1, h.2.2.1⟩

theorem gi_arr_elem {dq : DFrac} {p : Perm} (vs : List (BitVec 64)) (rest : List Byte) (i : Nat) (d : Addr)
    (h : i < vs.length) :
    bytesQ d dq p (wordsBytes vs ++ rest) ⊢ ptsN (d + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] ∗
      (ptsN (d + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] -∗ bytesQ d dq p (wordsBytes vs ++ rest)) := by
  have hl : (wordsBytes (vs.take i)).length = 8 * i := by rw [wordsBytes_length]; simp; omega
  rw [wordsBytes_split vs i h, List.append_assoc, List.append_assoc]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ d).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iframe H2
  iintro H2
  iapply (bytesQ_append _ _ d).2
  iframe H1
  rw [hl]
  iapply (bytesQ_append _ _ _).2
  rw [ptsN_eq_bytes]
  iframe

theorem gRo_const {e : GEnv} {k : Nat} (h : k < e.fi.consts.length) :
    gRo e ⊢ ⌜e.fi.constsP.toNat % 8 = 0⌝ ∗ ptsN (e.fp + 48#64) .discard rwPerm 8 e.fi.constsP ∗
      ptsN (e.fi.constsP + BitVec.ofNat 64 (8 * k)) .discard rwPerm 8 e.fi.consts[k] := by
  unfold gRo fnRo
  iintro ⟨⟨%hwf, -, -, -, -, -, Hp, -, -, -, -, -, Hcs, -⟩, -⟩
  have e := gi_arr_elem (dq := .discard) (p := rwPerm) e.fi.consts [] k e.fi.constsP h
  rw [List.append_nil] at e
  ihave ⟨Hb, -⟩ := e $$ Hcs
  iframe Hp Hb; ipureintro; exact hwf.2.2.2.2.1

set_option hygiene false in
/-- `Clobbers y₀ z rs` from the tracker. -/
macro "rret' " rs:term : tactic => `(tactic| (
  apply clob_close (rs := $rs) hclT
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, _root_.and_true]
  and_intros
  all_goals first
    | exact fun hn => absurd (by decide) hn
    | (intro _; rfacts; done)
    | (intro _; rfacts; bv_omega)))

/-- The registers `gen_insn` may have changed when it reaches its epilogue. -/
abbrev giCl : List Nat := callerSaved ++ [1, 2, 8, 9, 18]

set_option maxHeartbeats 16000000 in
/-- The epilogue of `gen_insn` at `4000f1c0`. -/
theorem gi_epi {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s s' : JS}
    {m : JM Nat} {r : Nat} (hm : exec m e.i s = (r, s')) (hn : 8 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y)
    (hcl : Clobbers y x giCl) (hx2 : x 2 = y 2 - 64#64) (hP : insnRes r (x 10)) :
    ⊢ gP e Φ -∗ slots (y 2 - 64#64) 4 -∗ ptsN (y 2 - 64#64 + 32#64) (.own 1) rwPerm 8 (y 18) -∗
      ptsN (y 2 - 64#64 + 40#64) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 64#64 + 48#64) (.own 1) rwPerm 8 (y 8) -∗
      ptsN (y 2 - 64#64 + 56#64) (.own 1) rwPerm 8 (y 1) -∗
      gW e (n - 8) (y 2 - 64#64) s' -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ insnRes (exec m e.i s).1 (y' 10)⌝ -∗ gW e n (y 2) (exec m e.i s).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨1073806188#64, x, f⟩) {{ Φ }} := by
  rw [hm]
  unfold gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ Hs F4 F5 F6 F7 HW K
  have hclT := hcl
  have hsp0 := hc.sp
  have r2 := hx2
  obtain ⟨v, r10⟩ : ∃ v, x 10 = v := ⟨_, rfl⟩
  rw [r10] at hP
  sl_step Hc with F7
  all_goals try bv_omega
  sl_step Hc with F6
  all_goals try bv_omega
  sl_step Hc with F5
  all_goals try bv_omega
  sl_step Hc with F4
  all_goals try bv_omega
  sl_steps Hc
  sl_regs z hz
  rcarry hz
  sl_step Hc
  rw [r1]
  iapply K $$ %z %⟨by rret, by rw [r10]; exact hP⟩
  iapply (gW_push 8 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl]
  isplitl [Hs F4 F5 F6 F7]
  · ihave ⟨⟨%w0, F0⟩, Hs⟩ := slots_succ.1 $$ Hs
    ihave ⟨⟨%w1, F1⟩, Hs⟩ := slots_succ.1 $$ Hs
    ihave ⟨⟨%w2, F2⟩, Hs⟩ := slots_succ.1 $$ Hs
    ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hs
    iapply slots8_close
    iframe F0
    isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
    isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
    isplitl [F3]; · iapply ptsN_mv (by bv_omega) $$ F3
    isplitl [F4]; · iapply ptsN_mv (by bv_omega) $$ F4
    isplitl [F5]; · iapply ptsN_mv (by bv_omega) $$ F5
    isplitl [F6]; · iapply ptsN_mv (by bv_omega) $$ F6
    iapply ptsN_mv (by bv_omega) $$ F7
  · iexact HW

set_option hygiene false in
macro "gi_eff" : tactic => `(tactic| simp [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
  Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
  Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH])

set_option hygiene false in
macro "gi_hw" : tactic => `(tactic| (
  ihave HW : gW e (n - 8) (y 2 - 64#64) s $$ [Hs Hos HS He HA HJC HF HX HM HD HB]
  · unfold gW gR; iframe Hs Hos HS He HA HJC HF HX HM HD HB; ipureintro; exact hTL
  ihave Hs4 : slots (y 2 - 64#64) 4 $$ [F0 F1 F2 F3]
  · iapply slots4_close'; iframe F0 F1 F2 F3))

set_option hygiene false in
macro "gi_leaf " w:term ", " L:term : tactic => `(tactic| (
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hch := $w
  unfold GSpec gP at hch
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts <;> bv_omega) rfl $$ HW
  iintro %yh %⟨hcl, -⟩ HW
  rcarry hcl
  clear hch
  sl_steps Hc
  sl_step Hc
  sl_regs zr hzr
  rcarry hzr
  ihave HW := gW_congr (sp' := y 2 - 64#64) (by bv_omega) rfl $$ HW
  have hcl2 : Clobbers y zr giCl := by rret' giCl
  have hx2 : zr 2 = y 2 - 64#64 := by rfacts <;> bv_omega
  have hx10 : insnRes 0 (zr 10) := by rfacts <;> rfl
  iapply gi_epi (n := n) (Φ := Φ) (f := f) $L (by omega) hn' hc0.1 hcl2 hx2 hx10
    $$ [] Hs4 F4 F5 F6 F7 HW K
  · unfold gP; iframe Hc HR HΦ Hfi))

set_option hygiene false in
macro "gi_leaf' " w:term ", " L:term : tactic => `(tactic| (
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hch := $w
  unfold GSpec gP at hch
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts <;> bv_omega) rfl $$ HW
  iintro %yh %⟨hcl, -⟩ HW
  rcarry hcl
  clear hch
  sl_step Hc
  sl_regs zr hzr
  rcarry hzr
  ihave HW := gW_congr (sp' := y 2 - 64#64) (by bv_omega) rfl $$ HW
  have hcl2 : Clobbers y zr giCl := by rret' giCl
  have hx2 : zr 2 = y 2 - 64#64 := by rfacts <;> bv_omega
  have hx10 : insnRes 0 (zr 10) := by rfacts <;> rfl
  iapply gi_epi (n := n) (Φ := Φ) (f := f) $L (by omega) hn' hc0.1 hcl2 hx2 hx10
    $$ [] Hs4 F4 F5 F6 F7 HW K
  · unfold gP; iframe Hc HR HΦ Hfi))

/-- The pure context of `gen_insn` after its prologue, at register file `x`, for `op ≤ 41`. -/
structure GiH (e : GEnv) (n : Nat) (y x : Nat → BitVec 64) (s : JS) (pc op d : Nat) : Prop where
  hn : 80 ≤ n
  hn' : n < 2 ^ 60
  hc : GC e y
  hcl : Clobbers y x giCl
  x0 : x 0 = 0
  x2 : x 2 = y 2 - 64#64
  x3 : x 3 = gpAddr
  x8 : x 8 = e.j
  x9 : x 9 = BitVec.ofNat 64 pc
  x16 : x 16 = BitVec.ofNat 64 op
  x17 : x 17 = BitVec.ofNat 64 op
  x13 : x 13 = BitVec.ofNat 64 d
  x12 : x 12 = e.fp
  x6 : x 6 = e.fi.codeP
  x28 : x 28 = BitVec.signExtend 64 (oabT op)
  x18 : x 18 = &op_operand_bytes#64
  hop41 : op ≤ 41
  hFB : ¬(collectsFeedback op = true ∧ fbAt e.i pc = 0)
  hop : e.fi.fc.byte pc = op
  hpc : pc < e.fi.fc.len
  hi : e.fi.fc.InstWF pc d
  hnl : e.fi.fc.nlocals ≤ 65535
  hms : e.fi.fc.maxStack ≤ 30001
  hcs : e.i.consts = e.fi.consts
  hti : e.i.tgts = e.fi.tgts
  hics : e.i.ics = e.fi.icsP
  hst : s.stype.length = e.fi.fc.maxStack
  hlt : s.ltype.length = max e.fi.fc.nlocals 1
  hl : s.buf.length + 100 < 2 ^ 28
  hF : s.fix.length + 1 < 2 ^ 28
  hep : s.epilogue < 2 ^ 28
  hw : FixW s
  hg : ∀ g ∈ s.guards, g < s.buf.length
  hpl : s.pcMap.length = e.fi.fc.len

/-- The resources of `gen_insn` after its prologue, running from `T` with register file `x`. -/
def giWP (e : GEnv) (Φ : Byte → IP) (n : Nat) (y x f : Nat → BitVec 64) (s : JS) (pc op d : Nat)
    (T : Addr) : IP :=
  iprop(gP e Φ -∗ slots (y 2 - 64#64) 4 -∗ ptsN (y 2 - 64#64 + 32#64) (.own 1) rwPerm 8 (y 18) -∗
      ptsN (y 2 - 64#64 + 40#64) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 64#64 + 48#64) (.own 1) rwPerm 8 (y 8) -∗
      ptsN (y 2 - 64#64 + 56#64) (.own 1) rwPerm 8 (y 1) -∗
      gW e (n - 8) (y 2 - 64#64) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ insnRes (exec (genInsn pc op (d : Int)) e.i s).1 (y' 10)⌝ -∗
        gW e n (y 2) (exec (genInsn pc op (d : Int)) e.i s).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨T, x, f⟩) {{ Φ }})

set_option hygiene false in
/-- Open a `GiH`/`giWP` goal (with `h : GiH ..`). -/
macro "gi_open" : tactic => `(tactic| (
  obtain ⟨hn, hn', hc, hclT, x0, x2, x3, x8, x9, x16, x17, x13, x12, x6, x28, x18, hop41, hFB, hop, hpc, hi,
    hnl, hms, hcs, hti, hics, hst, hlt, hl, hF, hep, hw, hg, hpl⟩ := h
  have hc0 : GC e y ∧ True := ⟨hc, trivial⟩
  have hsp0 := hc.sp
  clear hc
  have hpmr := e.hpm
  have hfc := e.hfc
  unfold giWP gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ Hs4 F4 F5 F6 F7 HW K
  ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi))

end SafeJIT.Jit
