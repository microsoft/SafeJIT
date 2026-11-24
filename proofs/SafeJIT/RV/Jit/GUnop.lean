import SafeJIT.RV.Jit.GConst
import SafeJIT.RV.Jit.DblOps
import SafeJIT.RV.Jit.Em

/-! The unary-operation generators: `gen_unop_{bool,generic,int,double}` and `gen_unop`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def genUnopBool (k : Int) : JM Unit := do
  loadStack A0 k
  guardBool A0 k
  XORI A3 A0 1
  storeStack A3 k AT_BOOL

/-- The pending local arguments of `s` are small (as `gW_loc` provides). -/
def PLocOk (s : JS) : Prop := ∀ j, s.pkind.getD j 0 = P_LOCAL → (s.parg.getD j 0).toNat < 2 ^ 16

theorem ls_facts [EngineGS] [GDeps] {rd k : Nat} (i : JIn) (s : JS) (hrd : rd < 32) (hk : i.fc.nlocals + k < 2 ^ 20)
    (hloc : PLocOk s) :
    (exec (loadStack rd (k : Int)) i s).2.stype = s.stype ∧
      (exec (loadStack rd (k : Int)) i s).2.buf.length ≤ s.buf.length + 11 := by
  rw [exec_loadStack hrd i (by unfold SmallS; omega)]
  have := lsW_len (nl := i.fc.nlocals) (s := s) hrd hk i hloc
  exact ⟨rfl, by simp only [List.length_append]; omega⟩

theorem gb_facts (r k : Nat) (i : JIn) (s : JS) :
    (exec (guardBool r (k : Int)) i s).2.stype.length = s.stype.length ∧
      (exec (guardBool r (k : Int)) i s).2.buf.length ≤ s.buf.length + 3 := by
  by_cases h : s.stype.getD k 0 = AT_BOOL
  · rw [exec_guardBool_triv (by simpa using h)]; simp
  · refine ⟨by rw [(guardBool_types h).1, List.length_set], ?_⟩
    rw [exec_guardBool_r r k i s h, exec_refine']
    have := refine_deopt_len k 3 0 5 0 { s with buf := s.buf ++ [encR 0 S3 r 4 T0 0x33] ++ [encI 2 T0 3 T0 0x13] }
    simp only [List.length_append, List.length_singleton] at this; omega

def genUnopGeneric (op : Nat) (k : Int) : JM Unit := do
  LI A0 op
  loadStack A1 k
  callHelper H_UNOP
  storeStack A0 k (if op = Op.NOT then AT_BOOL else AT_UNKNOWN)

def unIntBody (op : Nat) : JM Unit := do
  if op = Sep.Op.NEG then
    deoptIf BEQ A0 ZERO
    SUB A2 ZERO A0
    SEXT_W A3 A2
    deoptIf BNE A2 A3
  else if op = Op.INC ∨ op = Sep.Op.DEC then
    ADDI A2 A0 (if op = Op.INC then 1 else -1)
    ADDIW A3 A0 (if op = Op.INC then 1 else -1)
    deoptIf BNE A2 A3
  else if op = Op.BNOT then XORI A3 A0 (-1)
  else if op = Op.TONUM then ADDI A3 A0 0

def unIntPre (op : Nat) : JM Unit := do
  if op = Op.NOT then
    SLTIU A3 A0 1
    boxBool A3
  else
    unIntBody op
    boxInt A3

def genUnopInt (op : Nat) (k : Int) : JM Unit := do
  loadStack A0 k
  guardInt A0 k
  unIntPre op
  storeStack A3 k (if op = Op.NOT then AT_BOOL else AT_INT)

/-- The S_INT unop jump table at `4001a580`, indexed by `op - 27`. -/
def unTgt (k : Nat) : BitVec 32 :=
  [&gen_unop_int+0xf4, &gen_unop_int+0x140, &gen_unop_int+0x164, &gen_unop_int+0x178, &gen_unop_int+0x68,
    &gen_unop_int+0x68].getD k 0

theorem unTgt_img : (postText.drop 9600).take (tblB unTgt 6).length = tblB unTgt 6 := by
  decide +kernel

theorem gi_facts' (r k : Nat) (i : JIn) (s : JS) :
    (exec (guardInt r (k : Int)) i s).2.stype.length = s.stype.length ∧
      (exec (guardInt r (k : Int)) i s).2.buf.length ≤ s.buf.length + 3 := by
  by_cases h : s.stype.getD k 0 = AT_INT
  · refine ⟨by rw [(guardInt_types_triv h).1], ?_⟩
    rw [guardInt_eq, if_pos (by simpa using h)]
    simp [SEXT_W, ADDIW, exec_put]
  · refine ⟨by rw [(guardInt_types h).1, List.length_set], ?_⟩
    rw [guardInt_eq, if_neg (by simpa using h), exec_gIntChk]
    have := refine_deopt_len k 1 1 5 20 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] }
    simp only [SEXT_W, ADDIW, exec_put, List.length_append, List.length_singleton] at this ⊢; omega

theorem un_rng_bv (b : BitVec 64) (hb : b < 256#64) :
    (5#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 18446744073709551589#64))))) ↔
      ¬(27#64 ≤ b ∧ b ≤ 32#64) := by
  bv_decide

theorem un_rng {op : Nat} (h : op < 256) :
    (5#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op + 18446744073709551589#64))))) ↔
      ¬(27 ≤ op ∧ op ≤ 32) := by
  rw [un_rng_bv _ (by rw [BitVec.lt_def]; simp; omega)]
  simp only [BitVec.le_def, BitVec.toNat_ofNat]
  omega

theorem un_idx {t : Nat} (ht : t < 6) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (t + 27) + 18446744073709551589#64)) <<< 32#6 >>> 30#6 =
      BitVec.ofNat 64 (4 * t) := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem dl_facts (f3 a b : Nat) (i : JIn) (s : JS) :
    (exec (deoptIf f3 a b) i s).2.stype = s.stype ∧ (exec (deoptIf f3 a b) i s).2.buf.length ≤ s.buf.length + 1 :=
  by rw [exec_deoptIf']; exact ⟨deoptRes_stype .., deoptRes_buf_len ..⟩

theorem unIntBody_facts (op : Nat) (i : JIn) (s : JS) :
    (exec (unIntBody op) i s).2.stype = s.stype ∧ (exec (unIntBody op) i s).2.buf.length ≤ s.buf.length + 4 := by
  unfold unIntBody
  by_cases h1 : op = Sep.Op.NEG
  · rw [if_pos h1]
    simp only [exec_bind, SUB, SEXT_W, ADDIW, exec_put]
    have ⟨a1, a2⟩ := dl_facts BEQ A0 ZERO i s
    generalize (exec (deoptIf BEQ A0 ZERO) i s).2 = s1 at a1 a2
    have ⟨b1, b2⟩ := dl_facts BNE A2 A3 i { s1 with buf := s1.buf ++ [encR 32 A0 ZERO 0 A2 51] ++ [encI 0 A2 0 A3 27] }
    simp only [List.length_append, List.length_singleton] at b2
    exact ⟨by rw [b1, a1], by omega⟩
  rw [if_neg h1]
  by_cases h2 : op = Op.INC ∨ op = Sep.Op.DEC
  · rw [if_pos h2]
    simp only [exec_bind, ADDI, ADDIW, exec_put]
    have ⟨b1, b2⟩ := dl_facts BNE A2 A3 i { s with buf := s.buf ++ [encI (if op = Op.INC then 1 else -1) A0 0 A2 0x13] ++
      [encI (if op = Op.INC then 1 else -1) A0 0 A3 0x1b] }
    simp only [List.length_append, List.length_singleton] at b2
    exact ⟨b1, by omega⟩
  rw [if_neg h2]
  by_cases h3 : op = Op.BNOT
  · rw [if_pos h3]; simp [XORI, exec_put]
  rw [if_neg h3]
  by_cases h4 : op = Op.TONUM
  · rw [if_pos h4]; simp [ADDI, exec_put]
  rw [if_neg h4]; simp [exec_pure]

theorem unIntPre_facts (op : Nat) (i : JIn) (s : JS) :
    (exec (unIntPre op) i s).2.stype = s.stype ∧ (exec (unIntPre op) i s).2.buf.length ≤ s.buf.length + 7 := by
  unfold unIntPre
  by_cases h : op = Op.NOT
  · rw [if_pos h]; simp [exec_bind, SLTIU, boxBool, OR, exec_put]
  · rw [if_neg h]
    simp only [exec_bind, boxInt, SLLI, SRLI, OR, exec_put, List.length_append, List.length_singleton]
    have ⟨a1, a2⟩ := unIntBody_facts op i s
    exact ⟨a1, by omega⟩

def uiS2 (d : Nat) (i : JIn) (s : JS) : JS :=
  (exec (guardInt A0 ((d - 1 : Nat) : Int)) i
    { s with buf := s.buf ++ lsW i.fc.nlocals s A0 ((d - 1 : Nat) : Int) }).2

theorem uiS2_facts [EngineGS] [GDeps] {d : Nat} (i : JIn) (s : JS) (hd1 : 1 ≤ d) (hd : i.fc.nlocals + d < 2 ^ 20)
    (hloc : PLocOk s) :
    (uiS2 d i s).stype.length = s.stype.length ∧ (uiS2 d i s).buf.length ≤ s.buf.length + 14 := by
  unfold uiS2
  have ⟨a1, a2⟩ := gi_facts' A0 (d - 1) i
    { s with buf := s.buf ++ lsW i.fc.nlocals s A0 ((d - 1 : Nat) : Int) }
  have := lsW_len (nl := i.fc.nlocals) (s := s) (rd := A0) (k := d - 1) (by decide) (by omega) i hloc
  simp only [List.length_append] at a2
  exact ⟨a1, by omega⟩

theorem unIntBody_nop {op : Nat} (h : ¬(27 ≤ op ∧ op ≤ 32)) (i : JIn) (s : JS) :
    exec (unIntBody op) i s = ((), s) := by
  unfold unIntBody
  rw [if_neg (by unfold Sep.Op.NEG; omega), if_neg (by unfold Op.INC Sep.Op.DEC; omega),
    if_neg (by unfold Op.BNOT; omega), if_neg (by unfold Op.TONUM; omega)]
  rfl

theorem exec_genUnopInt {op d : Nat} (i : JIn) (s : JS) (hd1 : 1 ≤ d) (hd : i.fc.nlocals + d < 2 ^ 20) :
    exec (genUnopInt op ((d - 1 : Nat) : Int)) i s =
      exec (storeStack A3 ((d - 1 : Nat) : Int) (if op = Op.NOT then AT_BOOL else AT_INT)) i
        (exec (unIntPre op) i (uiS2 d i s)).2 := by
  simp only [genUnopInt, exec_bind, exec_loadStack (show A0 < 32 by decide) i
    (show SmallS i ((d - 1 : Nat) : Int) by unfold SmallS; omega)]
  rfl

def udArith (op : Nat) : JM Unit :=
  if op = Sep.Op.NEG then FNEG_D FT0 FT0
  else do
    ADDI T0 ZERO 1
    FCVT_D_W FT1 T0
    if op = Op.INC then FADD_D FT0 FT0 FT1 else FSUB_D FT0 FT0 FT1

def genUnopDouble (op : Nat) (k : Int) : JM Unit :=
  if op = Op.TONUM then do
    let t ← stypeAt k
    if t = AT_INT ∨ t = AT_DOUBLE then return
    loadStack A0 k
    SRLI T0 A0 48
    deoptIf BLTU S4 T0
  else do
    loadDouble FT0 k
    udArith op
    FMV_X_D A3 FT0
    canonNan A3
    storeStack A3 k AT_DOUBLE

theorem ud_op30 {op : Nat} (h : op < 256) : BitVec.ofNat 64 op = 30#64 ↔ op = Op.TONUM := by
  unfold Op.TONUM
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp at this; omega
  · intro e; subst e; rfl

theorem ud_rng_bv (b : BitVec 8) :
    (1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b + 18446744073709551615#64)) &&& 255#64)
      ↔ ¬(b = 1#8 ∨ b = 2#8) := by
  bv_decide

theorem ud_rng {t : Nat} (h : t < 256) :
    (1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.setWidth 64 (BitVec.ofNat 8 t) + 18446744073709551615#64)) &&& 255#64)
      ↔ ¬(t = AT_INT ∨ t = AT_DOUBLE) := by
  rw [ud_rng_bv]
  have h1 : BitVec.ofNat 8 t = 1#8 ↔ t = 1 := by
    constructor
    · intro e; have := congrArg BitVec.toNat e; simp at this; omega
    · intro e; subst e; rfl
  have h2 : BitVec.ofNat 8 t = 2#8 ↔ t = 2 := by
    constructor
    · intro e; have := congrArg BitVec.toNat e; simp at this; omega
    · intro e; subst e; rfl
  rw [h1, h2]; rfl

theorem ldd_facts [EngineGS] [GDeps] (fr k : Nat) (i : JIn) (s : JS) (hk : i.fc.nlocals + k < 2 ^ 20) (hloc : PLocOk s) :
    (exec (loadDouble fr (k : Int)) i s).2.stype = s.stype ∧
      (exec (loadDouble fr (k : Int)) i s).2.buf.length ≤ s.buf.length + 23 := by
  refine ⟨(tyK_loadDouble fr k i s (by omega)).1, ?_⟩
  rw [exec_loadDouble fr k i s (by omega)]
  have := lsW_len (nl := i.fc.nlocals) (s := s) (rd := T1) (k := k) (by decide) hk i hloc
  generalize s.stype.getD k 0 = t
  by_cases hA : t = AT_INT
  · unfold ldRest; rw [if_pos hA]; simp [exec_bind, SEXT_W, ADDIW, FCVT_D_W, exec_put]; omega
  by_cases hB : t = AT_DOUBLE
  · unfold ldRest; rw [if_neg hA, if_pos hB]; simp [FMV_D_X, exec_put]; omega
  rw [exec_ldRest_gen fr t i _ hA hB, patchTo_len]
  unfold ldS8
  have := deoptRes_buf_len 7 5 20 (exec (patchTo (s.buf.length + (lsW i.fc.nlocals s T1 k).length + 1) (s.buf.length + (lsW i.fc.nlocals s T1 k).length + 5)) i (ldS5 fr { s with buf := s.buf ++ lsW i.fc.nlocals s T1 k })).2
  simp only [patchTo_len, ldS5, List.length_append, List.length_singleton] at this ⊢
  omega

theorem uda_facts (op : Nat) (i : JIn) (s : JS) :
    (exec (udArith op) i s).2.stype = s.stype ∧ (exec (udArith op) i s).2.buf.length ≤ s.buf.length + 3 := by
  unfold udArith
  by_cases h1 : op = Sep.Op.NEG
  · rw [if_pos h1]; simp [FNEG_D, exec_put]
  rw [if_neg h1]
  by_cases h2 : op = Op.INC
  · simp [h2, exec_bind, ADDI, FCVT_D_W, FADD_D, exec_put]
  · simp [h2, exec_bind, ADDI, FCVT_D_W, FSUB_D, exec_put]

theorem ofNat_eq_small {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp at this; omega
  · intro e; rw [e]

variable [G : EngineGS] [GDeps]

set_option maxHeartbeats 16000000 in
theorem w_unopBool {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {d : Nat}
    (hn : 56 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 d) (hd1 : 1 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 22 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_unop_bool#64 y f s (genUnopBool ((d - 1 : Nat) : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave ⟨%hloc, HW⟩ := gW_loc $$ HW
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  replace r12 : z 12 = BitVec.ofNat 64 (d - 1) := by rw [r12]; exact sext_pred' hd1 (by omega)
  replace r9 : z 9 = BitVec.ofNat 64 (d - 1) := by rw [r9]; exact sext_pred' hd1 (by omega)
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (rd := A0) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) r12 (by decide) (by omega) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hs1, hl1⟩ := ls_facts (rd := A0) (k := d - 1) e.i s (by decide) (by omega) hloc
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have hg := w_guardBool (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f)
    (s := (exec (loadStack A0 ((d - 1 : Nat) : Int)) e.i s).2) (r := A0) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) (by assumption) (by decide) (by rw [hs1]; omega) (by omega)
  unfold GSpec gP at hg
  iapply hg $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y2 %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hs2, hl2⟩ := gb_facts A0 (d - 1) e.i (exec (loadStack A0 ((d - 1 : Nat) : Int)) e.i s).2
  sl_steps Hc
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z3) (f := f)
    (s := (exec (guardBool A0 ((d - 1 : Nat) : Int)) e.i (exec (loadStack A0 ((d - 1 : Nat) : Int)) e.i s).2).2)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by omega)
  unfold GSpec gP at hp
  rw [r11, show (1394323#64 : BitVec 64).setWidth 32 = encI 1 A0 4 A3 0x13 by decide] at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y3 %⟨hcl, -⟩ HW
  rcarry hcl
  clear hs2 hl2 hs1 hl1
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z5 hz5
  rcarry hz5
  have hc5 : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hret : Clobbers y z5 callerSaved := by rret
  have ⟨hs1, hl1⟩ := ls_facts (rd := A0) (k := d - 1) e.i s (by decide) (by omega) hloc
  have ⟨hs2, hl2⟩ := gb_facts A0 (d - 1) e.i (exec (loadStack A0 ((d - 1 : Nat) : Int)) e.i s).2
  have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := z5) (f := f) (rs := A3) (k := d - 1)
    (t := AT_BOOL) (s := (exec (put (encI 1 A0 4 A3 0x13)) e.i
      (exec (guardBool A0 ((d - 1 : Nat) : Int)) e.i (exec (loadStack A0 ((d - 1 : Nat) : Int)) e.i s).2).2).2)
    (by omega) hn' hc5 (by rw [r11]; rfl) (by rw [r12]) (by rw [r13]; rfl) (by decide) (by omega)
    (by simp only [exec_put, hs2, hs1]; omega) (by decide)
    (by simp only [exec_put, List.length_append, List.length_singleton]; omega)
  unfold GSpec gP at hs
  sl_step Hc
  iapply hs $$ [] [HW F0 F1 F2 F3]
  · iframe Hc HR HΦ Hfi
  · rw [r2]
    iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · rw [show y 2 + 18446744073709551584#64 + 32#64 = y 2 by bv_omega]
      iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3
    · iapply gW_congr (by bv_omega) rfl $$ HW
  iintro %y5 %⟨hcl5, -⟩ HW
  rw [r1]
  iapply K $$ %y5 %⟨hret.trans hcl5, trivial⟩
  iapply gW_congr (by rfacts; try bv_omega) (by simp only [genUnopBool, exec_bind]; rfl) $$ HW

set_option maxHeartbeats 16000000 in
theorem w_unopGeneric {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {op d : Nat}
    (hn : 56 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 d) (hop : op < 256) (hd1 : 1 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 27 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_unop_generic#64 y f s (genUnopGeneric op ((d - 1 : Nat) : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave ⟨%hloc, HW⟩ := gW_loc $$ HW
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  replace r9 : z 9 = BitVec.ofNat 64 (d - 1) := by rw [r9]; exact sext_pred' hd1 (by omega)
  have hli := w_li (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (rd := A0) (v := (op : Int))
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    h11 (by rw [h12]; exact ofNat_ofInt op) (by decide) (by omega) (by omega) (by omega)
  unfold GSpec gP at hli
  iapply hli $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_LI (show A0 < 32 by decide) (op : Int) (by omega) (by omega)]
  have hl1 := liCode_short A0 (op : Int) (by omega) (by omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f)
    (s := { s with buf := s.buf ++ liCode A0 (op : Int) }) (rd := A1) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) (by assumption) (by decide) (by omega) (by simp only; omega) (by simp only [List.length_append]; omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y2 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_loadStack (by decide) _ (by unfold SmallS; omega), lsW_buf]
  have hlx := lsW_len (nl := e.i.fc.nlocals) (s := s) (rd := A1) (k := d - 1) (by decide) (by omega) e.i hloc
  sl_steps Hc
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  have hch := w_callHelper (e := e) (Φ := Φ) (n := n - 4) (y := z3) (f := f) (h := H_UNOP)
    (s := { s with
      buf := s.buf ++ liCode A0 (op : Int) ++ lsW e.i.fc.nlocals s A1 ((d - 1 : Nat) : Int) })
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) (by decide) (by simp only [List.length_append]; omega)
  unfold GSpec gP at hch
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y3 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_callHelper']
  sl_steps Hc
  sl_step Hc
  by_cases h28 : op = 28
  case' pos =>
    rw [if_pos (by rw [r18, h28]; try rfl)]
    sl_steps Hc
    all_goals try bv_omega
    sl_regs z5 hz5
    rcarry hz5
    replace r13 : z5 13 = BitVec.ofNat 64 (if op = Op.NOT then AT_BOOL else AT_UNKNOWN) := by
      rw [r13, if_pos (show op = Op.NOT from h28)]; rfl
  case' neg =>
    rw [if_neg (by
      rw [r18]; intro h; apply h28
      have := congrArg BitVec.toNat h; simp at this; omega)]
    sl_steps Hc
    all_goals try bv_omega
    sl_regs z5 hz5
    rcarry hz5
    replace r13 : z5 13 = BitVec.ofNat 64 (if op = Op.NOT then AT_BOOL else AT_UNKNOWN) := by
      rw [r13, if_neg (show ¬op = Op.NOT from h28)]; rfl
  all_goals
    have hc5 : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hret : Clobbers y z5 callerSaved := by rret
    have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := z5) (f := f) (rs := A0) (k := d - 1)
      (t := if op = Op.NOT then AT_BOOL else AT_UNKNOWN) (s := { s with
        buf := s.buf ++ liCode A0 (op : Int) ++ lsW e.i.fc.nlocals s A1 ((d - 1 : Nat) : Int) ++
          chW e.i H_UNOP })
      (by omega) hn' hc5 (by rw [r11]; rfl) (by rw [r12]) r13 (by decide) (by omega) (by simp only; omega)
      (by split <;> decide) (by have := chW_len e.i 0; simp only [chW, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega)
    unfold GSpec gP at hs
    sl_step Hc
    iapply hs $$ [] [HW F0 F1 F2 F3]
    · iframe Hc HR HΦ Hfi
    · rw [r2]
      iapply (gW_push 4 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
      isplitl [F0 F1 F2 F3]
      · rw [show y 2 + 18446744073709551584#64 + 32#64 = y 2 by bv_omega]
        iapply slots4_close (a := y 2); iframe F0
        isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
        isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
        iapply ptsN_mv (by bv_omega) $$ F3
      · iapply gW_congr (by bv_omega) rfl $$ HW
    iintro %y5 %⟨hcl5, -⟩ HW
    rw [r1]
    iapply K $$ %y5 %⟨hret.trans hcl5, trivial⟩
    iapply gW_congr (by rfacts; try bv_omega) (by
      simp only [genUnopGeneric, exec_bind, exec_LI (show A0 < 32 by decide) (op : Int) (by omega) (by omega),
        exec_loadStack (show A1 < 32 by decide) e.i (show SmallS e.i ((d - 1 : Nat) : Int) by unfold SmallS; omega), lsW_buf,
        exec_callHelper']) $$ HW

set_option hygiene false in
local macro "ui_tail" : tactic => `(tactic| (
    sl_steps Hc
    all_goals try bv_omega
    sl_regs z7 hz7
    rcarry hz7
    have hc5 : GC e z7 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hret : Clobbers y z7 callerSaved := by rret
    have ⟨hs3t, hs3l⟩ := unIntPre_facts op e.i (uiS2 d e.i s)
    have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := z7) (f := f) (rs := A3) (k := d - 1)
      (t := if op = Op.NOT then AT_BOOL else AT_INT) (s := (exec (unIntPre op) e.i (uiS2 d e.i s)).2)
      (by omega) hn' hc5 (by rw [r11]; rfl) (by rw [r12]; try rfl) (by rw [r13]; simp [hN] <;> rfl) (by decide) (by omega)
      (by rw [hs3t]; omega) (by split <;> decide) (by omega)
    unfold GSpec gP at hs
    sl_step Hc
    iapply hs $$ [] [HW F0 F1 F2 F3 F4 F5]
    · iframe Hc HR HΦ Hfi
    · rw [r2]
      iapply (gW_push 6 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
      isplitl [F0 F1 F2 F3 F4 F5]
      · rw [show y 2 + 18446744073709551568#64 + 48#64 = y 2 by bv_omega]
        iapply slots6_close (a := y 2 - 48#64); iframe F0
        isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
        isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
        isplitl [F3]; · iapply ptsN_mv (by bv_omega) $$ F3
        isplitl [F4]; · iapply ptsN_mv (by bv_omega) $$ F4
        iapply ptsN_mv (by bv_omega) $$ F5
      · iapply gW_congr (by bv_omega) rfl $$ HW
    iintro %y5 %⟨hcl5, -⟩ HW
    rw [r1]
    iapply K $$ %y5 %⟨hret.trans hcl5, trivial⟩
    iapply gW_congr (by rfacts; try bv_omega) (by rw [exec_genUnopInt e.i s hd1 hd]) $$ HW))

set_option hygiene false in
local macro "ui_boxint" : tactic => `(tactic| (
    sl_steps Hc
    sl_step Hc
    sl_regs z6 hz6
    rcarry hz6
    have hb := w_boxInt (e := e) (Φ := Φ) (n := n - 6) (y := z6) (f := f)
      (s := (exec (unIntBody op) e.i (uiS2 d e.i s)).2) (r := A3)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rw [r11]; rfl) (by decide) (by have := (unIntBody_facts op e.i (uiS2 d e.i s)).2; omega)
    unfold GSpec gP at hb
    iapply hb $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %y4 %⟨hcl, -⟩ HW
    rcarry hcl
    ihave HW := gW_congr rfl (show (exec (boxInt A3) e.i (exec (unIntBody op) e.i (uiS2 d e.i s)).2).2 =
      (exec (unIntPre op) e.i (uiS2 d e.i s)).2 by unfold unIntPre; rw [if_neg hN]; rfl) $$ HW
    ui_tail))

set_option maxHeartbeats 32000000 in
theorem w_unopInt {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {op d : Nat}
    (hn : 58 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 d) (hop : op < 256) (hd1 : 1 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 29 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_unop_int#64 y f s (genUnopInt op ((d - 1 : Nat) : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave ⟨%hloc, HW⟩ := gW_loc $$ HW
  ihave ⟨Hf, HW⟩ := (gW_push 6 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  replace h12 : z 12 = BitVec.ofNat 64 (d - 1) := by rw [h12]; exact sext_pred' hd1 (by omega)
  replace r9 : z 9 = BitVec.ofNat 64 (d - 1) := by rw [r9]; exact sext_pred' hd1 (by omega)
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 6) (y := z) (f := f) (s := s) (rd := A0) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) h12 (by decide) (by omega) (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_loadStack (by decide) _ (by unfold SmallS; omega), lsW_buf]
  have hlx := lsW_len (nl := e.i.fc.nlocals) (s := s) (rd := A0) (k := d - 1) (by decide) (by omega) e.i hloc
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have hg := w_guardInt (e := e) (Φ := Φ) (n := n - 6) (y := z2) (f := f)
    (s := { s with buf := s.buf ++ lsW e.i.fc.nlocals s A0 ((d - 1 : Nat) : Int) })
    (r := A0) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) (by assumption) (by decide) (by simp only; omega) (by simp only [List.length_append]; omega)
  unfold GSpec gP at hg
  iapply hg $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y2 %⟨hcl, -⟩ HW
  rcarry hcl
  have hS2 : (exec (guardInt A0 ((d - 1 : Nat) : Int)) e.i
      { s with buf := s.buf ++ lsW e.i.fc.nlocals s A0 ((d - 1 : Nat) : Int) }).2
      = uiS2 d e.i s := rfl
  ihave HW := gW_congr rfl hS2 $$ HW
  clear hS2
  have ⟨hS2t, hS2l⟩ := uiS2_facts e.i s hd1 hd hloc
  sl_steps Hc
  sl_step Hc
  rw [r18]
  by_cases hr : 27 ≤ op ∧ op ≤ 32
  case' neg =>
    rw [if_pos ((un_rng hop).2 hr)]
    have hN : ¬op = Op.NOT := by unfold Op.NOT; omega
    ihave HW := gW_congr (s' := (exec (unIntBody op) e.i (uiS2 d e.i s)).2) rfl
      (by rw [unIntBody_nop hr]) $$ HW
  case' pos =>
    rw [if_neg (fun h => (un_rng hop).1 h hr)]
    obtain ⟨t, ht, hto⟩ : ∃ t, t < 6 ∧ op = t + 27 := ⟨op - 27, by omega, by omega⟩
    ihave HI := gRo_img $$ Hfi
    ihave HT := roImg_bytes (pm := e.pm) 9600 _ unTgt_img (by decide) $$ HI
    ihave ⟨Ht, -⟩ := tbl_rd _ 6 t ht (&_etext#64 + BitVec.ofNat 64 9600)
      (1073849728#64 + BitVec.ofNat 64 (4 * t)) (by bv_omega) $$ HT
    rw [hto] at r18
    sl_steps Hc
    sl_regs z3 hz3
    rcarry hz3
    rw [hto, un_idx ht] at r15
    have hpmr := e.hpm
    sl_step Hc with Ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with h | h | h | h | h | h <;> subst h
    case' inl =>
      have hN : ¬op = Op.NOT := by unfold Op.NOT; omega
      sl_steps Hc
      sl_step Hc
      rw [show BitVec.signExtend 64 (unTgt 0) &&& 18446744073709551614#64 = 1073801856#64 by decide +kernel]
      sl_steps Hc
      sl_step Hc
      sl_regs q1 hq1
      rcarry hq1
      have hp := w_deopt (e := e) (Φ := Φ) (n := n - 6) (y := q1) (f := f) (s := (uiS2 d e.i s)) (f3 := BEQ)
        (rs1 := A0) (rs2 := ZERO)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
        (by rw [r11] <;> rfl) (by rw [r12] <;> rfl) (by rw [r13] <;> rfl) (by decide) (by decide) (by decide) (by have := hS2l; omega)
      unfold GSpec gP at hp
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q1' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      sl_regs q2 hq2
      rcarry hq2
      have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := q2) (f := f) (s := (exec (deoptIf BEQ A0 ZERO) e.i (uiS2 d e.i s)).2)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := (dl_facts BEQ A0 ZERO e.i (uiS2 d e.i s)).2; have := hS2l; omega)
      unfold GSpec gP at hp
      have e11 : (q2 11).setWidth 32 = encR 0x20 A0 ZERO 0 A2 0x33 := by rw [r11]; (try rw [hto]); decide
      rw [e11] at hp
      clear e11
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q2' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      sl_regs q3 hq3
      rcarry hq3
      have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := q3) (f := f) (s := (exec (put (encR 0x20 A0 ZERO 0 A2 0x33)) e.i (exec (deoptIf BEQ A0 ZERO) e.i (uiS2 d e.i s)).2).2)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := (dl_facts BEQ A0 ZERO e.i (uiS2 d e.i s)).2; have := hS2l; simp only [exec_put, List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp
      have e11 : (q3 11).setWidth 32 = encI 0 A2 0 A3 0x1b := by rw [r11]; (try rw [hto]); decide
      rw [e11] at hp
      clear e11
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q3' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      sl_regs q4 hq4
      rcarry hq4
      have hp := w_deopt (e := e) (Φ := Φ) (n := n - 6) (y := q4) (f := f) (s := (exec (put (encI 0 A2 0 A3 0x1b)) e.i (exec (put (encR 0x20 A0 ZERO 0 A2 0x33)) e.i (exec (deoptIf BEQ A0 ZERO) e.i (uiS2 d e.i s)).2).2).2) (f3 := BNE)
        (rs1 := A2) (rs2 := A3)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
        (by rw [r11] <;> rfl) (by rw [r12] <;> rfl) (by rw [r13] <;> rfl) (by decide) (by decide) (by decide) (by have := (dl_facts BEQ A0 ZERO e.i (uiS2 d e.i s)).2; have := hS2l; simp only [exec_put, List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q4' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      ihave HW := gW_congr rfl (show (exec (deoptIf BNE A2 A3) e.i (exec (put (encI 0 A2 0 A3 0x1b)) e.i (exec (put (encR 0x20 A0 ZERO 0 A2 0x33)) e.i (exec (deoptIf BEQ A0 ZERO) e.i (uiS2 d e.i s)).2).2).2).2 = (exec (unIntBody op) e.i (uiS2 d e.i s)).2 by
        unfold unIntBody; rw [if_pos (show op = Sep.Op.NEG by unfold Sep.Op.NEG; omega)]; rfl) $$ HW
    case' inr.inr.inl =>
      have hN : ¬op = Op.NOT := by unfold Op.NOT; omega
      sl_steps Hc
      sl_step Hc
      rw [show BitVec.signExtend 64 (unTgt 2) &&& 18446744073709551614#64 = 1073801968#64 by decide +kernel]
      sl_steps Hc
      sl_step Hc
      sl_regs q1 hq1
      rcarry hq1
      have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := q1) (f := f) (s := (uiS2 d e.i s))
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := hS2l; omega)
      unfold GSpec gP at hp
      have e11 : (q1 11).setWidth 32 = encI (-1) A0 4 A3 0x13 := by rw [r11]; (try rw [hto]); decide
      rw [e11] at hp
      clear e11
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q1' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      ihave HW := gW_congr rfl (show (exec (put (encI (-1) A0 4 A3 0x13)) e.i (uiS2 d e.i s)).2 = (exec (unIntBody op) e.i (uiS2 d e.i s)).2 by
        unfold unIntBody; rw [if_neg (show ¬op = Sep.Op.NEG by unfold Sep.Op.NEG; omega), if_neg (show ¬(op = Op.INC ∨ op = Sep.Op.DEC) by unfold Op.INC Sep.Op.DEC; omega), if_pos (show op = Op.BNOT by unfold Op.BNOT; omega)]; rfl) $$ HW
    case' inr.inr.inr.inl =>
      have hN : ¬op = Op.NOT := by unfold Op.NOT; omega
      sl_steps Hc
      sl_step Hc
      rw [show BitVec.signExtend 64 (unTgt 3) &&& 18446744073709551614#64 = 1073801988#64 by decide +kernel]
      sl_steps Hc
      sl_step Hc
      sl_regs q1 hq1
      rcarry hq1
      have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := q1) (f := f) (s := (uiS2 d e.i s))
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := hS2l; omega)
      unfold GSpec gP at hp
      have e11 : (q1 11).setWidth 32 = encI 0 A0 0 A3 0x13 := by rw [r11]; (try rw [hto]); decide
      rw [e11] at hp
      clear e11
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q1' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      ihave HW := gW_congr rfl (show (exec (put (encI 0 A0 0 A3 0x13)) e.i (uiS2 d e.i s)).2 = (exec (unIntBody op) e.i (uiS2 d e.i s)).2 by
        unfold unIntBody; rw [if_neg (show ¬op = Sep.Op.NEG by unfold Sep.Op.NEG; omega), if_neg (show ¬(op = Op.INC ∨ op = Sep.Op.DEC) by unfold Op.INC Sep.Op.DEC; omega), if_neg (show ¬op = Op.BNOT by unfold Op.BNOT; omega), if_pos (show op = Op.TONUM by unfold Op.TONUM; omega)]; rfl) $$ HW
    case' inr.inr.inr.inr.inl =>
      have hN : ¬op = Op.NOT := by unfold Op.NOT; omega
      have r19 : z3 19 = y 19 := hclT 19 (by decide)
      sl_steps Hc
      sl_step Hc
      rw [show BitVec.signExtend 64 (unTgt 4) &&& 18446744073709551614#64 = 1073801716#64 by decide +kernel]
      sl_steps Hc
      sl_step Hc
      rw [r18, if_neg (by decide)]
      sl_steps Hc
      sl_step Hc
      sl_regs q1 hq1
      rcarry hq1
      have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := q1) (f := f) (s := (uiS2 d e.i s))
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := hS2l; omega)
      unfold GSpec gP at hp
      have e11 : (q1 11).setWidth 32 = encI (if op = Op.INC then 1 else -1) A0 0 A2 0x13 := by rw [r11]; (try rw [hto]); decide
      rw [e11] at hp
      clear e11
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q1' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      sl_regs q2 hq2
      rcarry hq2
      have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := q2) (f := f) (s := (exec (put (encI (if op = Op.INC then 1 else -1) A0 0 A2 0x13)) e.i (uiS2 d e.i s)).2)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := hS2l; simp only [exec_put, List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp
      have e11 : (q2 11).setWidth 32 = encI (if op = Op.INC then 1 else -1) A0 0 A3 0x1b := by rw [r11]; (try rw [hto]); decide
      rw [e11] at hp
      clear e11
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q2' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      sl_regs q3 hq3
      rcarry hq3
      have hp := w_deopt (e := e) (Φ := Φ) (n := n - 6) (y := q3) (f := f) (s := (exec (put (encI (if op = Op.INC then 1 else -1) A0 0 A3 0x1b)) e.i (exec (put (encI (if op = Op.INC then 1 else -1) A0 0 A2 0x13)) e.i (uiS2 d e.i s)).2).2) (f3 := BNE)
        (rs1 := A2) (rs2 := A3)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
        (by rw [r11] <;> rfl) (by rw [r12] <;> rfl) (by rw [r13] <;> rfl) (by decide) (by decide) (by decide) (by have := hS2l; simp only [exec_put, List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q3' %⟨hcl, -⟩ HW
      rcarry hcl
      ihave HW := gW_congr rfl (show (exec (deoptIf BNE A2 A3) e.i (exec (put (encI (if op = Op.INC then 1 else -1) A0 0 A3 0x1b)) e.i (exec (put (encI (if op = Op.INC then 1 else -1) A0 0 A2 0x13)) e.i (uiS2 d e.i s)).2).2).2 = (exec (unIntBody op) e.i (uiS2 d e.i s)).2 by
        unfold unIntBody; rw [if_neg (show ¬op = Sep.Op.NEG by unfold Sep.Op.NEG; omega), if_pos (show op = Op.INC ∨ op = Sep.Op.DEC by unfold Op.INC Sep.Op.DEC; omega)]; rfl) $$ HW
    case' inr.inr.inr.inr.inr =>
      have hN : ¬op = Op.NOT := by unfold Op.NOT; omega
      have r19 : z3 19 = y 19 := hclT 19 (by decide)
      sl_steps Hc
      sl_step Hc
      rw [show BitVec.signExtend 64 (unTgt 5) &&& 18446744073709551614#64 = 1073801716#64 by decide +kernel]
      sl_steps Hc
      sl_step Hc
      rw [r18, if_pos (by decide)]
      sl_steps Hc
      sl_step Hc
      sl_regs q1 hq1
      rcarry hq1
      have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := q1) (f := f) (s := (uiS2 d e.i s))
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := hS2l; omega)
      unfold GSpec gP at hp
      have e11 : (q1 11).setWidth 32 = encI (if op = Op.INC then 1 else -1) A0 0 A2 0x13 := by rw [r11]; (try rw [hto]); decide
      rw [e11] at hp
      clear e11
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q1' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      sl_regs q2 hq2
      rcarry hq2
      have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := q2) (f := f) (s := (exec (put (encI (if op = Op.INC then 1 else -1) A0 0 A2 0x13)) e.i (uiS2 d e.i s)).2)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := hS2l; simp only [exec_put, List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp
      have e11 : (q2 11).setWidth 32 = encI (if op = Op.INC then 1 else -1) A0 0 A3 0x1b := by rw [r11]; (try rw [hto]); decide
      rw [e11] at hp
      clear e11
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q2' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      sl_regs q3 hq3
      rcarry hq3
      have hp := w_deopt (e := e) (Φ := Φ) (n := n - 6) (y := q3) (f := f) (s := (exec (put (encI (if op = Op.INC then 1 else -1) A0 0 A3 0x1b)) e.i (exec (put (encI (if op = Op.INC then 1 else -1) A0 0 A2 0x13)) e.i (uiS2 d e.i s)).2).2) (f3 := BNE)
        (rs1 := A2) (rs2 := A3)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
        (by rw [r11] <;> rfl) (by rw [r12] <;> rfl) (by rw [r13] <;> rfl) (by decide) (by decide) (by decide) (by have := hS2l; simp only [exec_put, List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q3' %⟨hcl, -⟩ HW
      rcarry hcl
      ihave HW := gW_congr rfl (show (exec (deoptIf BNE A2 A3) e.i (exec (put (encI (if op = Op.INC then 1 else -1) A0 0 A3 0x1b)) e.i (exec (put (encI (if op = Op.INC then 1 else -1) A0 0 A2 0x13)) e.i (uiS2 d e.i s)).2).2).2 = (exec (unIntBody op) e.i (uiS2 d e.i s)).2 by
        unfold unIntBody; rw [if_neg (show ¬op = Sep.Op.NEG by unfold Sep.Op.NEG; omega), if_pos (show op = Op.INC ∨ op = Sep.Op.DEC by unfold Op.INC Sep.Op.DEC; omega)]; rfl) $$ HW
    case' inr.inl =>
      have hN : op = Op.NOT := hto
      sl_steps Hc
      sl_step Hc
      rw [show BitVec.signExtend 64 (unTgt 1) &&& 18446744073709551614#64 = 1073801932#64 by decide +kernel]
      sl_steps Hc
      sl_step Hc
      sl_regs z4 hz4
      rcarry hz4
      have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z4) (f := f) (s := uiS2 d e.i s)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by omega)
      unfold GSpec gP at hp
      have e11 : (z4 11).setWidth 32 = encI 1 A0 3 A3 0x13 := by rw [r11]; decide
      rw [e11] at hp
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %y3 %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      sl_regs z5 hz5
      rcarry hz5
      have hb := w_boxBool (e := e) (Φ := Φ) (n := n - 6) (y := z5) (f := f)
        (s := (exec (put (encI 1 A0 3 A3 0x13)) e.i (uiS2 d e.i s)).2) (r := A3)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
        (by rw [r11]; rfl) (by decide) (by simp only [exec_put, List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hb
      iapply hb $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %y4 %⟨hcl, -⟩ HW
      rcarry hcl
      ihave HW := gW_congr rfl (show (exec (boxBool A3) e.i (exec (put (encI 1 A0 3 A3 0x13)) e.i
        (uiS2 d e.i s)).2).2 = (exec (unIntPre op) e.i (uiS2 d e.i s)).2 by
          unfold unIntPre; rw [if_pos hN]; rfl) $$ HW
      sl_steps Hc
      sl_step Hc
      sl_regs z6 hz6
      rcarry hz6
      ui_tail
  all_goals ui_boxint

set_option hygiene false in
local macro "ud_tail" : tactic => `(tactic| (
    sl_steps Hc
    sl_step Hc
    sl_regs q4 hq4
    rcarry hq4
    have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := q4) (f := f) (s := (exec (udArith op) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := (ldd_facts FT0 (d - 1) e.i s (by omega) hloc).2; have := (uda_facts op e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2; omega)
    unfold GSpec gP at hp
    have e11 : (q4 11).setWidth 32 = encR 0x71 0 FT0 0 A3 0x53 := by first | (rw [r11]; decide) | (rw [h11]; decide)
    rw [e11] at hp
    clear e11
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %q4' %⟨hcl, -⟩ HW
    rcarry hcl
    sl_steps Hc
    sl_step Hc
    sl_regs q5 hq5
    rcarry hq5
    have hp := w_canonNan (e := e) (Φ := Φ) (n := n - 4) (y := q5) (f := f) (s := (exec (put (encR 0x71 0 FT0 0 A3 0x53)) e.i (exec (udArith op) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2).2) (r := A3)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by first | (rw [r11] <;> rfl) | (rw [h11] <;> rfl)) (by decide)
      (by have := (ldd_facts FT0 (d - 1) e.i s (by omega) hloc).2; have := (uda_facts op e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2; simp only [exec_put, List.length_append, List.length_singleton]; omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %q5' %⟨hcl, -⟩ HW
    rcarry hcl
    sl_steps Hc
    all_goals try bv_omega
    sl_regs z7 hz7
    rcarry hz7
    have hc5 : GC e z7 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hret : Clobbers y z7 callerSaved := by rret
    have ⟨hLt, hLl⟩ := ldd_facts FT0 (d - 1) e.i s (by omega) hloc
    have ⟨hUt, hUl⟩ := uda_facts op e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2
    have hWt : (exec (canonNan A3) e.i (exec (put (encR 0x71 0 FT0 0 A3 0x53)) e.i (exec (udArith op) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2).2).2.stype = s.stype := by
      rw [(tyK_canonNan e.i _).1]; simp only [exec_put]; rw [hUt, hLt]
    have hWl : (exec (canonNan A3) e.i (exec (put (encR 0x71 0 FT0 0 A3 0x53)) e.i (exec (udArith op) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2).2).2.buf.length ≤ s.buf.length + 30 := by
      rw [exec_canonNan, patchTo_len]; simp only [exec_put, List.length_append, List.length_singleton]; omega
    have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := z7) (f := f) (rs := A3) (k := d - 1)
      (t := AT_DOUBLE) (s := (exec (canonNan A3) e.i (exec (put (encR 0x71 0 FT0 0 A3 0x53)) e.i (exec (udArith op) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2).2).2)
      (by omega) hn' hc5 (by rw [r11]; rfl) (by rw [r12]; try rfl) (by rw [r13]; rfl) (by decide) (by omega)
      (by rw [hWt]; omega) (by decide) (by omega)
    unfold GSpec gP at hs
    sl_step Hc
    iapply hs $$ [] [HW F0 F1 F2 F3]
    · iframe Hc HR HΦ Hfi
    · rw [r2]
      iapply (gW_push 4 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
      isplitl [F0 F1 F2 F3]
      · rw [show y 2 + 18446744073709551584#64 + 32#64 = y 2 by bv_omega]
        iapply slots4_close (a := y 2); iframe F0
        isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
        isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
        iapply ptsN_mv (by bv_omega) $$ F3
      · iapply gW_congr (by bv_omega) rfl $$ HW
    iintro %y5 %⟨hcl5, -⟩ HW
    rw [r1]
    iapply K $$ %y5 %⟨hret.trans hcl5, trivial⟩
    iapply gW_congr (by rfacts; try bv_omega) (by simp only [genUnopDouble, if_neg hT, exec_bind, FMV_X_D]) $$ HW))

set_option maxHeartbeats 32000000 in
theorem w_unopDouble {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {op d : Nat}
    (hn : 62 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 d) (hop : op < 256) (hd1 : 1 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 37 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_unop_double#64 y f s (genUnopDouble op ((d - 1 : Nat) : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave ⟨%hloc, HW⟩ := gW_loc $$ HW
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  have hj := e.hj
  rw [← hc.r10] at hj
  rinit y
  have hsp0 := hc.sp
  have r0y : y 0 = 0 := hc.r0
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  replace r18 : z 18 = BitVec.ofNat 64 (d - 1) := by rw [r18]; exact sext_pred' hd1 (by omega)
  by_cases hT : op = Op.TONUM
  case' pos =>
    rw [← hclT 11 (by decide), h11, if_neg (fun h => h ((ud_op30 hop).2 hT))]
    ihave ⟨%ps, %ht, Hps, Hk, HWk⟩ := gW_ty (d - 1) (by omega) $$ HW
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc with Hk
    all_goals try (rw [r18]; done)
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    ihave HW := HWk $$ Hps Hk
    by_cases hty : s.stype.getD (d - 1) 0 = AT_INT ∨ s.stype.getD (d - 1) 0 = AT_DOUBLE
    case' pos =>
      rw [if_neg (fun h => (ud_rng ht).1 h hty)]
      sl_steps Hc
      all_goals try bv_omega
      sl_regs z2 hz2
      rcarry hz2
      have hret : Clobbers y z2 callerSaved := by rret
      sl_step Hc
      rw [r1]
      iapply K $$ %z2 %⟨hret, trivial⟩
      iapply (gW_push 4 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
      isplitl [F0 F1 F2 F3]
      · iapply slots4_close (a := y 2); iframe F0
        isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
        isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
        iapply ptsN_mv (by bv_omega) $$ F3
      · iapply gW_congr (by bv_omega) (by
          simp only [genUnopDouble, if_pos hT, exec_bind, stypeAt, exec_get, Int.toNat_natCast, if_pos hty,
            exec_pure]) $$ HW
    case' neg =>
      rw [if_pos ((ud_rng ht).2 hty)]
      sl_steps Hc
      sl_step Hc
      sl_regs z2 hz2
      rcarry hz2
      have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f) (s := s) (rd := A0) (k := d - 1)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
        (by assumption) (by first | exact h12 | exact r12) (by decide) (by omega) (by omega) (by omega)
      unfold GSpec gP at hp
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %y1 %⟨hcl, -⟩ HW
      rcarry hcl
      rw [exec_loadStack (by decide) _ (by unfold SmallS; omega), lsW_buf]
      have hlx := lsW_len (nl := e.i.fc.nlocals) (s := s) (rd := A0) (k := d - 1) (by decide) (by omega) e.i hloc
      sl_steps Hc
      sl_step Hc
      sl_regs z3 hz3
      rcarry hz3
      have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z3) (f := f)
        (s := { s with buf := s.buf ++ lsW e.i.fc.nlocals s A0 ((d - 1 : Nat) : Int) })
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
        (by simp only [List.length_append]; omega)
      unfold GSpec gP at hp
      have e11 : (z3 11).setWidth 32 = encI 48 A0 5 T0 0x13 := by first | (rw [r11]; decide) | (rw [h11]; decide)
      rw [e11] at hp
      clear e11
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %y3 %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      all_goals try bv_omega
      sl_regs z5 hz5
      rcarry hz5
      have hc5 : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hret : Clobbers y z5 callerSaved := by rret
      have hs := w_deopt (e := e) (Φ := Φ) (n := n) (y := z5) (f := f)
        (s := (exec (put (encI 48 A0 5 T0 0x13)) e.i
          { s with buf := s.buf ++ lsW e.i.fc.nlocals s A0 ((d - 1 : Nat) : Int) }).2)
        (f3 := BLTU) (rs1 := S4) (rs2 := T0) (by omega) hn' hc5
        (by rw [r11] <;> rfl) (by rw [r12] <;> rfl) (by rw [r13] <;> rfl) (by decide) (by decide) (by decide)
        (by simp only [exec_put, List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hs
      sl_step Hc
      iapply hs $$ [] [HW F0 F1 F2 F3]
      · iframe Hc HR HΦ Hfi
      · rw [r2]
        iapply (gW_push 4 (by omega) hn').2
        rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
        isplitl [F0 F1 F2 F3]
        · rw [show y 2 + 18446744073709551584#64 + 32#64 = y 2 by bv_omega]
          iapply slots4_close (a := y 2); iframe F0
          isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
          isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
          iapply ptsN_mv (by bv_omega) $$ F3
        · iapply gW_congr (by bv_omega) rfl $$ HW
      iintro %y5 %⟨hcl5, -⟩ HW
      rw [r1]
      iapply K $$ %y5 %⟨hret.trans hcl5, trivial⟩
      iapply gW_congr (by rfacts; try bv_omega) (by
        simp only [genUnopDouble, if_pos hT, exec_bind, stypeAt, exec_get, Int.toNat_natCast, exec_pure, if_neg hty,
          exec_loadStack (show A0 < 32 by decide) e.i (show SmallS e.i ((d - 1 : Nat) : Int) by unfold SmallS; omega), lsW_buf]
        rfl) $$ HW
  case' neg =>
    rw [← hclT 11 (by decide), h11, if_pos (fun h => hT ((ud_op30 hop).1 h))]
    have hs9 : z 9 = y 9 ∧ True := ⟨hclT 9 (by decide), trivial⟩
    sl_steps Hc
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have hp := w_loadDouble (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f) (s := s) (fr := FT0) (k := d - 1)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by first | (rw [r11] <;> rfl) | (rw [h11] <;> rfl)) (by first | exact h12 | exact r12) (by decide) (by omega) (by omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    rcarry hcl
    sl_steps Hc
    sl_step Hc
    rw [r9]
    by_cases hNg : op = Sep.Op.NEG
    case' pos =>
      rw [if_pos (by rw [hNg]; rfl)]
      sl_steps Hc
      sl_step Hc
      sl_regs q1 hq1
      rcarry hq1
      have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := q1) (f := f) (s := (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := (ldd_facts FT0 (d - 1) e.i s (by omega) hloc).2; omega)
      unfold GSpec gP at hp
      have e11 : (q1 11).setWidth 32 = encR 0x11 FT0 FT0 1 FT0 0x53 := by first | (rw [r11]; decide) | (rw [h11]; decide)
      rw [e11] at hp
      clear e11
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q1' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      ihave HW := gW_congr rfl (show (exec (put (encR 0x11 FT0 FT0 1 FT0 0x53)) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2 = (exec (udArith op) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2 by
        unfold udArith; rw [if_pos hNg]; rfl) $$ HW
    case' neg =>
      have hne : ¬ (BitVec.ofNat 64 op = 27#64) := by
        rw [show (27#64 : BitVec 64) = BitVec.ofNat 64 27 from rfl, ofNat_eq_small (by omega) (by omega)]
        unfold Sep.Op.NEG at hNg; omega
      rw [if_neg hne]
      sl_steps Hc
      sl_step Hc
      sl_regs q1 hq1
      rcarry hq1
      have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := q1) (f := f) (s := (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := (ldd_facts FT0 (d - 1) e.i s (by omega) hloc).2; omega)
      unfold GSpec gP at hp
      have e11 : (q1 11).setWidth 32 = encI 1 ZERO 0 T0 0x13 := by first | (rw [r11]; decide) | (rw [h11]; decide)
      rw [e11] at hp
      clear e11
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q1' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      sl_regs q2 hq2
      rcarry hq2
      have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := q2) (f := f) (s := (exec (put (encI 1 ZERO 0 T0 0x13)) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := (ldd_facts FT0 (d - 1) e.i s (by omega) hloc).2; simp only [exec_put, List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp
      have e11 : (q2 11).setWidth 32 = encR 0x69 0 T0 0 FT1 0x53 := by first | (rw [r11]; decide) | (rw [h11]; decide)
      rw [e11] at hp
      clear e11
      iapply hp $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %q2' %⟨hcl, -⟩ HW
      rcarry hcl
      sl_steps Hc
      sl_step Hc
      rw [r9]
      by_cases hI : op = Op.INC
      case' pos =>
        rw [if_pos (by rw [hI]; rfl)]
        sl_steps Hc
        sl_step Hc
        sl_regs q3 hq3
        rcarry hq3
        have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := q3) (f := f) (s := (exec (put (encR 0x69 0 T0 0 FT1 0x53)) e.i (exec (put (encI 1 ZERO 0 T0 0x13)) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2).2)
          (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := (ldd_facts FT0 (d - 1) e.i s (by omega) hloc).2; simp only [exec_put, List.length_append, List.length_singleton]; omega)
        unfold GSpec gP at hp
        have e11 : (q3 11).setWidth 32 = encR 0x01 FT1 FT0 7 FT0 0x53 := by first | (rw [r11]; decide) | (rw [h11]; decide)
        rw [e11] at hp
        clear e11
        iapply hp $$ [] [HW]
        · iframe Hc HR HΦ Hfi
        · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
        iintro %q3' %⟨hcl, -⟩ HW
        rcarry hcl
        sl_steps Hc
        sl_step Hc
        ihave HW := gW_congr rfl (show (exec (put (encR 0x01 FT1 FT0 7 FT0 0x53)) e.i (exec (put (encR 0x69 0 T0 0 FT1 0x53)) e.i (exec (put (encI 1 ZERO 0 T0 0x13)) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2).2).2 = (exec (udArith op) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2 by
          unfold udArith; rw [if_neg (show ¬op = Sep.Op.NEG from hNg), if_pos hI]; rfl) $$ HW
      case' neg =>
        have hne : ¬ (BitVec.ofNat 64 op = 31#64) := by
          rw [show (31#64 : BitVec 64) = BitVec.ofNat 64 31 from rfl, ofNat_eq_small (by omega) (by omega)]
          unfold Op.INC at hI; omega
        rw [if_neg hne]
        sl_steps Hc
        sl_step Hc
        sl_regs q3 hq3
        rcarry hq3
        have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := q3) (f := f) (s := (exec (put (encR 0x69 0 T0 0 FT1 0x53)) e.i (exec (put (encI 1 ZERO 0 T0 0x13)) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2).2)
          (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by have := (ldd_facts FT0 (d - 1) e.i s (by omega) hloc).2; simp only [exec_put, List.length_append, List.length_singleton]; omega)
        unfold GSpec gP at hp
        have e11 : (q3 11).setWidth 32 = encR 0x05 FT1 FT0 7 FT0 0x53 := by first | (rw [r11]; decide) | (rw [h11]; decide)
        rw [e11] at hp
        clear e11
        iapply hp $$ [] [HW]
        · iframe Hc HR HΦ Hfi
        · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
        iintro %q3' %⟨hcl, -⟩ HW
        rcarry hcl
        ihave HW := gW_congr rfl (show (exec (put (encR 0x05 FT1 FT0 7 FT0 0x53)) e.i (exec (put (encR 0x69 0 T0 0 FT1 0x53)) e.i (exec (put (encI 1 ZERO 0 T0 0x13)) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2).2).2 = (exec (udArith op) e.i (exec (loadDouble FT0 ((d - 1 : Nat) : Int)) e.i s).2).2 by
          unfold udArith; rw [if_neg (show ¬op = Sep.Op.NEG from hNg), if_neg hI]; rfl) $$ HW
    all_goals ud_tail

end SafeJIT.Jit
