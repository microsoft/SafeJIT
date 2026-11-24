import SafeJIT.X86.Jit.XBinTyped

/-! # x86 JIT: the typed unary operators

`genUnop` with int, bool or double feedback. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bool-feedback code of a unop before its store. -/
def xbUnBoolPre (k : Int) : JM Unit := do
  loadStack RAX k
  guardBool RAX k
  ALUI ALU_XOR 1 RAX 1

/-- The int-feedback operation of a unop on the unboxed `eax`. -/
def xbUnIntCore (op : Nat) : JM Unit :=
  if op = Sep.Op.NEG then do
    TEST 0 RAX RAX
    deoptIf (some CC_E)
    NEG 0 RAX
    deoptIf (some CC_O)
  else if op = Op.INC ∨ op = Sep.Op.DEC then do
    ALUI (if op = Op.INC then ALU_ADD else ALU_SUB) 0 RAX 1
    deoptIf (some CC_O)
  else if op = Op.BNOT then NOT 0 RAX
  else pure ()

def xbUnIntOp (op : Nat) : JM Unit :=
  if op = Op.NOT then do
    TEST 0 RAX RAX
    setBool CC_E
  else xbUnIntCore op >>= fun _ => boxInt RAX

def xbUnIntPre (op : Nat) (k : Int) : JM Unit := do
  loadStack RAX k
  guardInt RAX k
  xbUnIntOp op

theorem jexec_genUnop_int {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hst : strategy i pc = S_INT) :
    (jexec (genUnop pc op d) i s).2 = (jexec (xbUnIntPre op (d - 1) >>= fun _ =>
      storeStack RAX (d - 1) (if op = Op.NOT then AT_BOOL else AT_INT)) i s).2 := by
  simp only [genUnop, genUnopInt, jexec_bind, jexec_read, hst, xbUnIntPre, xbUnIntOp, xbUnIntCore, bind_assoc, if_true]
  by_cases h : op = Op.NOT
  · simp [h, jexec_bind]
  · simp only [h, if_false]
    by_cases h1 : op = Sep.Op.NEG
    · simp only [h1, if_true]; simp [jexec_bind]
    by_cases h2 : op = Op.INC ∨ op = Sep.Op.DEC
    · simp only [h1, h2, if_true, if_false]; simp [jexec_bind]
    by_cases h3 : op = Op.BNOT
    all_goals simp only [eq_false h1, eq_false h2, if_false]
    · simp only [eq_true h3, ite_true]; simp [jexec_bind]
    · simp only [eq_false h3, ite_false]; simp [jexec_bind]

theorem jexec_genUnop_bool {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hst : strategy i pc = S_BOOL) :
    (jexec (genUnop pc op d) i s).2 =
      (jexec (xbUnBoolPre (d - 1) >>= fun _ => storeStack RAX (d - 1) AT_BOOL) i s).2 := by
  simp only [genUnop, genUnopBool, jexec_bind, jexec_read, hst, xbUnBoolPre, bind_assoc]
  simp [S_BOOL, S_INT, jexec_bind]

section
variable [G : EngineGS]

theorem xtr_xorRax1 {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {p : Prop} :
    XTr ε I q s (ALUI ALU_XOR 1 RAX 1) R (fun g => p ∧ xbBool (g .GPR)[RAX]!)
      (fun g => p ∧ xbBool (g .GPR)[RAX]!) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hAf.1, ?_⟩ HR
  have hb := hAf.2
  simp only [hgpr]; xjget
  unfold xbBool V_TRUE V_FALSE at *
  rcases hb with h | h <;> simp only [RAX] at h <;> rw [h] <;> decide

section
variable [HG : HeapGS]

/-- **`NEG`/`NOT`/… with bool feedback**: guard a bool and flip it. -/
theorem xwp_unBool {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op : Nat}
    {d : Int} {s : JS} (hst : strategy ε.i pc = S_BOOL) (hd1 : 1 ≤ d) (hd : st.length = d.toNat)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hpk : (d - 1).toNat < s.pkind.length)
    (hnv : s.virt = false → st.length ≤ s.pb) (hc : XCF ε.i q s (jexec (genUnop pc op d) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genUnop pc op d) ε.i s).2 d.toNat -∗
      xjKDP ε Φ q (jexec (genUnop pc op d) ε.i s).2 s ls st -∗ xtyOk s ls st -∗
      xjResP ε Φ s.pkind s.parg s.pb f ls st -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [jexec_genUnop_bool hst] at hc ⊢
  have hk : (d - 1).toNat < st.length := by omega
  have e : d.toNat = (d - 1).toNat + 1 := by omega
  rw [e]
  refine xwp_tyStore (kb := (d - 1).toNat)
    (P := fun _ => s.stype.getD (d - 1).toNat 0 = AT_BOOL → xbBool st[(d - 1).toNat])
    (Q := fun g => xbBool st[(d - 1).toNat] ∧ xbBool (g .GPR)[RAX]!)
    (fun hN => ?_)
    (XAp.bind (xap_loadStack _ _) fun _ => XAp.bind (xap_guardBool _ _) fun _ => by xap)
    ((XPk.bind (XPk.of_tk (xtk_loadStack _ _)) fun _ => XPk.bind (xpk_guardBool _ _) fun _ =>
      XPk.of_tk (by xtk)) ε.i s) ?_ (fun g h => xb_valOk_bool h.2) (fun g h _ => h.2)
    (by decide) ?_ (by simp) (by omega) hk hpk hnv hq hr hrip hls hs hc
  · unfold xbUnBoolPre
    refine XTr.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_guardBool _ _) fun _ => by xap) (xtr_loadStack (Φ0 := Φ) (ls := ls) (st := st)
      (rd := RAX) (k := d - 1) (by simp) (Or.inl (by decide)) (fun _ _ _ h => h) (fun _ h => h) hnv
      hls (by omega) hk hN) ?_
    refine XTr.bind (xap_guardBool _ _) (fun _ => by xap) (XTr.conseq (xtr_guardBool (k := d - 1)
      (A := fun g => (g .GPR)[RAX]! = st[(d - 1).toNat]) ?_) ?_ (fun g h => h)) ?_
    · intro f g hfg h; rw [hfg RAX (by decide) (by decide)]; exact h
    · have e1 := xtk_loadStack RAX (d - 1) ε.i s
      simp only [xbTys, Prod.mk.injEq] at e1
      rintro g ⟨hP, hv⟩; exact ⟨hv, fun h => hv ▸ hP (e1.1 ▸ h)⟩
    refine XTr.conseq (xtr_xorRax1 (p := xbBool st[(d - 1).toNat])) ?_ (fun g h => h)
    rintro g ⟨hv, hb⟩; exact ⟨hv ▸ hb, hb⟩
  · intro g hQ ha
    unfold xbUnBoolPre
    exact XTyM.bind (XTyM.of_tk (xtk_loadStack _ _)) (fun _ =>
      XTyM.bind (xtym_guardBoolT hk hQ.1) fun _ => XTyM.of_tk (by xtk)) ε.i s ha
  · intro hB; intro h; exact hB _ (List.getElem?_eq_getElem hk) h

theorem xap_xbUnIntOp (op : Nat) : XAp (xbUnIntOp op) := by
  unfold xbUnIntOp xbUnIntCore setBool boxBool boxInt; xap

theorem xtk_xbUnIntOp (op : Nat) : XTk (xbUnIntOp op) := by
  unfold xbUnIntOp xbUnIntCore setBool boxBool boxInt; xtk

theorem xtr_xbUnIntOp {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I : Regs → Prop} {op : Nat} :
    XTr ε I q s (xbUnIntOp op) R (fun _ => True)
      (fun g => (op = Op.NOT → xbBool (g .GPR)[RAX]!) ∧ (op ≠ Op.NOT → IsNum (g .GPR)[RAX]!)) := by
  have F : XFr [RAX, T0] (fun _ => True) := fun _ _ _ h => h
  unfold xbUnIntOp
  split
  · rename_i h
    refine XTr.bind (xap_TEST _ _ _) (fun _ => by unfold setBool boxBool; xap) (xtr_raxop (by simp) (F.mono (by simp))) ?_
    exact XTr.conseq (xtr_setBool (by simp) F) (fun _ h => h) (fun _ hg => ⟨fun _ => hg.2, fun hn => absurd h hn⟩)
  rename_i h
  refine XTr.bind (S := fun _ => True) ?_ ?_ ?_ ?_
  · unfold xbUnIntCore; xap
  · intro _; unfold boxInt; xap
  rotate_left
  · exact XTr.conseq (xtr_boxInt F) (fun _ h => h) (fun g hg => ⟨fun hn => absurd hn h, fun _ => hg.2⟩)
  unfold xbUnIntCore
  split
  · refine XTr.bind (xap_TEST _ _ _) (fun _ => by xap) (xtr_raxop (by simp) (F.mono (by simp))) ?_
    refine XTr.bind (xap_deoptIf _) (fun _ => by xap) (xtr_deoptT (by decide)) ?_
    refine XTr.bind (xap_NEG _ _) (fun _ => by xap) (xtr_raxop (by simp) (F.mono (by simp))) ?_
    exact xtr_deoptT (by decide)
  split
  · refine XTr.bind (xap_ALUI _ _ _ _) (fun _ => by xap) ?_ (xtr_deoptT (by decide))
    split <;> exact xtr_raxop (by simp) (F.mono (by simp))
  split
  · exact xtr_raxop (by simp) (F.mono (by simp))
  · exact XTr.nocode (by simp)

/-- **`NEG`/`NOT`/`INC`/`DEC`/`BNOT` with int feedback.** -/
theorem xwp_unInt {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op : Nat}
    {d : Int} {s : JS} (hst : strategy ε.i pc = S_INT) (hd1 : 1 ≤ d) (hd : st.length = d.toNat)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hpk : (d - 1).toNat < s.pkind.length)
    (hnv : s.virt = false → st.length ≤ s.pb) (hc : XCF ε.i q s (jexec (genUnop pc op d) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genUnop pc op d) ε.i s).2 d.toNat -∗
      xjKDP ε Φ q (jexec (genUnop pc op d) ε.i s).2 s ls st -∗ xtyOk s ls st -∗
      xjResP ε Φ s.pkind s.parg s.pb f ls st -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [jexec_genUnop_int hst] at hc ⊢
  have hk : (d - 1).toNat < st.length := by omega
  have e : d.toNat = (d - 1).toNat + 1 := by omega
  rw [e]
  refine xwp_tyStore (kb := 0) (P := fun _ => True)
    (Q := fun g => (op = Op.NOT → xbBool (g .GPR)[RAX]!) ∧ (op ≠ Op.NOT → IsNum (g .GPR)[RAX]!))
    (fun hN => ?_)
    (XAp.bind (xap_loadStack _ _) fun _ => XAp.bind (xap_guardInt _ _) fun _ => xap_xbUnIntOp op)
    ((XPk.bind (XPk.of_tk (xtk_loadStack _ _)) fun _ => XPk.bind (xpk_guardInt _ _) fun _ =>
      XPk.of_tk (xtk_xbUnIntOp op)) ε.i s) ?_
    (fun g h => ?_) (fun g h ht => ?_) (by split <;> decide) (fun _ => trivial) (by simp) (by omega) hk
    hpk hnv hq hr hrip hls hs hc
  · unfold xbUnIntPre
    refine XTr.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_guardInt _ _) fun _ => xap_xbUnIntOp op)
      (xtr_loadStack (Φ0 := Φ) (ls := ls) (st := st) (rd := RAX) (k := d - 1) (by simp)
        (Or.inl (by decide)) (fun _ _ _ h => h) (fun _ h => h) hnv hls (by omega) hk hN) ?_
    refine XTr.bind (xap_guardInt _ _) (fun _ => xap_xbUnIntOp op)
      (XTr.conseq (xtr_guardInt (k := d - 1) (A := fun _ => True) (Or.inl rfl) (fun _ _ _ h => h))
        (fun _ _ => trivial) (fun _ _ => trivial)) xtr_xbUnIntOp
  · intro g _ ha
    unfold xbUnIntPre
    exact XTyM.bind (XTyM.of_tk (xtk_loadStack _ _)) (fun _ =>
      XTyM.bind (xtym_guardInt RAX hk) fun _ => XTyM.of_tk (xtk_xbUnIntOp op)) ε.i s ha
  · by_cases hn : op = Op.NOT
    · exact xb_valOk_bool (h.1 hn)
    · exact xb_valOk_num (h.2 hn)
  · by_cases hn : op = Op.NOT
    · exact h.1 hn
    · rw [if_neg hn] at ht; exact absurd ht (by decide)

end
end

end SafeJIT.X86.Jit
