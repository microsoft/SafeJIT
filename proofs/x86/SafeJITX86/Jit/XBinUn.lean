import SafeJITX86.Jit.XBinTyped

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

theorem jexec_genUnop_bool {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hst : strategy i pc = S_BOOL) :
    (jexec (genUnop pc op d) i s).2 =
      (jexec (xbUnBoolPre (d - 1) >>= fun _ => storeStack RAX (d - 1) AT_BOOL) i s).2 := by
  simp only [genUnop, jexec_bind, jexec_read, hst, xbUnBoolPre, bind_assoc]
  simp [S_BOOL, S_INT, jexec_bind]

section
variable [G : EngineGS]

theorem xtr_xorRax1 {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {p : Prop} :
    XTr ε q s (ALUI ALU_XOR 1 RAX 1) R (fun g => p ∧ xbBool (g .GPR)[RAX]!)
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
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hc : XCF ε.i q s (jexec (genUnop pc op d) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (genUnop pc op d) ε.i s).2 d.toNat -∗
      xjKD ε Φ q (jexec (genUnop pc op d) ε.i s).2 ls st -∗ xtyOk s ls st -∗ xjRes ε Φ ls st -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [jexec_genUnop_bool hst] at hc ⊢
  have hk : (d - 1).toNat < st.length := by omega
  have e : d.toNat = (d - 1).toNat + 1 := by omega
  rw [e]
  refine xwp_tyStore (kb := (d - 1).toNat)
    (P := fun _ => s.stype.getD (d - 1).toNat 0 = AT_BOOL → xbBool st[(d - 1).toNat])
    (Q := fun g => xbBool st[(d - 1).toNat] ∧ xbBool (g .GPR)[RAX]!)
    (fun hN => ?_)
    (XAp.bind (xap_loadStack _ _) fun _ => XAp.bind (xap_guardBool _ _) fun _ => by xap) ?_ (fun g h => xb_valOk_bool h.2) (fun g h _ => h.2)
    (by decide) ?_ (by decide) (by omega) hk hq hr hrip hls hs hc
  · unfold xbUnBoolPre
    refine XTr.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_guardBool _ _) fun _ => by xap) (xtr_loadStack (Φ0 := Φ) (ls := ls) (st := st)
      (rd := RAX) (k := d - 1) (by simp) (fun _ _ _ h => h)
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

end
end

end SafeJIT.X86.Jit
