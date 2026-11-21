import SafeJITX86.Jit.XOpCall
import SafeJITX86.Jit.XBinTyped
import SafeJITX86.Jit.Intf.XOps2

set_option linter.unusedSectionVars false

/-! # x86 JIT: conditional jumps

The `spec_holds` proof of `xwp_CJ` (`Jit/Intf/XOps2.lean`): `JMP_IF_FALSE`/`JMP_IF_TRUE` on a
boolean (guard, compare with `false`), an integer (guard, test), or any value (`rt_truthy`). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xo_ex_CJ {pc op : Nat} {d : Int} {i : JIn} {s : JS}
    (hop : op = Sep.Op.JMP_IF_FALSE ∨ op = Sep.Op.JMP_IF_TRUE) (hfb : fbAt i pc ≠ 0) :
    (jexec (genInsn pc op d) i s).2 = (jexec (genCondJump pc op d (i.fc.u16 (pc + 1))) i s).2 := by
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [genInsn, jexec_bind, hrd]
  rcases hop with rfl | rfl
  all_goals simp +decide [hfb, jexec_bind, jexec_map]

/-- The condition code of the jump. -/
def xoCC (op : Nat) : Nat := if op = Sep.Op.JMP_IF_TRUE then CC_NE else CC_E

theorem xo_ex_CJ_bool {pc op t : Nat} {d : Int} {i : JIn} {s : JS}
    (h : strategy i pc = S_BOOL ∨ s.stype.getD (d - 1).toNat 0 = AT_BOOL) :
    (jexec (genCondJump pc op d t) i s).2 = (jexec ((do
      loadStack RDI (d - 1); guardBool RDI (d - 1); ALU ALU_CMP 1 RDI R_FALSE : JM Unit) >>= fun _ =>
      jumpToPcIf (some (xoCC op)) t) i s).2 := by
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [genCondJump, jexec_bind, hrd, xoCC, stypeAt, loadStack, stackOff, jexec_LOAD, jexec_map, jexec_get]
  rw [if_pos (by simpa using h)]
  simp [jexec_bind]

theorem xo_ex_CJ_int {pc op t : Nat} {d : Int} {i : JIn} {s : JS}
    (h : ¬ (strategy i pc = S_BOOL ∨ s.stype.getD (d - 1).toNat 0 = AT_BOOL)) (hi : strategy i pc = S_INT) :
    (jexec (genCondJump pc op d t) i s).2 = (jexec ((do
      loadStack RDI (d - 1); guardInt RDI (d - 1); TEST 0 RDI RDI : JM Unit) >>= fun _ =>
      jumpToPcIf (some (xoCC op)) t) i s).2 := by
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [genCondJump, jexec_bind, hrd, xoCC, stypeAt, loadStack, stackOff, jexec_LOAD, jexec_map, jexec_get]
  rw [if_neg (by simpa using h), if_pos hi]
  simp [jexec_bind]

theorem xo_ex_CJ_gen {pc op t : Nat} {d : Int} {i : JIn} {s : JS}
    (h : ¬ (strategy i pc = S_BOOL ∨ s.stype.getD (d - 1).toNat 0 = AT_BOOL)) (hi : strategy i pc ≠ S_INT) :
    (jexec (genCondJump pc op d t) i s).2 = (jexec (loadStack RDI (d - 1) >>= fun _ =>
      callHelper H_TRUTHY >>= fun _ => (MOVZX8 RAX RAX >>= fun _ => TEST 0 RAX RAX) >>= fun _ =>
      jumpToPcIf (some (xoCC op)) t) i s).2 := by
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [genCondJump, jexec_bind, hrd, xoCC, stypeAt, loadStack, stackOff, jexec_LOAD, jexec_map, jexec_get]
  rw [if_neg (by simpa using h), if_neg hi]
  simp [jexec_bind]

section
variable [G : EngineGS]

theorem xo_tr_boolcmp {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop}
    (hA : XFr [T0] A) :
    XTr ε q s (do MOV T0 RDI; ALU ALU_XOR 1 T0 R_FALSE; ALUI ALU_CMP 1 T0 2 : JM Unit) R A
      (fun g => A g ∧ (g .CF = 1#1 ↔ ((g .GPR)[RDI]! ^^^ V_FALSE).toNat < 2)) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  have h15 := hr.2.2.2.2.2.2.2
  simp only [R_FALSE, R15] at h15
  simp only [hcf, hgpr]; xjget
  rw [h15]
  rw [show ∀ b : Bool, (BitVec.ofBool b = 1#1 ↔ b = true) from by decide]
  simp [BitVec.usubOverflow]

theorem xo_tr_guardBool {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {k : Int}
    (hA : XFr [T0] A) :
    XTr ε q s (guardBool RDI k) R
      (fun g => A g ∧ (s.stype.getD k.toNat 0 = AT_BOOL → xbBool (g .GPR)[RDI]!))
      (fun g => A g ∧ xbBool (g .GPR)[RDI]!) := by
  have hA' : XFr [T0] (fun g => A g ∧ (s.stype.getD k.toNat 0 = AT_BOOL → xbBool (g .GPR)[RDI]!)) :=
    XFr.and_reg (r := RDI) (p := fun v => s.stype.getD k.toNat 0 = AT_BOOL → xbBool v) hA
      (by decide) (by decide)
  by_cases h : s.stype.getD k.toNat 0 = AT_BOOL
  all_goals have h' := h; rw [List.getD_eq_getElem?_getD] at h'
  · exact XTr.of_eq (m' := (pure () : JM Unit)) (by simp [guardBool, stypeAt, jexec_bind, h'])
      (XTr.conseq (XTr.nocode (by simp)) (fun _ h => h) (fun _ hg => ⟨hg.1, hg.2 h⟩))
  refine XTr.of_eq (m' := (do MOV T0 RDI; ALU ALU_XOR 1 T0 R_FALSE; ALUI ALU_CMP 1 T0 2 : JM Unit) >>= fun _ =>
      deoptIf (some CC_AE) >>= fun _ => refine k AT_BOOL)
    (by simp [guardBool, stypeAt, jexec_bind, h']) ?_
  refine XTr.bind (by xap) (fun _ => by xap) (xo_tr_boolcmp (A := fun g => A g ∧ _) hA') ?_
  refine XTr.bind (xap_deoptIf _) (fun _ => by xap) (xtr_deoptIf (by decide) ?_) ?_
  · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2⟩ =>
      ⟨hA'.stab f g hg hz hs hp hc ho hm h1, by rw [hc, hg]; exact h2⟩
  refine XTr.conseq (XTr.nocode (jexec_refine_buf ..)) (fun _ h => h) ?_
  rintro g ⟨⟨hAg, hc⟩, hn⟩
  exact ⟨hAg.1, xb_bool_of_xor (hc.1 (xb_cf_one hn))⟩

theorem xo_tr_cmpFalse {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} (hA : XFr [] A) :
    XTr ε q s (ALU ALU_CMP 1 RDI R_FALSE) R A A := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := []) hr hcfg hgpr (fun _ _ _ => rfl) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

theorem xo_tr_testRDI {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} (hA : XFr [] A) :
    XTr ε q s (TEST 0 RDI RDI) R A A := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := []) hr hcfg hgpr (fun _ _ _ => rfl) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

theorem xo_tr_zxtest {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} (hA : XFr [RAX] A) :
    XTr ε q s (do MOVZX8 RAX RAX; TEST 0 RAX RAX : JM Unit) R A A := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

theorem xo_tr_tagcmp {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} (hA : XFr [T0] A) :
    XTr ε q s (do tagOf RDI; ALUI ALU_CMP 0 T0 TAG_INT : JM Unit) R A A := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

theorem xo_tr_movsxd {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} (hA : XFr [RDI] A) :
    XTr ε q s (MOVSXD RDI RDI) R A A := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RDI]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

theorem xo_tr_guardInt {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {k : Int}
    (hA : XFr [T0, RDI] A) : XTr ε q s (guardInt RDI k) R A A := by
  have hA1 : XFr [RDI] A := hA.mono (by simp)
  by_cases h : s.stype[k.toNat]?.getD 0 = AT_INT
  · exact XTr.of_eq (m' := MOVSXD RDI RDI) (by simp [guardInt, stypeAt, jexec_bind, h]) (xo_tr_movsxd hA1)
  refine XTr.of_eq (m' := (do tagOf RDI; ALUI ALU_CMP 0 T0 TAG_INT : JM Unit) >>= fun _ =>
      deoptIf (some CC_NE) >>= fun _ => refine k AT_INT >>= fun _ => MOVSXD RDI RDI)
    (by simp [guardInt, stypeAt, jexec_bind, h]) ?_
  refine XTr.bind (by xap) (fun _ => by xap) (xo_tr_tagcmp (hA.mono (by simp))) ?_
  refine XTr.bind (xap_deoptIf _) (fun _ => by xap)
    (XTr.conseq (xtr_deoptIf (by decide) hA.stab) (fun _ h => h) (fun _ h => h.1)) ?_
  refine XTr.bind (xap_refine _ _) (fun _ => by xap) (XTr.nocode (jexec_refine_buf ..)) ?_
  exact xo_tr_movsxd hA1

end

section
variable [G : EngineGS] [HG : HeapGS]
set_option maxRecDepth 100000

theorem xo_wp_jumpToPcIfL_head {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {c t : Nat} {E : CoPset}
    {Φ : Byte → IP} {f : Regs} (hc16 : c < 16)
    (hc : XCF ε.i q s (jexec (jumpToPcIf (some c) t) ε.i s).2) (hs : XStB s)
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hlen : (compile ε.i).buf.length < 2 ^ 31)
    (hlab : xjLab ε.i t < 2 ^ 31) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length) (hjh : xjHead ε.i s t) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      ▷ ((∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (xjDest ε.i s t) ∧
            (¬ xjHead ε.i s t → 0 ≤ (xjLoopEnd ε.i).pcMap.getD t (-1))⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (jexec (jumpToPcIf (some c) t) ε.i s).2.buf.length⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hcfg := hr.1
  rw [xb_jexec_jumpToPcIf_head _ _ _ _ hjh] at hc ⊢
  have hj := XCF.seg (bs := [0x0f, 128#8 ||| BitVec.ofNat 8 c] ++ le32 (relTo (s.buf.length + 2)
    (s.head.getD t (-1)).toNat)) hc rfl rfl rfl hs (by simp)
  have hlt := (hc.2 (s.buf.length + 5) (by omega) (by simp [le32])).1
  have hd : xjDest ε.i s t = (s.head.getD t (-1)).toNat := if_pos hjh
  have hhb := hs.2.2 t
  have hh0 := hjh.1
  have hh : (s.head.getD t (-1)).toNat < 2 ^ 31 := by omega
  iintro #Hc HR HK
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [BitVec.reduceOr] at hj
    xjstep Hc hj
    have hr' := xb_regs_same hr hcfg hgpr
    split at hrip
    · icases HK with ⟨HJ, -⟩
      iapply HJ $$ %f %⟨hr', by
        rw [hrip, hd, show s.buf.length + 6 = s.buf.length + 2 + 4 by omega, xb_jpc_rel _ (by omega) hh],
        fun h => absurd hjh h⟩ HR
    · icases HK with ⟨-, HK⟩
      iapply HK $$ %f %⟨hr', by simp [hrip, le32]⟩ HR

theorem xo_wp_jumpToPcIfL_fix {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {c t : Nat} {E : CoPset}
    {Φ : Byte → IP} {f : Regs} (hc16 : c < 16)
    (hc : XCF ε.i q s (jexec (jumpToPcIf (some c) t) ε.i s).2) (hs : XStB s)
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hlen : (compile ε.i).buf.length < 2 ^ 31)
    (hlab : xjLab ε.i t < 2 ^ 31) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length) (hjh : ¬ xjHead ε.i s t) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      ▷ ((∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (xjDest ε.i s t) ∧
            (¬ xjHead ε.i s t → 0 ≤ (xjLoopEnd ε.i).pcMap.getD t (-1))⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (jexec (jumpToPcIf (some c) t) ε.i s).2.buf.length⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hcfg := hr.1
  rw [xb_jexec_jumpToPcIf _ _ _ _ hjh] at hc ⊢
  have hd : xjDest ε.i s t = xjLab ε.i t := if_neg hjh
  obtain ⟨hpm, hj⟩ := xb_seg_fix hc hs
  have hlt := (hc.2 (s.buf.length + 5) (by omega) (by simp)).1
  iintro #Hc HR HK
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [BitVec.reduceOr] at hj
    xjstep Hc hj
    have hr' := xb_regs_same hr hcfg hgpr
    split at hrip
    · icases HK with ⟨HJ, -⟩
      iapply HJ $$ %f %⟨hr', by
        rw [hrip, hd, show s.buf.length + 6 = s.buf.length + 2 + 4 by omega, xb_jpc_rel _ (by omega) hlab],
        fun _ => hpm⟩ HR
    · icases HK with ⟨-, HK⟩
      iapply HK $$ %f %⟨hr', by simp [hrip, le32]⟩ HR

/-- `xwp_jumpToPcIf` with the continuations under a later. -/
theorem xo_wp_jumpToPcIfL {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {c t : Nat} {E : CoPset}
    {Φ : Byte → IP} {f : Regs} (hc16 : c < 16)
    (hc : XCF ε.i q s (jexec (jumpToPcIf (some c) t) ε.i s).2) (hs : XStB s)
    (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hlen : (compile ε.i).buf.length < 2 ^ 31)
    (hlab : xjLab ε.i t < 2 ^ 31) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      ▷ ((∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (xjDest ε.i s t) ∧
            (¬ xjHead ε.i s t → 0 ≤ (xjLoopEnd ε.i).pcMap.getD t (-1))⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (jexec (jumpToPcIf (some c) t) ε.i s).2.buf.length⌝ -∗ R -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  by_cases hjh : xjHead ε.i s t
  · exact xo_wp_jumpToPcIfL_head hc16 hc hs hfit hlen hlab hr hrip hjh
  · exact xo_wp_jumpToPcIfL_fix hc16 hc hs hfit hlen hlab hr hrip hjh

/-- **The end of a conditional jump**: a prefix `pre` (loads, guards, comparison), then the jump to
`t` with the condition entry popped either way. -/
theorem xo_wp_cjT {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {v : BitVec 64}
    {q cc t : Nat} {s : JS} {pre : JM Unit} {P Q : Regs → Prop}
    (hm : 8 * ε.N ≤ 0x800000 → XTr ε q s pre (xjRes ε Φ ls (st ++ [v])) P Q) (ha : XAp pre)
    (hty : ∀ g, Q g → xbAl ls (st ++ [v]) s → XTyW ls (st ++ [v]) s (jexec pre ε.i s).2)
    (hP : (s.stype.getD st.length 0 = AT_BOOL → xbBool v) → P f)
    (hcc : cc < 16) (hdep : ε.i.fc.depthAt t = st.length) (hlab : xjLab ε.i t < 2 ^ 31)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStB s)
    (hc : XCF ε.i q s (jexec (pre >>= fun _ => jumpToPcIf (some cc) t) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKD ε Φ q (jexec (pre >>= fun _ => jumpToPcIf (some cc) t) ε.i s).2 ls (st ++ [v]) -∗
      xjKF ε Φ (jexec (pre >>= fun _ => jumpToPcIf (some cc) t) ε.i s).2 st.length -∗
      ▷ xjKJ ε Φ t s.head -∗ xtyOk s ls (st ++ [v]) -∗ xjRes ε Φ ls (st ++ [v]) -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  obtain ⟨c1, c2⟩ := XCF.bind ha (fun _ => xap_jumpToPcIf _ _) hc
  rw [jexec_bind]
  have x2 := xap_jumpToPcIf cc t ε.i (jexec pre ε.i s).2
  have k2 := xtk_jumpToPcIf (some cc) t ε.i (jexec pre ε.i s).2
  have x1 := ha ε.i s
  generalize hs1 : (jexec pre ε.i s).2 = s1 at c1 c2 x1 x2 k2 hty ⊢
  have hs1B : XStB s1 := x1.stB hs
  iintro #Hx HKD HKF HKJ Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  ihave %hal := xb_ty_al $$ Hty
  ihave %hB := xb_ty_bool (k := st.length) (v := v) (by simp) $$ Hty
  have T := hm hN ε.msk Φ f (by rw [hs1]; exact c1) hs hfit hlen hq hr hrip (hP hB)
  rw [hs1] at T
  iapply T $$ Hc HR
  isplit
  · iapply (xb_kd rfl x2) $$ HKD
  iintro %g %⟨hrg, hripg, hQ⟩ HR
  iapply (xo_wp_jumpToPcIfL (R := xjRes ε Φ ls (st ++ [v])) hcc c2 hs1B hfit hlen hlab hrg hripg) $$ Hc HR
  inext
  isplit
  · iintro %g' %⟨hrg', hripg', hpm⟩ HR
    ihave HR := xb_res_pop (k := st.length) (by simp) $$ HR
    rw [show (st ++ [v]).take st.length = st by simp]
    ihave Hty := xb_ty_W (hty g hQ hal) $$ Hty
    ihave L := xtyOk_ltV $$ Hty
    unfold xjKJ
    iapply HKJ $$ %s1 %g' %ls %_ %⟨hs1 ▸ x1.head, hrg', hripg', hls, hdep, hpm⟩ L HR
    inext; iexact HVC
  · iintro %g' %⟨hrg', hripg'⟩ HR
    ihave HR := xb_res_pop (k := st.length) (by simp) $$ HR
    ihave Hty := xb_ty_W ((hty g hQ hal).trans (XTyW.of_tys k2)) $$ Hty
    ihave Hty := xb_ty_pop st.length $$ Hty
    rw [show (st ++ [v]).take st.length = st by simp]
    unfold xjKF
    iapply HKF $$ %g' %ls %_ %⟨hrg', hripg', hls, by simp⟩ Hty HR
    inext; iexact HVC


theorem xo_truthy_hspec [SafeJIT.Holds rt_truthy_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {n : Nat} :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn 2 → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * 0 ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 0)) 0 -∗
        rtWorld -∗ joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 4))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + 4)) (.own 1) rwPerm (g .GPR) (fun _ => iprop(
          True ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 0)) 0 ∗ rtWorld ∗ joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg _ _ _
  have e7 : (g .GPR)[7]! = (f .GPR)[7]! := by
    rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ (by simp only [RSP]; omega)
  have M := rt_truthy_spec (E := ε.msk) (Φ := Φ) (ra := jpc ε.B (n + 4)) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) hcfg (by rw [hrip]; rfl) rfl
  rw [e7] at M
  iintro #HC #HΦ #Ha Hs HW HJ Hra HK
  iapply M $$ HC Ha HW Hra
  iintro %f' %hret ⟨-, HW⟩ Hra
  iapply HK $$ %f' %hret [Hs HW HJ] Hra
  isplitr; · itrivial
  iframe

variable [SafeJIT.Holds rt_truthy_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

spec_holds xwp_CJ := by
  have hk1 : (((st ++ [v]).length : Nat) : Int) - 1 = (st.length : Int) := by simp
  have hkn : (st.length : Int).toNat = st.length := by simp
  have hk : st.length < (st ++ [v]).length := by simp
  have hgv : (st ++ [v])[st.length] = v := by simp
  have hcc : xoCC op < 16 := by unfold xoCC; split <;> decide
  rw [xo_ex_CJ hop hfb] at hc ⊢
  by_cases hb : strategy ε.i pc = S_BOOL ∨ s.stype.getD ((((st ++ [v]).length : Nat) : Int) - 1).toNat 0 = AT_BOOL
  · rw [xo_ex_CJ_bool hb] at hc ⊢
    rw [hk1] at hc ⊢
    iintro #Hx HKD HKF HKJ Hty HR HVC
    iapply (xo_wp_cjT (P := fun _ => s.stype.getD st.length 0 = AT_BOOL → xbBool v)
      (Q := fun g => (g .GPR)[RDI]! = v ∧ xbBool (g .GPR)[RDI]!) ?_ (XAp.bind (xap_loadStack _ _) fun _ => XAp.bind (xap_guardBool _ _) fun _ => xap_ALU _ _ _ _)
      ?_ id hcc hd hlab hq hr hrip hls hs.stB hc) $$ Hx HKD HKF HKJ Hty HR HVC
    · intro hN
      have e1 : (jexec (loadStack RDI (st.length : Int)) ε.i s).2.stype = s.stype :=
        congrArg (·.1) (xtk_loadStack RDI _ ε.i s)
      refine XTr.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_guardBool _ _) fun _ => xap_ALU _ _ _ _)
        (xtr_loadStack (A := fun _ => s.stype.getD st.length 0 = AT_BOOL → xbBool v) (by simp)
          (fun _ _ _ h => h) hls (by omega) (by simp) hN) ?_
      refine XTr.bind (xap_guardBool _ _) (fun _ => xap_ALU _ _ _ _) ?_
        (xo_tr_cmpFalse (A := fun g => (g .GPR)[RDI]! = v ∧ xbBool (g .GPR)[RDI]!)
          (fun f g hfg ⟨h1, h2⟩ => by
            have e := hfg RDI (by decide) (by simp); exact ⟨e.trans h1, e ▸ h2⟩))
      refine XTr.conseq (xo_tr_guardBool (k := (st.length : Int)) (A := fun g => (g .GPR)[RDI]! = v)
        (fun f g hfg h => (hfg RDI (by decide) (by decide)).trans h)) ?_ ?_
      · rintro g ⟨h1, h2⟩
        have h2' : (g .GPR)[RDI]! = v := by rw [h2]; simp
        refine ⟨h2', fun h => ?_⟩
        rw [h2']; apply h1; simpa [e1] using h
      · rintro g ⟨h1, h2⟩; exact ⟨h1, h2⟩
    · rintro g ⟨h1, h2⟩ hal
      rw [h1] at h2
      refine XTyM.bind (XTyM.of_tk (xtk_loadStack _ _)) (fun _ => XTyM.bind ?_
        (fun _ => XTyM.of_tk (by xtk))) ε.i s hal
      exact xtym_guardBool RDI (by simp) fun w hw => by
        rw [hkn] at hw; simp at hw; exact hw ▸ h2
  by_cases hi : strategy ε.i pc = S_INT
  · rw [xo_ex_CJ_int hb hi] at hc ⊢
    rw [hk1] at hc ⊢
    iintro #Hx HKD HKF HKJ Hty HR HVC
    iapply (xo_wp_cjT (P := fun _ => True) (Q := fun _ => True) ?_ (XAp.bind (xap_loadStack _ _) fun _ => XAp.bind (xap_guardInt _ _) fun _ => xap_TEST _ _ _)
      ?_ (fun _ => trivial) hcc hd hlab hq hr hrip hls hs.stB hc) $$ Hx HKD HKF HKJ Hty HR HVC
    · intro hN
      refine XTr.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_guardInt _ _) fun _ => xap_TEST _ _ _)
        (XTr.conseq (xtr_loadStack (A := fun _ => True) (by simp) (fun _ _ _ h => h) hls (by omega)
          (by simp) hN) (fun _ h => h) (fun _ _ => trivial)) ?_
      refine XTr.bind (xap_guardInt _ _) (fun _ => xap_TEST _ _ _)
        (xo_tr_guardInt (fun _ _ _ h => h)) (xo_tr_testRDI (fun _ _ _ h => h))
    · intro g _ hal
      exact XTyM.bind (XTyM.of_tk (xtk_loadStack _ _)) (fun _ => XTyM.bind
        (xtym_guardInt RDI (by simp)) (fun _ => XTyM.of_tk (by xtk))) ε.i s hal
  · rw [xo_ex_CJ_gen hb hi] at hc ⊢
    rw [hk1] at hc ⊢
    have xa3 : XAp ((MOVZX8 RAX RAX >>= fun _ => TEST 0 RAX RAX) >>= fun _ =>
        jumpToPcIf (some (xoCC op)) (ε.i.fc.u16 (pc + 1))) :=
      XAp.bind (XAp.bind (xap_emit _ _ _ _ _ _ _) fun _ => xap_TEST _ _ _) fun _ => xap_jumpToPcIf _ _
    obtain ⟨c1, c23⟩ := XCF.bind (xap_loadStack _ _) (fun _ => XAp.bind (xap_callHelper _) fun _ => xa3) hc
    obtain ⟨c2, c3⟩ := XCF.bind (xap_callHelper _) (fun _ => xa3) c23
    rw [jexec_bind, jexec_bind]
    generalize hs1 : (jexec (loadStack RDI (st.length : Int)) ε.i s).2 = s1 at c1 c2 c3 ⊢
    have x1 : XExt s s1 := hs1 ▸ xap_loadStack RDI _ ε.i s
    have k1 : xbTys s1 = xbTys s := hs1 ▸ xtk_loadStack RDI _ ε.i s
    have e2 : (jexec (callHelper H_TRUTHY) ε.i s1).2 = { s1 with buf := s1.buf ++ xjCallB 2 } :=
      congrArg Prod.snd (jexec_callHelper 2 (by decide) ε.i s1)
    have k2 : xbTys (jexec (callHelper H_TRUTHY) ε.i s1).2 = xbTys s1 := xtk_callHelper _ ε.i s1
    have x2 := xap_callHelper H_TRUTHY ε.i s1
    generalize hs2 : (jexec (callHelper H_TRUTHY) ε.i s1).2 = s2 at c2 c3 e2 k2 x2 ⊢
    have hs1B : XStB s1 := x1.stB hs.stB
    have hs2B : XStB s2 := x2.stB hs1B
    have hj2 : JSeg (compile ε.i).buf s1.buf.length (xjCallB 2) :=
      c2.seg (by rw [e2]) (by rw [e2]) (by rw [e2]) hs1B (by simp [xjCallB])
    have hl2 : s2.buf.length = s1.buf.length + 4 := by rw [e2]; simp [xjCallB]
    iintro #Hx HKD HKF HKJ Hty HR HVC
    ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
    obtain ⟨hin, hfit, hEe, hnj⟩ := hx
    have hlen := hin.2.2.2.2.2.2.2
    ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
    have T := xtr_loadStack (A := fun _ => True) (Φ0 := Φ) (q := q) (s := s) (rd := RDI) (k := (st.length : Int)) (ls := ls) (st := st ++ [v]) (ε := ε) (by simp)
      (fun _ _ _ h => h) hls (by omega) (by simp) hN ε.msk Φ f (by rw [hs1]; exact c1) hs.stB
      hfit hlen hq hr hrip trivial
    rw [hs1] at T
    iapply T $$ Hc HR
    isplit
    · iapply (xb_kd rfl (x2.trans (xa3 ε.i s2))) $$ HKD
    iintro %f1 %⟨hr1, hrip1, -, h7⟩ HR
    have h7' : (f1 .GPR)[RDI]! = v := by rw [h7]; simp
    ihave ⟨#Vv, HR⟩ := xb_res_val (k := st.length) hk $$ HR
    have hW0 : 0 + 8 ≤ xjW ε := by unfold xjW vcW vcR; omega
    iapply (xo_wp_callR (ε := ε) (Φ := Φ) (ls := ls) (st := st ++ [v]) (h := 2) (W := 0)
      (Q := iprop(□ valOk (f1 .GPR)[7]!)) (Q2 := fun _ => iprop(True)) (by decide) hW0 xo_truthy_hspec hr1 hrip1 hj2) $$ Hx [] HR
    · rw [show (7 : Nat) = RDI from rfl, h7']; rw [hgv]; iexact Vv
    iintro !> %f2 %⟨hr2, hrip2⟩ - HR
    ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st ++ [v]) (k2.trans k1)) $$ Hty
    iapply (xo_wp_cjT (s := s2) (P := fun _ => True) (Q := fun _ => True)
      (fun _ => xo_tr_zxtest (fun _ _ _ h => h)) (XAp.bind (xap_emit _ _ _ _ _ _ _) fun _ => xap_TEST _ _ _)
      (fun _ _ _ => XTyW.of_tys ((by xtk : XTk (MOVZX8 RAX RAX >>= fun _ => TEST 0 RAX RAX)) ε.i s2))
      (fun _ => trivial) hcc hd hlab hq hr2 (by rw [hrip2, hl2]) hls hs2B c3) $$ Hx HKD HKF [HKJ] Hty HR [HVC]
    · rw [x2.head.trans x1.head]; inext; iexact HKJ
    · inext; iexact HVC

end
