import SafeJIT.RV.Jit.Intf.Arith
import SafeJIT.RV.Jit.Intf.Cond

set_option linter.unusedSectionVars false

/-!
# Arithmetic in JIT code

Calls of the runtime functions `rt_binop`/`rt_unop` (which use the world and native stack) and
the step proofs of the binary and unary operators.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Calls of runtime functions that use the world -/

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_callHelper.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Sep.rt_binop_spec.Stmt]
variable [Holds SafeJIT.Sep.rt_unop_spec.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

spec_holds wp_rtCall := by
  iintro #Hj #HQ R K
  ihave #Hc := jCtx_code $$ Hj
  ihave #HC := jCtx_rt $$ Hj
  ihave #HΦ := jCtx_Φ1 $$ Hj
  ihave %hsp := jCtx_sp $$ Hj
  obtain ⟨h16, hk, hnj, hgp⟩ := hsp
  have hlt : s.buf.length < (compile ε.i).buf.length :=
    (hc.2 s.buf.length (Nat.le_refl _) (by rw [callHelper_len]; omega)).1
  ihave %ht : ⌜TextPC (ipc ε.B s.buf.length)⌝ $$ [Hc]
  · unfold codeAt; icases Hc with ⟨%h, -⟩; ipureintro; exact h _ hlt
  iapply (wp_callHelper hh hr hls hs hc) $$ Hj R
  iintro !> R
  ihave ⟨Hl, HW, HJ, Hb⟩ := jResM_rt hW $$ R
  generalize hy : updX (updX x T0 (helperFn h)) RA (ipc ε.B (exec (callHelper h) ε.i s).2.buf.length) = y
  have hr1 : RegsOk ε y ls := hy ▸ (hr.upd (by decide) _).ra _
  have hy2 : y 2 = ε.x0 SP - 112 := hr1.2.1
  have hy3 : y 3 = gpAddr := by
    rw [← hgp]; exact hr1.2.2.2.2.2.2.2.2.2.1 3 (by decide) (by decide) (by decide)
  have hyx : ∀ j, j ≠ T0 → j ≠ RA → y j = x j := fun j h1 h2 => by
    rw [← hy, updX_ne _ _ _ _ h2, updX_ne _ _ _ _ h1]
  have hjeW : jeW = 64 := rfl
  have hsl : 8 * W ≤ (y 2).toNat := by rw [hy2]; rw [hjeW] at hk hW; bv_omega
  iapply (hspec y f hr1.1 hy3 (by rw [hy2]; rw [hjeW] at hk; bv_omega) hsl
    (hyx 10 (by decide) (by decide)) (hyx 11 (by decide) (by decide)) (hyx 12 (by decide) (by decide)) hnj)
    $$ HC HΦ HQ [Hl] HW HJ
  · rw [hy2]; iexact Hl
  iintro %x' %f' %⟨hcl, hfk⟩ #Hv %hP Hl HW HJ
  have e1 : y 1 = ipc ε.B (exec (callHelper h) ε.i s).2.buf.length := by
    rw [← hy]; exact updX_same _ _ _ (by decide)
  rw [e1, ipc_even ht]
  iapply K $$ %x' %f' %⟨hr1.clob hcl, hfk, hP⟩ []
  · rw [show x' A0 = x' 10 from rfl]; imodintro; iexact Hv
  iapply jRes_ofM
  iapply Hb $$ [Hl] HW HJ
  rw [hy2]; iexact Hl

omit G HG in
theorem boW_le : boW ε.nj ≤ jeW - 14 + vcW ε.nj (ε.d + 1) := by
  unfold vcW vcR; omega

omit G HG in
theorem uoW_le : uoW ε.nj ≤ jeW - 14 + vcW ε.nj (ε.d + 1) := by
  unfold vcW vcR; omega

/-- `rt_binop(a0 = op, a1, a2)`. -/
theorem wp_binopH (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hs : StW s) (hc : CF ε.i q s (exec (callHelper H_BINOP) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ □ valOk (x A1) -∗ □ valOk (x A2) -∗ jRes ε Φ ls st -∗
      ▷ (∀ x' f', ⌜RegsOk ε x' ls ∧ FKeep f f' ∧ boQ (x A0) (x A1) (x A2) (x' A0)⌝ -∗ □ valOk (x' A0) -∗ jRes ε Φ ls st -∗
        WP (AExpr.run ⟨ipc ε.B (exec (callHelper H_BINOP) ε.i s).2.buf.length, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj #Ha #Hb R K
  iapply (wp_rtCall (Q := iprop(□ valOk (x A1) ∗ □ valOk (x A2))) (P := boQ (x A0) (x A1) (x A2)) (show H_BINOP < 11 by decide) boW_le
    (fun y g h0 h3 h16 hsl h10 h11 h12 hnj => by
      iintro #HC #HΦ ⟨#Ha, #Hb⟩ Hl HW HJ K
      rw [show helperFn H_BINOP = &rt_binop#64 by decide, show x A0 = y 10 from h10.symm]
      rw [show boQ (y 10) (x A1) (x A2) = boQ (y 10) (y 11) (y 12) by rw [h11, h12]; rfl]
      iapply (rt_binop_spec (pm := ε.pm) h0 h3 h16 hsl hnj) $$ HC HΦ [] [] Hl HW HJ K
      · rw [h11, show x A1 = x 11 from rfl]; imodintro; iexact Ha
      · rw [h12, show x A2 = x 12 from rfl]; imodintro; iexact Hb)
    hr hls hs hc) $$ Hj [] R K
  isplitl []
  · iexact Ha
  · iexact Hb

/-- `rt_unop(a0 = op, a1)`. -/
theorem wp_unopH (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hs : StW s) (hc : CF ε.i q s (exec (callHelper H_UNOP) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ □ valOk (x A1) -∗ jRes ε Φ ls st -∗
      ▷ (∀ x' f', ⌜RegsOk ε x' ls ∧ FKeep f f' ∧ uoQ (x A0) (x A1) (x' A0)⌝ -∗ □ valOk (x' A0) -∗ jRes ε Φ ls st -∗
        WP (AExpr.run ⟨ipc ε.B (exec (callHelper H_UNOP) ε.i s).2.buf.length, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj #Ha R K
  iapply (wp_rtCall (Q := iprop(□ valOk (x A1))) (P := uoQ (x A0) (x A1)) (show H_UNOP < 11 by decide) uoW_le
    (fun y g h0 h3 h16 hsl h10 h11 _ hnj => by
      iintro #HC #HΦ #Ha Hl HW HJ K
      rw [show helperFn H_UNOP = &rt_unop#64 by decide, show x A0 = y 10 from h10.symm]
      rw [show uoQ (y 10) (x A1) = uoQ (y 10) (y 11) by rw [h11]; rfl]
      iapply (rt_unop_spec (pm := ε.pm) h0 h3 h16 hsl hnj) $$ HC HΦ [] Hl HW HJ K
      rw [h11, show x A1 = x 11 from rfl]; imodintro; iexact Ha)
    hr hls hs hc) $$ Hj Ha R K

end

/-! ## The generic paths of `genBinop` and `genUnop` (calling the runtime) -/

/-- The code after the call of `rt_binop` in the generic path of `genBinop`. -/
def binTail (op : Nat) (d : Int) : Option (Nat × Nat) → JM Unit
  | some (nop, t) => jumpToPcUnless (if nop = Sep.Op.JMP_IF_TRUE then BEQ else BNE) A0 S3 t
  | none => storeStack A0 (d - 2) (if isCompare op then AT_BOOL else AT_UNKNOWN)

theorem exec_genBinopG {pc op : Nat} {d : Int} {br : Option (Nat × Nat)} {i : JIn} {s : JS} (hv : s.virt = false)
    (h1 : strategy i pc ≠ S_INT) (h2 : strategy i pc ≠ S_DOUBLE) (hop : op < 2 ^ 32)
    (o1 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + (d - 2)) * 8) (o2 : ((i.fc.nlocals : Int) + (d - 2)) * 8 < 2 ^ 63)
    (o3 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + (d - 1)) * 8) (o4 : ((i.fc.nlocals : Int) + (d - 1)) * 8 < 2 ^ 63) :
    exec (genBinop pc op d br) i s =
      exec (callHelper H_BINOP >>= fun _ => binTail op d br) i { s with buf := (s.buf ++ liCode A0 op ++
        ldxCode A1 S1 (((i.fc.nlocals : Int) + (d - 2)) * 8) ++
        ldxCode A2 S1 (((i.fc.nlocals : Int) + (d - 1)) * 8)) } := by
  simp only [genBinop, exec_bind, exec_read, h1, h2, if_false, loadStack_exec, hv,
    exec_LI (show A0 < 32 by decide) (op : Int) (by omega) (by omega),
    exec_LDX (show A1 < 32 by decide) (show S1 < 32 by decide) _ o1 o2,
    exec_LDX (show A2 < 32 by decide) (show S1 < 32 by decide) _ o3 o4]
  rcases br with _ | ⟨nop, t⟩ <;> simp [binTail, List.append_assoc]

theorem isBinop_lt {op : Nat} (hb : isBinop op) : op < 2 ^ 32 := by
  unfold isBinop at hb; simp [Sep.Op.ADD, Sep.Op.SNE] at hb; omega

theorem exec_genUnopG {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hv : s.virt = false)
    (h1 : strategy i pc ≠ S_INT) (h2 : strategy i pc ≠ S_BOOL) (h3 : strategy i pc ≠ S_DOUBLE) (hop : op < 2 ^ 32)
    (o1 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + (d - 1)) * 8) (o2 : ((i.fc.nlocals : Int) + (d - 1)) * 8 < 2 ^ 63) :
    exec (genUnop pc op d) i s =
      exec (callHelper H_UNOP >>= fun _ => storeStack A0 (d - 1) (if op = Op.NOT then AT_BOOL else AT_UNKNOWN)) i
        { s with buf := s.buf ++ (liCode A0 op ++ ldxCode A1 S1 (((i.fc.nlocals : Int) + (d - 1)) * 8)) } := by
  simp only [genUnop, exec_bind, exec_read, h1, h2, h3, if_false, loadStack_exec, hv,
    exec_LI (show A0 < 32 by decide) (op : Int) (by omega) (by omega),
    exec_LDX (show A1 < 32 by decide) (show S1 < 32 by decide) _ o1 o2]
  simp [List.append_assoc]

section
open Std.Do

theorem unG_spec (op : Nat) (k : Int) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (callHelper H_UNOP >>= fun _ =>
      storeStack A0 k (if op = Op.NOT then AT_BOOL else AT_UNKNOWN)) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen

theorem binTail_spec (op : Nat) (d : Int) (br : Option (Nat × Nat)) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ binTail op d br ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  rcases br with _ | ⟨nop, t⟩
  · exact storeStack_spec _ _ _ σ
  · exact jumpToPcUnless_spec _ _ _ _ σ

theorem binG_spec (op : Nat) (d : Int) (br : Option (Nat × Nat)) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (callHelper H_BINOP >>= fun _ => binTail op d br) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [binTail_spec]

end

/-- The fused jump after `rt_binop` falls through or jumps the way of the comparison result. -/
theorem cmpDir_br {op nop : Nat} {a b r v : BitVec 64} (hv : v = V_FALSE) (hR : Bc.CmpRes op a b r) :
    (brCond (if nop = Sep.Op.JMP_IF_TRUE then BEQ else BNE) r v = true →
      Bc.CmpDir op a b (!decide (nop = Sep.Op.JMP_IF_TRUE))) ∧
    (brCond (if nop = Sep.Op.JMP_IF_TRUE then BEQ else BNE) r v = false →
      Bc.CmpDir op a b (decide (nop = Sep.Op.JMP_IF_TRUE))) := by
  subst hv
  constructor <;> intro h hF m n ha hb c hc <;> have e := hR hF m n ha hb c hc <;> subst e <;>
    by_cases hn : nop = Sep.Op.JMP_IF_TRUE <;> cases c <;>
    simp_all [brCond, Bc.boolV, Bc.vTrue, Bc.vFalse, V_FALSE, BEQ, BNE]

theorem boQ_bool {op : Nat} {a b r : BitVec 64} (hop : op < 2 ^ 32) (h : boQ (BitVec.ofInt 64 (op : Int)) a b r)
    (hc : isCompare op = true) : r = V_TRUE ∨ r = V_FALSE := by
  have e : (BitVec.ofInt 64 (op : Int)).toNat = op := by
    rw [BitVec.toNat_ofInt]; omega
  unfold isCompare at hc; simp [Op.LT, Sep.Op.SNE] at hc
  have := h.1 (by rw [e]; exact ⟨hc.1, hc.2⟩)
  unfold isBoolV at this; unfold V_TRUE V_FALSE; omega

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_callHelper.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Sep.rt_binop_spec.Stmt]
variable [Holds SafeJIT.Sep.rt_unop_spec.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

open Std.Do in
/-- The generic binary operator (calling `rt_binop`) after loading its arguments. -/
theorem wp_binGenNone {op : Nat} {a b : BitVec 64} (hop : op ≤ 26) (hr : RegsOk ε x ls)
    (h0 : x A0 = BitVec.ofInt 64 (op : Int)) (h1 : x A1 = a) (h2 : x A2 = b)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hvf : s.virt = false)
    (hc : CF ε.i q s (exec (callHelper H_BINOP >>= fun _ => binTail op ((st ++ [a, b]).length : Int) none) ε.i s).2) :
    ⊢ jCtx ε Φ -∗
      KF ε Φ (exec (callHelper H_BINOP >>= fun _ => binTail op ((st ++ [a, b]).length : Int) none) ε.i s).2
        (st.length + 1) (RRes ls st (Bc.BinRes op a b)) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ □ valOk a -∗ □ valOk b -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R #Ha #Hb HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => binTail op ((st ++ [a, b]).length : Int) none)
    (fun σ => callHelper_spec _ σ) (fun σ => binTail_spec _ _ _ σ) hs hc
  have s1 := (ext_exec (fun σ => callHelper_spec H_BINOP σ) ε.i hs).sw
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_BINOP ε.i s
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (callHelper H_BINOP) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 e1 e2 e3
  have hk : ((st ++ [a, b]).length : Int) - 2 = (st.length : Int) := by simp
  simp only [binTail, hk] at c1 ⊢
  have hv2 : s2.virt = false := by rw [← hs2, callHelper_virt, hvf]
  rw [exec_storeStackM (show A0 < 32 by decide) _ _ hv2 (by omega) (by omega)] at c1
  rw [exec_storeStackM (show A0 < 32 by decide) _ _ (hs2 ▸ hv2) (by omega) (by omega)]
  have hC := CF.app' s1 (ws := sdxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c1
  iapply (wp_binopH (x := x) (ls := ls) (st := st ++ [a, b]) hr hls hs c0) $$ Hj [] [] R
  · rw [h1]; iexact Ha
  · rw [h2]; iexact Hb
  iintro !> %x' %f' %⟨hr', hfk, hP⟩ #Hr R
  rw [h0, h1, h2] at hP
  have e : (BitVec.ofInt 64 (op : Int)).toNat = op := by rw [BitVec.toNat_ofInt]; omega
  have hB : Bc.BinRes op a b (x' A0) :=
    ⟨fun h19 => hP.1 (by rw [e]; omega), fun ha hb u hu => hP.2.1 ha hb u (by rw [e]; exact hu),
      fun hF m n hm hn h18 v hv hi => hP.2.2.1 hF m n hm hn (by rw [e]; exact h18) v (by rw [e]; exact hv) hi,
      fun hF m n ha hb c hc => hP.2.2.2 hF m n ha hb c (by rw [e]; exact hc)⟩
  rw [hs2]
  rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
  ihave R := jRes_pop $$ R
  iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
    (by decide) hC hr' (by push_cast; rfl) (by simp; omega) (by omega) (ls' := ls) (st' := st ++ [x' A0])
    ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R Hr
  iintro !> R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %(f') %ls %(st ++ [x' A0]) %⟨hr'.scr _ _, hf.trans hfk, hls, by simp, rfl, _, hB, rfl⟩ [] R HV
  iapply (tyOk_pushT (s := s2) (t := if isCompare op then AT_BOOL else AT_UNKNOWN) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr e1 e2 e3)
    iapply tyOk_pop
    iapply tyOk_pop $$ Ht
  · iapply (tyV_triv (hi := ?_) (hd := fun ht => by split at ht <;> exact absurd ht (by decide)))
    · split <;> decide
    · intro ht
      split at ht
      · rename_i hcmp; exact boQ_bool (by omega) hP hcmp
      · exact absurd ht (by decide)
    · intro ht
      split at ht <;> exact absurd ht (by decide)

open Std.Do in
/-- The generic comparison fused with a conditional jump, after loading its arguments. -/
theorem wp_binGenSome {op nop t : Nat} {a b : BitVec 64} (hop : op ≤ 26) (hr : RegsOk ε x ls)
    (h0 : x A0 = BitVec.ofInt 64 (op : Int)) (h1 : x A1 = a) (h2 : x A2 = b) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hd : ε.i.fc.depthAt t = st.length) (hs : StW s) {hd' : List Int} (hh : s.head = hd')
    (hc : CF ε.i q s (exec (callHelper H_BINOP >>= fun _ => binTail op ((st ++ [a, b]).length : Int) (some (nop, t))) ε.i s).2) :
    ⊢ jCtx ε Φ -∗
      KF ε Φ (exec (callHelper H_BINOP >>= fun _ => binTail op ((st ++ [a, b]).length : Int) (some (nop, t))) ε.i s).2
        st.length (RCmp op a b (!decide (nop = Sep.Op.JMP_IF_TRUE)) ls st) -∗
      ▷ KJ ε Φ t hd' (RCmp op a b (decide (nop = Sep.Op.JMP_IF_TRUE)) ls st) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ □ valOk a -∗ □ valOk b -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K KJ #Ht R #Ha #Hb #HV
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => binTail op ((st ++ [a, b]).length : Int) (some (nop, t)))
    (fun σ => callHelper_spec _ σ) (fun σ => binTail_spec _ _ _ σ) hs hc
  have s1 := (ext_exec (fun σ => callHelper_spec H_BINOP σ) ε.i hs).sw
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_BINOP ε.i s
  have hh2 := (head_exec (fun hd => HK.callHelper_spec hd H_BINOP) ε.i s).trans hh
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (callHelper H_BINOP) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 e1 e2 e3 hh2
  simp only [binTail] at c1 ⊢
  iapply (wp_binopH (x := x) (ls := ls) (st := st ++ [a, b]) hr hls hs c0) $$ Hj [] [] R
  · rw [h1]; iexact Ha
  · rw [h2]; iexact Hb
  iintro !> %x' %f' %⟨hr', hfk, hP⟩ #Hr R
  rw [h0, h1, h2] at hP
  have hD := cmpDir_br (nop := nop) hr'.2.2.2.2.1
    (show (BitVec.ofInt 64 (op : Int)).toNat = op by rw [BitVec.toNat_ofInt]; omega ▸ hP.2.2.2)
  rw [hs2]
  rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
  ihave R := jRes_pop $$ R
  ihave R := jRes_pop $$ R
  iapply (wp_cjTail (show A0 < 32 by decide) (show S3 < 32 by decide)
    (by unfold BrF3; split <;> decide) hr' (hf.trans hfk) hls hd s1 hh2 c1
    (fun h => ⟨⟨rfl, by simp⟩, hD.1 h⟩) (fun h => ⟨⟨rfl, by simp⟩, hD.2 h⟩)) $$ Hj K KJ [] R HV
  iapply (tyOk_congr e1 e2 e3)
  iapply tyOk_pop
  iapply tyOk_pop $$ Ht

/-- Load `op` and the operands `a` (stack slot `k`) and `b` (slot `k + 1`) into `A0`–`A2`. -/
theorem wp_binArgs {op n : Nat} {a b : BitVec 64} (hop : op < 2 ^ 32) (hr : RegsOk ε x ls)
    (hls : ls.length = ε.i.fc.nlocals) (hN : ls.length + st.length + 2 < 2 ^ 59)
    (hC : Seg (compile ε.i).buf n (liCode A0 op ++ ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
      ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8))) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls (st ++ [a, b]) -∗
      ▷ (∀ x', ⌜RegsOk ε x' ls ∧ x' A0 = BitVec.ofInt 64 (op : Int) ∧ x' A1 = a ∧ x' A2 = b⌝ -∗
        jRes ε Φ ls (st ++ [a, b]) -∗ □ valOk a -∗ □ valOk b -∗
        WP (AExpr.run ⟨ipc ε.B (n + (liCode A0 op).length + (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length +
          (ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)).length), x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨c12, c3⟩ := Seg.append.1 hC
  obtain ⟨c1, c2⟩ := Seg.append.1 c12
  simp only [List.length_append, ← Nat.add_assoc] at c2 c3
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨-, -, haE, -⟩ := hp
  iapply (wp_li (show A0 < 32 by decide) (by decide) _ (by omega) (by omega) c1 hr.1) $$ Hc
  iintro !>
  have hr1 := hr.upd (j := A0) (by decide) (BitVec.ofInt 64 (op : Int))
  have hja : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [a, b])).length := by simp; omega
  have hjb : ε.i.fc.nlocals + (st.length + 1) < (ls ++ (st ++ [a, b])).length := by simp; omega
  have hva : (ls ++ (st ++ [a, b]))[ε.i.fc.nlocals + st.length] = a := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  have hvb : (ls ++ (st ++ [a, b]))[ε.i.fc.nlocals + (st.length + 1)] = b := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  iapply (wp_ldF (ls := ls) (st := st ++ [a, b]) (j := ε.i.fc.nlocals + st.length) (show A1 < 32 by decide)
    c2 hr1 (by push_cast; rfl) hja (by omega)) $$ Hj R
  rw [hva]
  iintro !> R #Ha
  have hr2 := (hr1.scr S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).upd (j := A1) (by decide)
    a
  iapply (wp_ldF (ls := ls) (st := st ++ [a, b]) (j := ε.i.fc.nlocals + (st.length + 1)) (show A2 < 32 by decide)
    c3 hr2 (by push_cast; rfl) hjb (by omega)) $$ Hj R
  rw [hvb]
  iintro !> R #Hb
  iapply K $$ %_ %⟨(hr2.scr _ _).upd (by decide) _, ?_, ?_, ?_⟩ R Ha Hb
  all_goals (simp only [updX, scr, A0, A1, A2, S1, T6]; repeat' split) <;> simp_all

/-- Peel the argument loads off the generic `genBinop` path. -/
theorem wp_genBinopG {pc op : Nat} {br : Option (Nat × Nat)} {a b : BitVec 64}
    (h1 : strategy ε.i pc ≠ S_INT) (h2 : strategy ε.i pc ≠ S_DOUBLE) (hop : op < 2 ^ 32)
    (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hvf : s.virt = false)
    (hc : CF ε.i q s (exec (genBinop pc op (st ++ [a, b]).length br) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls (st ++ [a, b]) -∗ tyOk s ls (st ++ [a, b]) -∗
      (∀ x' (s' : JS), ⌜RegsOk ε x' ls ∧ x' A0 = BitVec.ofInt 64 (op : Int) ∧ x' A1 = a ∧ x' A2 = b ∧ StW s' ∧
          s'.virt = false ∧
          CF ε.i q s' (exec (callHelper H_BINOP >>= fun _ => binTail op ((st ++ [a, b]).length : Int) br) ε.i s').2 ∧
          (exec (callHelper H_BINOP >>= fun _ => binTail op ((st ++ [a, b]).length : Int) br) ε.i s').2 =
            (exec (genBinop pc op (st ++ [a, b]).length br) ε.i s).2⌝ -∗
        jRes ε Φ ls (st ++ [a, b]) -∗ tyOk s' ls (st ++ [a, b]) -∗ □ valOk a -∗ □ valOk b -∗
        WP (AExpr.run ⟨ipc ε.B s'.buf.length, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj R #Ht K
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hk1 : (((st ++ [a, b]).length : Nat) : Int) - 2 = (st.length : Int) := by simp
  have hk2 : (((st ++ [a, b]).length : Nat) : Int) - 1 = (st.length : Int) + 1 := by simp; omega
  have e := exec_genBinopG (i := ε.i) (s := s) (d := (st ++ [a, b]).length) (br := br) hvf h1 h2 hop
    (by omega) (by omega) (by omega) (by omega)
  rw [hk1, hk2] at e
  rw [e] at hc
  simp only [List.append_assoc] at hc e
  generalize hP : liCode A0 op ++ (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
    ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)) = P at hc e
  have hs1 : StW { s with buf := s.buf ++ P } := StW.app hs (by simp) rfl rfl
  obtain ⟨c0, c1⟩ := CF.split (by simp)
    (ext_exec (fun σ => binG_spec op _ br σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  subst hP
  iapply (wp_binArgs (op := op) (a := a) (b := b) hop hr hls (by omega) (by rw [List.append_assoc]; exact hC)) $$ Hj R
  iintro !> %x' %⟨hr', e0, e1, e2⟩ R #Ha #Hb
  have hl : ({ s with buf := s.buf ++ (liCode A0 op ++ (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
      ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8))) } : JS).buf.length =
      s.buf.length + (liCode A0 op).length + (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length +
        (ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)).length := by simp; omega
  rw [← hl]
  iapply K $$ %x' %_ %⟨hr', e0, e1, e2, hs1, hvf, c1, congrArg Prod.snd e.symm⟩ R [] Ha Hb
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iexact Ht

spec_holds wp_BinGN := by
  have hop := isBinop_lt hb
  rw [exec_BinN hb hfb hn] at hc ⊢
  iintro #Hj K #Ht R HV
  iapply (wp_genBinopG h1 h2 hop hr hls hms hs hvf hc) $$ Hj R Ht
  iintro %x' %s' %⟨hr', e0, e1, e2, hs', hv', c', e⟩ R #Ht' #Ha #Hb
  have W := wp_binGenNone (ε := ε) (Φ := Φ) (f := f) (ls := ls)
    (by unfold isBinop at hb; simp [Sep.Op.ADD, Sep.Op.SNE] at hb; omega) hr' e0 e1 e2 hf hls hms hs' hv' c'
  rw [e] at W
  iapply W $$ Hj K Ht' R Ha Hb HV

spec_holds wp_BinGF := by
  have hop := isBinop_lt hb
  rw [exec_BinF hb hfb hu] at hc ⊢
  rw [KF_pcMap]
  replace hc : CF ε.i q s (exec (genBinop pc op (st ++ [a, b]).length
    (some (ε.i.fc.byte (pc + 1), ε.i.fc.u16 (pc + 2)))) ε.i s).2 := hc
  iintro #Hj K KJ #Ht R HV
  iapply (wp_genBinopG h1 h2 hop hr hls hms hs hvf hc) $$ Hj R Ht
  iintro %x' %s' %⟨hr', e0, e1, e2, hs', -, c', e⟩ R #Ht' #Ha #Hb
  have hh : s'.head = s.head := by
    have := congrArg JS.head e
    simp only [exec_bind, binTail] at this
    rwa [head_exec (fun hd => HK.jumpToPcUnless_spec hd _ _ _ _), head_exec (fun hd => HK.callHelper_spec hd _),
      head_exec (fun hd => HK.genBinop_spec hd _ _ _ _)] at this
  have W := wp_binGenSome (ε := ε) (Φ := Φ) (f := f) (ls := ls)
    (by unfold isBinop at hb; simp [Sep.Op.ADD, Sep.Op.SNE] at hb; omega) hr' e0 e1 e2 hf hls hd hs' hh c'
  rw [e] at W
  iapply W $$ Hj K KJ Ht' R Ha Hb HV

spec_holds wp_UnG := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hk : (((st ++ [a]).length : Nat) : Int) - 1 = (st.length : Int) := by simp
  have e := exec_genUnopG (i := ε.i) (s := s) (d := (st ++ [a]).length) hvf h1 h2 h3 (show op < 2 ^ 32 by omega)
    (by omega) (by omega)
  rw [hk] at e
  rw [exec_Un ho1 ho2 hfb, e] at hc ⊢
  simp only at hc ⊢
  generalize hP : liCode A0 op ++ ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) = P at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ P } := StW.app hs (by simp) rfl rfl
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => unG_spec op _ σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  subst hP
  obtain ⟨cl, cd⟩ := Seg.append.1 hC
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_li (show A0 < 32 by decide) (by decide) _ (by omega) (by omega) cl hr.1) $$ Hc
  iintro !>
  have hr1 := hr.upd (j := A0) (by decide) (BitVec.ofInt 64 (op : Int))
  have hja : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [a])).length := by simp; omega
  have hva : (ls ++ (st ++ [a]))[ε.i.fc.nlocals + st.length] = a := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  iapply (wp_ldF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A1 < 32 by decide)
    cd hr1 (by push_cast; rfl) hja (by omega)) $$ Hj R
  rw [hva]
  iintro !> R #Ha
  have hr2 := (hr1.scr S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).upd (j := A1) (by decide) a
  rw [show s.buf.length + (liCode A0 op).length + (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length =
    ({ s with buf := s.buf ++ (liCode A0 op ++ ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) } : JS).buf.length
    by simp; omega]
  generalize hS : ({ s with buf := s.buf ++ (liCode A0 op ++ ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) } : JS) = s' at hs1 c1 ⊢
  generalize hX : updX (scr (updX x A0 (BitVec.ofInt 64 (op : Int))) S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) A1 a = x2 at hr2 ⊢
  have hx0 : x2 A0 = BitVec.ofInt 64 (op : Int) := by
    subst hX; simp only [updX, scr, A0, A1, S1, T6]; repeat' split
    all_goals simp_all
  have hx1 : x2 A1 = a := by subst hX; simp [updX, A1]
  obtain ⟨c2, c3⟩ := CF.bind (f := fun _ => storeStack A0 (st.length : Int) (if op = Op.NOT then AT_BOOL else AT_UNKNOWN))
    (fun σ => callHelper_spec _ σ) (fun σ => storeStack_spec _ _ _ σ) hs1 c1
  have s2w := (ext_exec (fun σ => callHelper_spec H_UNOP σ) ε.i hs1).sw
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_UNOP ε.i s'
  simp only [exec_bind] at c3 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (callHelper H_UNOP) ε.i s').2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c3 s2w e1 e2 e3
  have hv2 : s2.virt = false := by rw [← hs2, callHelper_virt, ← hS, hvf]
  rw [exec_storeStackM (show A0 < 32 by decide) _ _ hv2 (by omega) (by omega)] at c3
  rw [exec_storeStackM (show A0 < 32 by decide) _ _ (hs2 ▸ hv2) (by omega) (by omega)]
  have hC2 := CF.app' s2w (ws := sdxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c3
  iapply (wp_unopH (x := x2) (ls := ls) (st := st ++ [a]) hr2 hls hs1 c2) $$ Hj [] R
  · rw [hx1]; iexact Ha
  iintro !> %x' %f' %⟨hr', hfk, hP⟩ #Hr R
  rw [hx0, hx1] at hP
  have e : (BitVec.ofInt 64 (op : Int)).toNat = op := by rw [BitVec.toNat_ofInt]; omega
  have hB : Bc.UnRes op a (x' A0) :=
    ⟨fun hn => (hP.1 (by rw [e]; exact hn)).2, fun hn => hP.2.1 (by rw [e]; exact hn),
      fun hF ha w hw _ => hP.2.2 hF ha w (by rw [e]; exact hw)⟩
  rw [hs2]
  iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
    (by decide) hC2 hr' (by push_cast; rfl) (by simp; omega) (by omega) (ls' := ls) (st' := st ++ [x' A0])
    ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R Hr
  iintro !> R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %(f') %ls %(st ++ [x' A0]) %⟨hr'.scr _ _, hf.trans hfk, hls, by simp, rfl, _, hB, rfl⟩ [] R HV
  iapply (tyOk_pushT (s := s2) (t := if op = Op.NOT then AT_BOOL else AT_UNKNOWN) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr e1 e2 e3)
    subst hS
    iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
    iapply tyOk_pop $$ Ht
  · iapply (tyV_triv (hi := ?_) (hd := fun ht => by split at ht <;> exact absurd ht (by decide)))
    · split <;> decide
    · intro ht
      split at ht
      · rename_i hn
        have := (hP.1 (by rw [e]; simp [Op.NOT] at hn; omega)).1
        unfold isBoolV at this; unfold V_TRUE V_FALSE; omega
      · exact absurd ht (by decide)
    · intro ht
      split at ht <;> exact absurd ht (by decide)

end

end SafeJIT.Jit
