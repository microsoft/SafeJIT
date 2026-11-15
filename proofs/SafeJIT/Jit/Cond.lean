import SafeJIT.Jit.Ops

/-!
# Conditional jumps and runtime helper calls in JIT code

The step proof of `JMP_IF_FALSE`/`JMP_IF_TRUE`: the condition is loaded from the stack, then
either guarded as a boolean (`S_BOOL`) or an int (`S_INT`), or passed to `rt_truthy`; the code
either falls through (with the condition popped and its type refined) or jumps to the target.
Also the guards `guardBool`/`guardInt` and calls of runtime helpers through the `helpers` table.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Conditional jumps -/

/-- The branch of `JMP_IF_FALSE`/`JMP_IF_TRUE` that skips the jump. -/
def cjF (op : Nat) : Nat := if op = Op.JMP_IF_TRUE then BEQ else BNE

theorem exec_CJ {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hop : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE)
    (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc op d) i s = (0, (exec (genCondJump pc op d (i.fc.u16 (pc + 1))) i s).2) := by
  rcases hop with rfl | rfl <;>
  simp +decide [genInsn, exec_bind, exec_read, exec_map, hfb]

theorem exec_refine (k : Int) (t : Nat) (i : JIn) (s : JS) :
    (exec (refine k t) i s).2 = { s with
      stype := s.stype.set k.toNat t
      ltype := (if 0 ≤ s.ssrc.getD k.toNat (-1) then s.ltype.set (s.ssrc.getD k.toNat (-1)).toNat t
        else s.ltype) } := by
  simp only [refine, exec_bind]
  split <;> simp_all [exec_get, exec_modify] <;> intro h <;> omega


theorem exec_genCJ {pc op : Nat} {d : Int} {t : Nat} {i : JIn} {s : JS}
    (o1 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + (d - 1)) * 8) (o2 : ((i.fc.nlocals : Int) + (d - 1)) * 8 < 2 ^ 63) :
    exec (genCondJump pc op d t) i s =
      if strategy i pc = S_BOOL ∨ s.stype.getD (d - 1).toNat 0 = AT_BOOL then
        exec (guardBool A0 (d - 1) >>= fun _ => jumpToPcUnless (cjF op) A0 S3 t) i
          { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + (d - 1)) * 8) }
      else if strategy i pc = S_INT then
        exec (guardInt A0 (d - 1) >>= fun _ => jumpToPcUnless (cjF op) A0 ZERO t) i
          { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + (d - 1)) * 8) }
      else
        exec (callHelper H_TRUTHY >>= fun _ => ANDI A0 A0 0xff >>= fun _ => jumpToPcUnless (cjF op) A0 ZERO t) i
          { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + (d - 1)) * 8) } := by
  simp only [genCondJump, exec_bind, exec_read, loadStack_exec,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) _ o1 o2, stypeAt, cjF]
  repeat' split
  all_goals simp_all [exec_bind, exec_get]


/-! ## Calls into the runtime -/

/-- The entries of the `helpers` table of `safejit`. -/
def helperFn (h : Nat) : BitVec 64 :=
  [&rt_binop#64, &rt_unop#64, &rt_truthy#64, &rt_get_elem#64, &rt_set_elem#64, &rt_get_length#64,
   &rt_new_array#64, &rt_call#64, &rt_new_object#64, &rt_get_prop#64, &rt_set_prop#64].getD h 0

theorem helpers_img (h : Nat) (hh : h < 11) :
    (postText.drop (9944 + 8 * h)).take (bytesOf 8 (helperFn h)).length = bytesOf 8 (helperFn h) := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | h
  all_goals first | omega | decide +kernel

section
variable [G : EngineGS] [HG : HeapGS]

omit HG in
theorem rtCtx_helper {pm : Perm} (h : Nat) (hh : h < 11) :
    rtCtx pm ⊢ ptsN (helpersAddr + BitVec.ofNat 64 (8 * h)) .discard pm 8 (helperFn h) := by
  have e : (&_etext#64 + BitVec.ofNat 64 (9944 + 8 * h)) = helpersAddr + BitVec.ofNat 64 (8 * h) := by
    apply BitVec.eq_of_toNat_eq; simp [helpersAddr, BitVec.toNat_add]; omega
  rw [ptsN_eq_bytes, ← e]
  iintro #HC
  ihave ⟨-, -, -, HI⟩ := rtCtx_open $$ HC
  iapply (roImg_bytes (pm := pm) (9944 + 8 * h) _ (helpers_img h hh) (by unfold postTextLen; omega)) $$ HI

end


section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

theorem jCtx_rt : jCtx ε Φ ⊢ rtCtx ε.pm := by
  unfold jCtx; iintro ⟨-, -, -, H, -⟩; iexact H

theorem jCtx_helpers : jCtx ε Φ ⊢ ⌜ε.i.helpers = helpersAddr⌝ := by
  unfold jCtx; iintro ⟨%h, -⟩; ipureintro; exact h.2.2.2.2.1

omit G HG in
theorem helper_ld (h : Nat) (hh : h < 11) :
    helpersAddr + (BitVec.ofInt 12 ((h * 8 : Nat) : Int)).signExtend 64 = helpersAddr + BitVec.ofNat 64 (8 * h) ∧
    (helpersAddr + BitVec.ofNat 64 (8 * h)).toNat % 8 = 0 ∧
    (helperFn h + (BitVec.ofInt 12 (0 : Int)).signExtend 64) &&& ~~~1#64 = helperFn h := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | h
  all_goals first | omega | decide

open Std.Do in
/-- `callHelper h`: spill the register locals, load the address of the runtime function `h`
and call it. -/
theorem wp_callHelper {h : Nat} (hh : h < 11) (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals)
    (hs : StW s) (hc : CF ε.i q s (exec (callHelper h) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ▷ (jResM ε Φ ls st -∗ WP (AExpr.run ⟨helperFn h, updX (updX x T0 (helperFn h)) RA
          (ipc ε.B (exec (callHelper h) ε.i s).2.buf.length), f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  ihave #HC := jCtx_rt $$ Hj
  ihave %hpm := rtCtx_pm $$ HC
  ihave %hh8 := jCtx_helpers $$ Hj
  ihave #Hp := rtCtx_helper (pm := ε.pm) h hh $$ HC
  obtain ⟨ha, hal, hj⟩ := helper_ld h hh
  have e : callHelper h = (spillLocals >>= fun _ => LD T0 S6 ((h * 8 : Nat) : Int) >>= fun _ => JALR RA T0 0) := by
    simp [callHelper]
  rw [e] at hc ⊢
  have sp : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (LD T0 S6 ((h * 8 : Nat) : Int) >>= fun _ => JALR RA T0 0)
      ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [LD_eq _ (by decide) (by decide), JALR_eq _ (by decide) (by decide)]; mvcgen
  obtain ⟨cs, hc⟩ := CF.bind (f := fun _ => LD T0 S6 ((h * 8 : Nat) : Int) >>= fun _ => JALR RA T0 0)
    (fun σ => spillLocals_spec σ) (fun σ => sp σ) hs hc
  have hs' := (ext_exec (fun σ => spillLocals_spec σ) ε.i hs).sw
  have hC := CF.app' hs (ws := spillCode 0 (nlr ε.i)) (by rw [exec_spillLocals]) (by rw [exec_spillLocals])
    (by rw [exec_spillLocals]) cs
  have hlen : (exec spillLocals ε.i s).2.buf.length = s.buf.length + nlr ε.i := by
    rw [exec_spillLocals]; simp
  ihave H := (wp_spill (f := f) hr hls hC) $$ Hj R
  iapply H
  iintro R
  rw [← hlen, exec_bind]
  generalize (exec spillLocals ε.i s).1 = u at hc ⊢
  generalize (exec spillLocals ε.i s).2 = s at hc hs' ⊢
  clear hs
  have hs := hs'
  have s0 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ LD T0 S6 ((h * 8 : Nat) : Int) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [LD_eq _ (by decide) (by decide)]; exact put_spec _ σ
  have s1 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ JALR RA T0 0 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [JALR_eq _ (by decide) (by decide)]; exact put_spec _ σ
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => JALR RA T0 0) s0 (fun σ => s1 σ) hs hc
  rw [exec_bind]
  iapply (wp_LD (rd := T0) (base := S6) (by decide) (by decide) hs c0
    (by rw [hr.2.2.2.2.2.2.2.1, hh8]; exact ha) hal hpm) $$ Hc Hp
  iintro !> -
  iapply (wp_JALR (rd := RA) (a := T0) (imm := 0) (by decide) (by decide)
    (ext_exec s0 ε.i hs).sw c1) $$ Hc
  iintro !>
  rw [updX_same _ _ _ (by decide), hj]
  iapply K $$ R

end


/-! ## Guards -/

theorem exec_guardBool_triv {r : Nat} {k : Int} {i : JIn} {s : JS} (h : s.stype.getD k.toNat 0 = AT_BOOL) :
    exec (guardBool r k) i s = ((), s) := by
  simp only [List.getD_eq_getElem?_getD] at h
  simp [guardBool, exec_bind, exec_get, stypeAt, h]

theorem guardBool_eq {r : Nat} {k : Int} {i : JIn} {s : JS} (h : s.stype.getD k.toNat 0 ≠ AT_BOOL) :
    exec (guardBool r k) i s =
      exec (XOR T0 r S3 >>= fun _ => SLTIU T0 T0 2 >>= fun _ => deoptIf BEQ T0 ZERO >>= fun _ =>
        refine k AT_BOOL) i s := by
  simp only [List.getD_eq_getElem?_getD] at h
  simp [guardBool, exec_bind, exec_get, stypeAt, h]

@[simp] theorem refine_buf (k : Int) (t : Nat) (i : JIn) (s : JS) :
    (exec (refine k t) i s).2.buf = s.buf := by rw [exec_refine]

theorem bool_iff (v : BitVec 64) :
    (v ^^^ V_FALSE < (BitVec.ofInt 12 (2 : Int)).signExtend 64) ↔ (v = V_TRUE ∨ v = V_FALSE) := by
  rw [show (BitVec.ofInt 12 (2 : Int)).signExtend 64 = 2#64 by decide]
  unfold V_TRUE V_FALSE; bv_decide

theorem Ext.guards_ne {s s' : JS} (h : Ext s s') (hg : s.guards ≠ []) : s'.guards ≠ [] := by
  intro e
  have := h.2.1
  simp only [snapE, e] at this
  exact hg (List.eq_nil_of_prefix_nil this)

open Std.Do in
theorem guardBool_guards {r : Nat} {k : Int} {i : JIn} {q : Nat} {s : JS} (h : s.stype.getD k.toNat 0 ≠ AT_BOOL)
    (hc : CF i q s (exec (guardBool r k) i s).2) : (exec (guardBool r k) i s).2.guards ≠ [] := by
  rw [guardBool_eq h] at hc ⊢
  simp only [exec_bind] at hc ⊢
  generalize (exec (SLTIU T0 T0 2) i (exec (XOR T0 r S3) i s).2).2 = s2 at hc ⊢
  rw [exec_refine]
  by_cases h64 : s2.guards.length = 64
  · exfalso; have := hc.1; simp [exec_refine, deoptIf, exec_bind, h64, fail] at this
  · rw [exec_deoptIf _ _ _ _ _ h64]; simp

section
variable [G : EngineGS]
variable {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

open Std.Do in
/-- `guardBool r k` (for a value not known to be a boolean): deoptimize unless `x r` is one. -/
theorem wp_guardBool {r : Nat} {k : Int} (h1 : r < 32) (hb : s.stype.getD k.toNat 0 ≠ AT_BOOL)
    (hx0 : x 0 = 0) (h3 : x S3 = V_FALSE) (hs : StW s) (hc : CF i q s (exec (guardBool r k) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ (if x r = V_TRUE ∨ x r = V_FALSE then
          WP (AExpr.run ⟨ipc B (exec (guardBool r k) i s).2.buf.length, updX x T0 1, f⟩) @ Stuckness.NotStuck; E {{ Φ }}
         else WP (AExpr.run ⟨ipc B q, updX x T0 0, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [guardBool_eq hb] at hc ⊢
  have p0 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ XOR T0 r S3 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [XOR_eq (by decide) h1 (by decide)]; exact put_spec _ σ
  have p1 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ SLTIU T0 T0 2 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [SLTIU_eq _ (by decide) (by decide)]; exact put_spec _ σ
  have p2 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (deoptIf BEQ T0 ZERO >>= fun _ => refine k AT_BOOL)
      ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have p12 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (SLTIU T0 T0 2 >>= fun _ => deoptIf BEQ T0 ZERO >>= fun _ =>
      refine k AT_BOOL) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [SLTIU_eq _ (by decide) (by decide)]; mvcgen
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => SLTIU T0 T0 2 >>= fun _ => deoptIf BEQ T0 ZERO >>= fun _ =>
      refine k AT_BOOL) p0 (fun σ => p12 σ) hs hc
  have s1 := (ext_exec p0 i hs).sw
  obtain ⟨c1, c2⟩ := CF.bind (f := fun _ => deoptIf BEQ T0 ZERO >>= fun _ => refine k AT_BOOL) p1
    (fun σ => p2 σ) s1 c1
  have s2 := (ext_exec p1 i s1).sw
  obtain ⟨c2, -⟩ := CF.bind (f := fun _ => refine k AT_BOOL) (fun σ => deoptIf_spec _ _ _ σ)
    (fun σ => refine_spec _ _ σ) s2 c2
  simp only [exec_bind, refine_buf]
  iintro #Hc K
  iapply (wp_XOR (by decide) h1 (by decide) hs c0) $$ Hc
  iintro !>
  iapply (wp_SLTIU (by decide) (by decide) s1 c1) $$ Hc
  iintro !>
  iapply (wp_deoptIf (show T0 < 32 by decide) (show ZERO < 32 by decide) (by unfold BrF3; decide) s2 c2) $$ Hc
  iintro !>
  have e1 : ∀ c : BitVec 64, updX x T0 c ZERO = 0 := fun c => by
    rw [updX_ne _ _ _ _ (by decide)]; exact hx0
  simp only [updX_updX_same, updX_same _ T0 _ (show T0 ≠ 0 by decide), e1, h3]
  by_cases hv : x r = V_TRUE ∨ x r = V_FALSE
  · rw [if_pos hv, if_pos ((bool_iff _).2 hv)]
    simp only [brCond, BEQ, ZERO]; rw [if_neg (by decide)]
    iexact K
  · rw [if_neg hv, if_neg (fun h => hv ((bool_iff _).1 h))]
    simp only [brCond, BEQ, ZERO]; rw [if_pos (by decide)]
    iexact K

end


/-- The checking part of `guardInt`. -/
def gIntChk (r : Nat) (k : Int) : JM Unit := do
  SRLI T0 r 48
  deoptIf BNE T0 S4
  refine k AT_INT

theorem guardInt_eq {r : Nat} {k : Int} {i : JIn} {s : JS} :
    exec (guardInt r k) i s =
      exec (SEXT_W r r) i (if s.stype.getD k.toNat 0 = AT_INT then s else (exec (gIntChk r k) i s).2) := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : s.stype[k.toNat]?.getD 0 = AT_INT <;>
    simp [guardInt, gIntChk, exec_bind, exec_get, stypeAt, h]

theorem gIntChk_guards {r : Nat} {k : Int} {i : JIn} {q : Nat} {s : JS}
    (hc : CF i q s (exec (gIntChk r k) i s).2) : (exec (gIntChk r k) i s).2.guards ≠ [] := by
  simp only [gIntChk, exec_bind] at hc ⊢
  generalize (exec (SRLI T0 r 48) i s).2 = s2 at hc ⊢
  rw [exec_refine]
  by_cases h64 : s2.guards.length = 64
  · exfalso; have := hc.1; simp [exec_refine, deoptIf, exec_bind, h64, fail] at this
  · rw [exec_deoptIf _ _ _ _ _ h64]; simp

section
variable [G : EngineGS]
variable {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

open Std.Do in
/-- `guardInt r k`: deoptimize unless `x r` is an int (when not statically known), then sign-extend. -/
theorem wp_guardInt {r : Nat} {k : Int} (h1 : r < 32) (hT : r ≠ T0) (hs : StW s)
    (hc : CF i q s (exec (guardInt r k) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ ((Iris.BI.BIBase.pure ((exec (guardInt r k) i s).2.guards ≠ []) -∗
            WP (AExpr.run ⟨ipc B q, updX x T0 (x r >>> BitVec.ofInt 6 (48 : Int)), f⟩)
              @ Stuckness.NotStuck; E {{ Φ }}) ∧
         WP (AExpr.run ⟨ipc B (exec (guardInt r k) i s).2.buf.length,
            updX (if s.stype.getD k.toNat 0 = AT_INT then x else updX x T0 (x r >>> BitVec.ofInt 6 (48 : Int)))
              r ((x r).extractLsb' 0 32 |>.signExtend 64), f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [guardInt_eq] at hc ⊢
  iintro #Hc K
  by_cases ht : s.stype.getD k.toNat 0 = AT_INT
  · simp only [ht, if_true] at hc ⊢
    iapply (wp_SEXT_W h1 h1 hs hc) $$ Hc
    iintro !>
    icases K with ⟨-, K⟩
    iexact K
  simp only [ht, if_false] at hc ⊢
  have p0 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ SRLI T0 r 48 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [SRLI_eq (by decide) h1 (by decide)]; exact put_spec _ σ
  have p12 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (deoptIf BNE T0 S4 >>= fun _ => refine k AT_INT)
      ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have pg : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ gIntChk r k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    unfold gIntChk; rw [SRLI_eq (by decide) h1 (by decide)]; mvcgen
  have hg := (ext_exec pg i hs).sw
  rw [show exec (SEXT_W r r) i (exec (gIntChk r k) i s).2 = exec (gIntChk r k >>= fun _ => SEXT_W r r) i s by
    simp [exec_bind]] at hc
  obtain ⟨cg, c3⟩ := CF.bind (f := fun _ => SEXT_W r r) pg
    (fun σ => by rw [SEXT_W_eq h1 h1]; exact put_spec _ σ) hs hc
  have hgd := gIntChk_guards cg
  simp only [gIntChk] at cg
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => deoptIf BNE T0 S4 >>= fun _ => refine k AT_INT) p0
    (fun σ => p12 σ) hs cg
  have s1 := (ext_exec p0 i hs).sw
  obtain ⟨c1, -⟩ := CF.bind (f := fun _ => refine k AT_INT) (fun σ => deoptIf_spec _ _ _ σ)
    (fun σ => refine_spec _ _ σ) s1 c1
  iapply (wp_SRLI (by decide) h1 (by decide) hs c0) $$ Hc
  iintro !>
  iapply (wp_deoptIf (show T0 < 32 by decide) (show S4 < 32 by decide) (by unfold BrF3; decide) s1 c1) $$ Hc
  iintro !>
  split
  · icases K with ⟨K, -⟩
    iapply K
    ipureintro; rw [SEXT_W_eq h1 h1, exec_put]; exact hgd
  · icases K with ⟨-, K⟩
    have e : (exec (refine k AT_INT) i (exec (deoptIf BNE T0 S4) i (exec (SRLI T0 r 48) i s).2).2).2 =
        (exec (gIntChk r k) i s).2 := by simp [gIntChk, exec_bind]
    have e2 : (exec (deoptIf BNE T0 S4) i (exec (SRLI T0 r 48) i s).2).2.buf.length =
        (exec (gIntChk r k) i s).2.buf.length := by rw [← e, refine_buf]
    rw [e2]
    iapply (wp_SEXT_W h1 h1 hg c3) $$ Hc
    iintro !>
    rw [updX_ne _ _ _ _ hT]
    iexact K

end


/-! ## Refinement of the type of the popped stack top -/

theorem src_refine {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} (hS : s'.ssrc = s.ssrc)
    (h : SrcOk s ls (st ++ [v])) : SrcOk s' ls st := by
  intro k hk h0
  rw [hS] at h0 ⊢
  exact src_pop h k hk h0

theorem wit_refineS {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {t : Nat}
    (hT : s'.stype = s.stype.set st.length t) :
    ∀ k v', st[k]? = some v' → Wit s ls (st ++ [v]) (s'.stype.getD k 0) v' ∨
      (s'.stype.getD k 0 = t ∧ v' = v) := by
  intro k v' h
  have hk : k < st.length := by
    rcases Nat.lt_or_ge k st.length with hk | hk
    · exact hk
    · rw [List.getElem?_eq_none hk] at h; cases h
  left
  rw [hT, show (s.stype.set st.length t).getD k 0 = s.stype.getD k 0 by
    simp [List.getD_eq_getElem?_getD, (Nat.ne_of_lt hk).symm]]
  exact wit_pop k v' h

theorem wit_refineL {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {t : Nat}
    (hsrc : SrcOk s ls (st ++ [v]))
    (hL : s'.ltype = if 0 ≤ s.ssrc.getD st.length (-1) then
      s.ltype.set (s.ssrc.getD st.length (-1)).toNat t else s.ltype) :
    ∀ j v', ls[j]? = some v' → Wit s ls (st ++ [v]) (s'.ltype.getD j 0) v' ∨
      (s'.ltype.getD j 0 = t ∧ v' = v) := by
  intro j v' h
  rw [hL]
  split
  · rename_i h0
    by_cases hj : j = (s.ssrc.getD st.length (-1)).toNat
    · have e := hsrc st.length (by simp) h0
      rw [List.getElem?_concat_length, ← hj, h] at e
      cases e
      subst hj
      rcases getD_set_self s.ltype (s.ssrc.getD st.length (-1)).toNat t 0 with e | e <;> rw [e]
      · right; exact ⟨rfl, rfl⟩
      · left; left; rfl
    · rw [show (s.ltype.set (s.ssrc.getD st.length (-1)).toNat t).getD j 0 = s.ltype.getD j 0 by
        simp only [List.getD_eq_getElem?_getD] at hj ⊢; simp [Ne.symm hj]]
      left; right; right; exact ⟨j, h, rfl⟩
  · left; right; right; exact ⟨j, h, rfl⟩

section
variable [G : EngineGS] [HG : HeapGS]

/-- Pop the stack top `v`, refining its static type (and that of its source local) to `t`. -/
theorem tyOk_refine {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {t : Nat}
    (hT : s'.stype = s.stype.set st.length t)
    (hL : s'.ltype = if 0 ≤ s.ssrc.getD st.length (-1) then
      s.ltype.set (s.ssrc.getD st.length (-1)).toNat t else s.ltype)
    (hS : s'.ssrc = s.ssrc) :
    tyOk (G := G) (HG := HG) s ls (st ++ [v]) ∗ tyV t v ⊢ tyOk s' ls st := by
  iintro ⟨#Ht, #Hv⟩
  ihave %hsrc := tyOk_src $$ Ht
  iapply (tyOk_mono t v (src_refine hS hsrc) (wit_refineS hT) (wit_refineL hsrc hL))
  iframe Ht Hv

end


/-! ## Calls of runtime helpers -/

theorem RegsOk.clob {ε : JEnv} {x x' : Nat → BitVec 64} {ls : List (BitVec 64)} (h : RegsOk ε x ls) (hc : Clobbers x x' callerSaved) :
    RegsOk ε x' ls := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hl⟩ := h
  have e : ∀ j, j ∉ callerSaved → x' j = x j := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj hs hp => (e j hj).trans (h9 j hj hs hp), hl.agree e⟩ <;>
    (rw [e _ (by simp [callerSaved, SP, S1, S2, S3, S4, S5, S6, S7])]; assumption)

theorem RegsOk.ra {ε : JEnv} {x : Nat → BitVec 64} {ls : List (BitVec 64)} (h : RegsOk ε x ls) (v : BitVec 64) :
    RegsOk ε (updX x RA v) ls := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hl⟩ := h
  refine ⟨by rw [updX_ne _ _ _ _ (by decide), h0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk hs hp => ?_,
    hl.agree' fun j hj => updX_ne _ _ _ _ (by rcases locReg_cases hj with e | e | e | e | e <;> rw [e] <;> decide)⟩ <;>
    (try rw [updX_ne _ _ _ _ (by decide)]) <;> try assumption
  rw [updX_ne _ _ _ _ (by rintro rfl; exact hs (by simp [savedRegs]))]; exact h9 k hk hs hp

theorem ipc_even {B : Addr} {n m : Nat} (h : TextPC (ipc B n)) :
    ipc B m &&& 18446744073709551614#64 = ipc B m := by
  have h4 := h.1
  simp only [ipc] at h4 ⊢
  rw [show BitVec.ofNat 64 (4 * n) = 4#64 * BitVec.ofNat 64 n by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mul_mod]] at h4
  rw [show BitVec.ofNat 64 (4 * m) = 4#64 * BitVec.ofNat 64 m by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mul_mod]]
  generalize BitVec.ofNat 64 n = a at h4; generalize BitVec.ofNat 64 m = b
  revert h4; bv_decide

theorem callHelper_len (h : Nat) (i : JIn) (s : JS) :
    (exec (callHelper h) i s).2.buf.length = s.buf.length + nlr i + 2 := by
  simp [callHelper, exec_bind, exec_spillLocals, LD_eq _ (show T0 < 32 by decide) (show S6 < 32 by decide),
    JALR_eq _ (show RA < 32 by decide) (show T0 < 32 by decide)]
  omega

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- A call of `rt_truthy` on `A0`. -/
theorem wp_truthy (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hs : StW s)
    (hc : CF ε.i q s (exec (callHelper H_TRUTHY) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ □ valOk (x A0) -∗ jRes ε Φ ls st -∗
      ▷ (∀ x' f', ⌜RegsOk ε x' ls ∧ FAgS f f' ∧ (x' A0 = 0 ∨ x' A0 = 1)⌝ -∗ jRes ε Φ ls st -∗
        WP (AExpr.run ⟨ipc ε.B (exec (callHelper H_TRUTHY) ε.i s).2.buf.length, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj #Hv R K
  ihave #Hc := jCtx_code $$ Hj
  ihave #HC := jCtx_rt $$ Hj
  have hlt : s.buf.length < (compile ε.i).buf.length :=
    (hc.2 s.buf.length (Nat.le_refl _) (by rw [callHelper_len]; omega)).1
  ihave %ht : ⌜TextPC (ipc ε.B s.buf.length)⌝ $$ [Hc]
  · unfold codeAt; icases Hc with ⟨%h, -⟩; ipureintro; exact h _ hlt
  iapply (wp_callHelper (show H_TRUTHY < 11 by decide) hr hls hs hc) $$ Hj R
  iintro !> R
  ihave ⟨HW, HclW⟩ := jResM_world $$ R
  have hr1 : RegsOk ε (updX (updX x T0 (helperFn H_TRUTHY)) RA
      (ipc ε.B (exec (callHelper H_TRUTHY) ε.i s).2.buf.length)) ls := (hr.upd (by decide) _).ra _
  rw [show helperFn H_TRUTHY = &rt_truthy#64 by decide] at hr1 ⊢
  iapply (rt_truthy_spec hr1.1) $$ HC [] HW
  · rw [updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide), show x 10 = x A0 from rfl]; imodintro; iexact Hv
  iintro %x' %f' %⟨hcl, hfa, h01⟩ HW
  have e1 : ∀ (y : Nat → BitVec 64) v, updX y RA v 1 = v := fun y v => updX_same _ _ _ (by decide)
  rw [e1, ipc_even ht]
  ihave R := HclW $$ HW
  iapply K $$ [] [R]
  · ipureintro; exact ⟨hr1.clob hcl, hfa, h01⟩
  · iapply jRes_ofM $$ R

end


/-! ## The step of a conditional jump -/

theorem jtu_types (F a b t : Nat) (i : JIn) (s : JS) :
    (exec (jumpToPcUnless F a b t) i s).2.stype = s.stype ∧ (exec (jumpToPcUnless F a b t) i s).2.ssrc = s.ssrc ∧
    (exec (jumpToPcUnless F a b t) i s).2.ltype = s.ltype := by
  simp [jumpToPcUnless, exec_bind, exec_jumpToPc, put]

theorem jtu_ext {F a b t : Nat} {i : JIn} {s : JS} (hs : StW s) : Ext s (exec (jumpToPcUnless F a b t) i s).2 :=
  ext_exec (fun σ => jumpToPcUnless_spec _ _ _ _ σ) i hs

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- The final jump of a conditional jump: fall through (with the condition popped) or jump. -/
theorem wp_cjTail {F a b t : Nat} {v : BitVec 64} (ha : a < 32) (hb : b < 32) (hF : BrF3 F) (hr : RegsOk ε x ls)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt t = st.length) (hs : StW s)
    (hc : CF ε.i q s (exec (jumpToPcUnless F a b t) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (jumpToPcUnless F a b t) ε.i s).2 st.length -∗ ▷ KJ ε Φ t -∗
      tyOk s ls st -∗ jRes ε Φ ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K KJ #Ht R #HV
  ihave #Hc := jCtx_code $$ Hj
  ihave R := jRes_pop $$ R
  obtain ⟨e1, e2, e3⟩ := jtu_types F a b t ε.i s
  iapply (wp_jumpToPcUnless (x := x) (f := f) ha hb hF hs hc).2 $$ Hc
  iintro !>
  split
  · unfold KF
    iapply K $$ %x %f %ls %st %⟨hr, hf, hls, rfl⟩ [] R HV
    iapply (tyOk_congr e1 e2 e3) $$ Ht
  · iintro !>
    unfold KJ
    iapply KJ $$ %x %f %ls %st %⟨hr, hf, hls, hd, (wp_jumpToPcUnless (B := ε.B) (x := x) (f := f) (Φ := Φ) (E := ⊤) ha hb hF hs hc).1⟩ R HV

end


/-! ## Type states after guards -/

theorem deoptIf_types (F a b : Nat) (i : JIn) (s : JS) :
    (exec (deoptIf F a b) i s).2.stype = s.stype ∧ (exec (deoptIf F a b) i s).2.ssrc = s.ssrc ∧
    (exec (deoptIf F a b) i s).2.ltype = s.ltype := by
  by_cases h : s.guards.length = 64
  · simp [deoptIf, exec_bind, h, fail, exec_modify]
  · rw [exec_deoptIf _ _ _ _ _ h]; simp

/-- `s'` refines the type of the stack slot `k` (and of its source local) of `s` to `t`. -/
def Refined (s s' : JS) (k : Nat) (t : Nat) : Prop :=
  s'.stype = s.stype.set k t ∧
  s'.ltype = (if 0 ≤ s.ssrc.getD k (-1) then s.ltype.set (s.ssrc.getD k (-1)).toNat t else s.ltype) ∧
  s'.ssrc = s.ssrc

theorem guardBool_types {r : Nat} {k : Nat} {i : JIn} {s : JS} (h : s.stype.getD k 0 ≠ AT_BOOL) :
    Refined s (exec (guardBool r (k : Int)) i s).2 k AT_BOOL := by
  rw [guardBool_eq (by simpa using h)]
  simp only [exec_bind, exec_refine, XOR, SLTIU, exec_put, Int.toNat_natCast]
  obtain ⟨e1, e2, e3⟩ := deoptIf_types BEQ T0 ZERO i
    { s with buf := s.buf ++ [encR 0 S3 r 4 T0 0x33] ++ [encI 2 T0 3 T0 0x13] }
  refine ⟨?_, ?_, ?_⟩ <;> simp only [e1, e2, e3]

theorem guardInt_types {r : Nat} {k : Nat} {i : JIn} {s : JS} (h : s.stype.getD k 0 ≠ AT_INT) :
    Refined s (exec (guardInt r (k : Int)) i s).2 k AT_INT := by
  rw [guardInt_eq, if_neg (by simpa using h)]
  simp only [gIntChk, exec_bind, exec_refine, SEXT_W, ADDIW, SRLI, exec_put, Int.toNat_natCast]
  obtain ⟨e1, e2, e3⟩ := deoptIf_types BNE T0 S4 i { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] }
  refine ⟨?_, ?_, ?_⟩ <;> simp only [e1, e2, e3]

theorem guardInt_types_triv {r : Nat} {k : Nat} {i : JIn} {s : JS} (h : s.stype.getD k 0 = AT_INT) :
    (exec (guardInt r (k : Int)) i s).2.stype = s.stype ∧ (exec (guardInt r (k : Int)) i s).2.ssrc = s.ssrc ∧
    (exec (guardInt r (k : Int)) i s).2.ltype = s.ltype := by
  rw [guardInt_eq, if_pos (by simpa using h)]
  simp [SEXT_W, ADDIW, exec_put]

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

theorem tyOk_refined {s s' : JS} {ls st : List (BitVec 64)} {v : BitVec 64} {t : Nat}
    (h : Refined s s' st.length t) :
    tyOk (G := G) (HG := HG) s ls (st ++ [v]) ∗ tyV t v ⊢ tyOk s' ls st :=
  tyOk_refine h.1 h.2.1 h.2.2

/-- The `S_BOOL` conditional jump after loading the condition `v` into `A0`. -/
theorem wp_cjBool {F t : Nat} {v : BitVec 64} (hF : BrF3 F) (hr : RegsOk ε x ls) (hv : x A0 = v)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt t = st.length) (hs : StW s)
    (hc : CF ε.i q s (exec (guardBool A0 (st.length : Int) >>= fun _ => jumpToPcUnless F A0 S3 t) ε.i s).2) :
    ⊢ jCtx ε Φ -∗
      KD ε Φ q (exec (guardBool A0 (st.length : Int) >>= fun _ => jumpToPcUnless F A0 S3 t) ε.i s).2
        ls (st ++ [v]) -∗
      KF ε Φ (exec (guardBool A0 (st.length : Int) >>= fun _ => jumpToPcUnless F A0 S3 t) ε.i s).2
        st.length -∗
      ▷ KJ ε Φ t -∗ tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  obtain ⟨cg, cj⟩ := CF.bind (f := fun _ => jumpToPcUnless F A0 S3 t)
    (fun σ => guardBool_spec _ _ σ) (fun σ => jumpToPcUnless_spec _ _ _ _ σ) hs hc
  have hsg := (ext_exec (fun σ => guardBool_spec A0 (st.length : Int) σ) ε.i hs).sw
  simp only [exec_bind]
  iintro #Hj D K KJ #Ht R #HV
  ihave #Hc := jCtx_code $$ Hj
  by_cases hb : s.stype.getD st.length 0 = AT_BOOL
  · have e := exec_guardBool_triv (r := A0) (i := ε.i) (s := s) (k := (st.length : Int)) (by simpa using hb)
    simp only [e] at cj ⊢
    iapply (wp_cjTail (v := v) (show A0 < 32 by decide) (show S3 < 32 by decide) hF hr hf hls hd hs cj)
      $$ Hj K KJ [] R HV
    iapply tyOk_pop $$ Ht
  · iapply (wp_guardBool (x := x) (f := f) (show A0 < 32 by decide) (by simpa using hb) hr.1
      hr.2.2.2.2.1 hs cg) $$ Hc
    iintro !>
    rw [hv]
    split
    · rename_i hbv
      iapply (wp_cjTail (v := v) (show A0 < 32 by decide) (show S3 < 32 by decide) hF
        (hr.upd (show T0 ∈ callerSaved by decide) 1) hf hls hd hsg cj) $$ Hj K KJ [] R HV
      iapply (tyOk_refined (guardBool_types hb))
      isplitl []
      · iexact Ht
      · iapply (tyV_triv (by decide) (fun _ => hbv))
    · unfold KD
      iapply D $$ %(Ext.guards_ne (jtu_ext hsg) (guardBool_guards (by simpa using hb) cg)) %_ %f
        %⟨hr.upd (show T0 ∈ callerSaved by decide) 0, hf⟩ R

/-- The `S_INT` conditional jump after loading the condition `v` into `A0`. -/
theorem wp_cjInt {F t : Nat} {v : BitVec 64} (hF : BrF3 F) (hr : RegsOk ε x ls)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt t = st.length) (hs : StW s)
    (hc : CF ε.i q s (exec (guardInt A0 (st.length : Int) >>= fun _ => jumpToPcUnless F A0 ZERO t) ε.i s).2) :
    ⊢ jCtx ε Φ -∗
      KD ε Φ q (exec (guardInt A0 (st.length : Int) >>= fun _ => jumpToPcUnless F A0 ZERO t) ε.i s).2
        ls (st ++ [v]) -∗
      KF ε Φ (exec (guardInt A0 (st.length : Int) >>= fun _ => jumpToPcUnless F A0 ZERO t) ε.i s).2
        st.length -∗
      ▷ KJ ε Φ t -∗ tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  obtain ⟨cg, cj⟩ := CF.bind (f := fun _ => jumpToPcUnless F A0 ZERO t)
    (fun σ => guardInt_spec _ _ σ) (fun σ => jumpToPcUnless_spec _ _ _ _ σ) hs hc
  have hsg := (ext_exec (fun σ => guardInt_spec A0 (st.length : Int) σ) ε.i hs).sw
  simp only [exec_bind]
  iintro #Hj D K KJ #Ht R #HV
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_guardInt (x := x) (f := f) (show A0 < 32 by decide) (by decide) hs cg) $$ Hc
  iintro !>
  isplit
  · iintro %hg
    unfold KD
    iapply D $$ %(Ext.guards_ne (jtu_ext hsg) hg) %_ %f %⟨hr.upd (show T0 ∈ callerSaved by decide) _, hf⟩ R
  · have hr1 : RegsOk ε (updX (if s.stype.getD (st.length : Int).toNat 0 = AT_INT then x
        else updX x T0 (x A0 >>> BitVec.ofInt 6 (48 : Int))) A0
          ((x A0).extractLsb' 0 32 |>.signExtend 64)) ls := by
      split
      · exact hr.upd (by decide) _
      · exact (hr.upd (show T0 ∈ callerSaved by decide) _).upd (by decide) _
    iapply (wp_cjTail (v := v) (show A0 < 32 by decide) (show ZERO < 32 by decide) hF hr1 hf hls hd hsg cj)
      $$ Hj K KJ [] R HV
    by_cases hb : s.stype.getD st.length 0 = AT_INT
    · obtain ⟨e1, e2, e3⟩ := guardInt_types_triv (r := A0) (i := ε.i) hb
      iapply (tyOk_congr e1 e2 e3)
      iapply tyOk_pop $$ Ht
    · iapply (tyOk_refined (guardInt_types hb))
      isplitl []
      · iexact Ht
      · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

end


theorem callHelper_types (h : Nat) (i : JIn) (s : JS) :
    (exec (callHelper h) i s).2.stype = s.stype ∧ (exec (callHelper h) i s).2.ssrc = s.ssrc ∧
    (exec (callHelper h) i s).2.ltype = s.ltype := by
  simp [callHelper, exec_bind, exec_spillLocals, LD, JALR, exec_put]

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

open Std.Do in
/-- The generic conditional jump (calling `rt_truthy`) after loading the condition into `A0`. -/
theorem wp_cjGen {F t : Nat} {v : BitVec 64} (hF : BrF3 F) (hr : RegsOk ε x ls) (hv : x A0 = v)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt t = st.length) (hs : StW s)
    (hc : CF ε.i q s (exec (callHelper H_TRUTHY >>= fun _ => ANDI A0 A0 0xff >>= fun _ =>
      jumpToPcUnless F A0 ZERO t) ε.i s).2) :
    ⊢ jCtx ε Φ -∗
      KF ε Φ (exec (callHelper H_TRUTHY >>= fun _ => ANDI A0 A0 0xff >>= fun _ =>
        jumpToPcUnless F A0 ZERO t) ε.i s).2 st.length -∗
      ▷ KJ ε Φ t -∗ tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ □ valOk v -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  subst hv
  have pa : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ ANDI A0 A0 0xff ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [ANDI_eq _ (by decide) (by decide)]; exact put_spec _ σ
  have pt : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (ANDI A0 A0 0xff >>= fun _ => jumpToPcUnless F A0 ZERO t)
      ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [ANDI_eq _ (by decide) (by decide)]; mvcgen
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => ANDI A0 A0 0xff >>= fun _ => jumpToPcUnless F A0 ZERO t)
    (fun σ => callHelper_spec _ σ) (fun σ => pt σ) hs hc
  have s1 := (ext_exec (fun σ => callHelper_spec H_TRUTHY σ) ε.i hs).sw
  obtain ⟨c1, c2⟩ := CF.bind (f := fun _ => jumpToPcUnless F A0 ZERO t) pa
    (fun σ => jumpToPcUnless_spec _ _ _ _ σ) s1 c1
  have s2 := (ext_exec pa ε.i s1).sw
  simp only [exec_bind]
  iintro #Hj K KJ #Ht R #Hv #HV
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_truthy hr hls hs c0) $$ Hj Hv R
  iintro !> %x' %f' %⟨hr', hfa, -⟩ R
  iapply (wp_ANDI (show A0 < 32 by decide) (show A0 < 32 by decide) s1 c1) $$ Hc
  iintro !>
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_TRUTHY ε.i s
  obtain ⟨e4, e5, e6⟩ : (exec (ANDI A0 A0 0xff) ε.i (exec (callHelper H_TRUTHY) ε.i s).2).2.stype = s.stype ∧
      (exec (ANDI A0 A0 0xff) ε.i (exec (callHelper H_TRUTHY) ε.i s).2).2.ssrc = s.ssrc ∧
      (exec (ANDI A0 A0 0xff) ε.i (exec (callHelper H_TRUTHY) ε.i s).2).2.ltype = s.ltype := by
    simp [ANDI, exec_put, e1, e2, e3]
  iapply (wp_cjTail (v := x A0) (show A0 < 32 by decide) (show ZERO < 32 by decide) hF
    (hr'.upd (by decide) _) (hf.trans hfa.fkeep) hls hd s2 c2) $$ Hj K KJ [] R HV
  iapply (tyOk_congr e4 e5 e6)
  iapply tyOk_pop $$ Ht

end



section
open Std.Do

theorem cjB_spec (r : Nat) (k : Int) (F a b t : Nat) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (guardBool r k >>= fun _ => jumpToPcUnless F a b t) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen

theorem cjI_spec (r : Nat) (k : Int) (F a b t : Nat) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (guardInt r k >>= fun _ => jumpToPcUnless F a b t) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen

theorem cjG_spec (F t : Nat) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (callHelper H_TRUTHY >>= fun _ => ANDI A0 A0 0xff >>= fun _ =>
      jumpToPcUnless F A0 ZERO t) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  rw [ANDI_eq _ (by decide) (by decide)]; mvcgen

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

omit G HG in
theorem cjF_br (op : Nat) : BrF3 (cjF op) := by
  unfold cjF BrF3; split <;> decide

open Std.Do in
/-- `JMP_IF_FALSE t`/`JMP_IF_TRUE t` (with feedback). -/
theorem wp_CJ {op : Nat} {v : BitVec 64} (hop : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE)
    (hfb : fbAt ε.i pc ≠ 0) (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 1)) = st.length) (hms : st.length < ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [v]).length) ε.i s).2 ls (st ++ [v]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [v]).length) ε.i s).2 st.length -∗
      ▷ KJ ε Φ (ε.i.fc.u16 (pc + 1)) -∗ tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj D K KJ #Ht R #HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hk : (((st ++ [v]).length : Nat) : Int) - 1 = (st.length : Int) := by simp
  simp only [exec_CJ hop hfb] at hc ⊢
  rw [exec_genCJ (by omega) (by omega)] at hc ⊢
  simp only [hk, Int.toNat_natCast] at hc ⊢
  generalize hL : ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + (st.length : Int)) * 8) = L at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ L } := StW.app hs (by simp) rfl rfl
  have hl1 : ({ s with buf := s.buf ++ L } : JS).buf.length = s.buf.length + L.length := by simp
  -- the load of the condition and the rest of the code
  have split : ∀ {T : JM Unit}, (∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ T ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) →
      CF ε.i q s (exec T ε.i { s with buf := s.buf ++ L }).2 →
      Seg (compile ε.i).buf s.buf.length L ∧ CF ε.i q { s with buf := s.buf ++ L } (exec T ε.i { s with buf := s.buf ++ L }).2 :=
    fun hT h => by
      obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec hT ε.i hs1) h
      exact ⟨CF.app hs rfl c0, c1⟩
  have hj1 : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [v])).length := by simp; omega
  have hval : (ls ++ (st ++ [v]))[ε.i.fc.nlocals + st.length] = v := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  have ld : Seg (compile ε.i).buf s.buf.length L →
      (⊢ jCtx ε Φ -∗ jRes ε Φ ls (st ++ [v]) -∗
        ▷ (∀ x', Iris.BI.BIBase.pure (RegsOk ε x' ls ∧ x' A0 = v) -∗ jRes ε Φ ls (st ++ [v]) -∗ □ valOk v -∗
          WP (AExpr.run ⟨ipc ε.B ({ s with buf := s.buf ++ L } : JS).buf.length, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}) := by
    intro hC
    subst hL
    iintro #Hj R K
    iapply (wp_ldF (ls := ls) (st := st ++ [v]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
      hC hr (by push_cast; rfl) hj1 (by omega)) $$ Hj R
    iintro !> R #Hv
    rw [hl1]
    rw [hval] at *
    iapply K $$ %_ %⟨(hr.scr _ _).upd (by decide) _, updX_same _ _ _ (by decide)⟩ R Hv
  by_cases h1 : strategy ε.i pc = S_BOOL ∨ s.stype.getD st.length 0 = AT_BOOL
  · rw [if_pos h1] at hc ⊢
    obtain ⟨hC, c1⟩ := split (cjB_spec _ _ _ _ _ _) hc
    iapply (ld hC) $$ Hj R
    iintro !> %x' %⟨hr', hv'⟩ R #Hv
    iapply (wp_cjBool (cjF_br op) hr' hv' hf hls hd hs1 c1) $$ Hj D K KJ [] R HV
    iapply (tyOk_congr (s := s) (s' := { s with buf := s.buf ++ L }) rfl rfl rfl) $$ Ht
  · rw [if_neg h1] at hc ⊢
    by_cases h2 : strategy ε.i pc = S_INT
    · rw [if_pos h2] at hc ⊢
      obtain ⟨hC, c1⟩ := split (cjI_spec _ _ _ _ _ _) hc
      iapply (ld hC) $$ Hj R
      iintro !> %x' %⟨hr', -⟩ R #Hv
      iapply (wp_cjInt (v := v) (cjF_br op) hr' hf hls hd hs1 c1) $$ Hj D K KJ [] R HV
      iapply (tyOk_congr (s := s) (s' := { s with buf := s.buf ++ L }) rfl rfl rfl) $$ Ht
    · rw [if_neg h2] at hc ⊢
      obtain ⟨hC, c1⟩ := split (cjG_spec _ _) hc
      iapply (ld hC) $$ Hj R
      iintro !> %x' %⟨hr', hv'⟩ R #Hv
      iapply (wp_cjGen (cjF_br op) hr' hv' hf hls hd hs1 c1) $$ Hj K KJ [] R Hv HV
      iapply (tyOk_congr (s := s) (s' := { s with buf := s.buf ++ L }) rfl rfl rfl) $$ Ht

end

end SafeJIT.Jit
