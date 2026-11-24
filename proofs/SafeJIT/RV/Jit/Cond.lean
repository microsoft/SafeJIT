import SafeJIT.RV.Jit.Intf.Cond
import SafeJIT.RV.Jit.Intf.Ops

set_option linter.unusedSectionVars false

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

/-! ## Calls into the runtime -/

theorem helpers_img (h : Nat) (hh : h < 11) :
    (postText.drop (10688 + 8 * h)).take (bytesOf 8 (helperFn h)).length = bytesOf 8 (helperFn h) := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | h
  all_goals first | omega | decide +kernel

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.rt_truthy_spec.Stmt]
omit HG in
theorem rtCtx_helper {pm : Perm} (h : Nat) (hh : h < 11) :
    rtCtx pm ⊢ ptsN (helpersAddr + BitVec.ofNat 64 (8 * h)) .discard pm 8 (helperFn h) := by
  have e : (&_etext#64 + BitVec.ofNat 64 (10688 + 8 * h)) = helpersAddr + BitVec.ofNat 64 (8 * h) := by
    apply BitVec.eq_of_toNat_eq; simp [helpersAddr, BitVec.toNat_add]; omega
  rw [ptsN_eq_bytes, ← e]
  iintro #HC
  ihave ⟨-, -, -, HI⟩ := rtCtx_open $$ HC
  iapply (roImg_bytes (pm := pm) (10688 + 8 * h) _ (helpers_img h hh) (by unfold postTextLen; omega)) $$ HI

end

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.rt_truthy_spec.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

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

spec_holds wp_callHelper := by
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

theorem bool_iff (v : BitVec 64) :
    (v ^^^ V_FALSE < (BitVec.ofInt 12 (2 : Int)).signExtend 64) ↔ (v = V_TRUE ∨ v = V_FALSE) := by
  rw [show (BitVec.ofInt 12 (2 : Int)).signExtend 64 = 2#64 by decide]
  unfold V_TRUE V_FALSE; bv_decide

section
variable [G : EngineGS]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.rt_truthy_spec.Stmt]
variable {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

open Std.Do in

spec_holds wp_guardBool := by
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
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.rt_truthy_spec.Stmt]
variable {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

open Std.Do in

spec_holds wp_guardInt := by
  rw [guardInt_eq] at hc ⊢
  iintro #Hc K
  by_cases ht : s.stype.getD k.toNat 0 = AT_INT
  · simp only [ht, if_true] at hc ⊢
    iapply (wp_SEXT_W h1 h1 hs hc) $$ Hc
    iintro !>
    icases K with ⟨-, K⟩
    iapply K; ipureintro; simp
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
    iapply K; ipureintro; right
    rename_i hb
    rename_i hb
    simp [brCond, BNE, updX, T0, S4] at hb
    unfold Sep.Bc.IsInt
    rw [hb, show (20 : Nat) = S4 from rfl, h4]; decide

end

/-! ## Refinement of the type of the popped stack top -/

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.rt_truthy_spec.Stmt]

end

/-! ## Calls of runtime helpers -/

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.rt_truthy_spec.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- A call of `rt_truthy` on `A0`. -/
theorem wp_truthy (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals) (hs : StW s)
    (hc : CF ε.i q s (exec (callHelper H_TRUTHY) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ □ valOk (x A0) -∗ jRes ε Φ ls st -∗
      ▷ (∀ x' f', ⌜RegsOk ε x' ls ∧ FAgS f f' ∧ (x' A0 = 0 ∨ x' A0 = 1) ∧
          Bc.Truthy (x A0) (decide (x' A0 = 1))⌝ -∗ jRes ε Φ ls st -∗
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
  iintro %x' %f' %⟨hcl, hfa, h01, htr⟩ HW
  have e1 : ∀ (y : Nat → BitVec 64) v, updX y RA v 1 = v := fun y v => updX_same _ _ _ (by decide)
  rw [e1, ipc_even ht]
  ihave R := HclW $$ HW
  iapply K $$ [] [R]
  · ipureintro
    refine ⟨hr1.clob hcl, hfa, h01, ?_⟩
    rwa [updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide)] at htr
  · iapply jRes_ofM $$ R

end

/-! ## The step of a conditional jump -/

theorem jtu_types (F a b t : Nat) (i : JIn) (s : JS) :
    (exec (jumpToPcUnless F a b t) i s).2.stype = s.stype ∧ (exec (jumpToPcUnless F a b t) i s).2.ssrc = s.ssrc ∧
    (exec (jumpToPcUnless F a b t) i s).2.ltype = s.ltype := by
  exact (jtu_keeps F a b t i s).2

section
variable [G : EngineGS] [HG : HeapGS]
theorem jResP_drop {ε : JEnv} {Φ : Byte → IP} {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat}
    {x : Nat → BitVec 64} {ls st : List (BitVec 64)} {v : BitVec 64} (h : st.length ≤ pb) :
    jResP ε Φ pk pa pb x ls (st ++ [v]) ⊢ jRes ε Φ ls st :=
  (jResP_pop (v := v)).trans (jResP_to h)
end

theorem jtu_ext {F a b t : Nat} {i : JIn} {s : JS} (hs : StW s) : Ext s (exec (jumpToPcUnless F a b t) i s).2 :=
  ext_exec (fun σ => jumpToPcUnless_spec _ _ _ _ σ) i hs

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.rt_truthy_spec.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

spec_holds wp_cjTail := by
  iintro #Hj K KJ #Ht R #HV
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨e1, e2, e3⟩ := jtu_types F a b t ε.i s
  iapply (wp_jumpToPcUnless (x := x) (f := f) ha hb hF hs hc).2 $$ Hc
  iintro !>
  split
  · rename_i hbr
    unfold KF
    iapply K $$ %x %f %ls %st %⟨hr, hf, hls, rfl, hRF hbr⟩ [] R HV
    iapply (tyOk_congr e1 e2 e3) $$ Ht
  · rename_i hbr
    iintro !>
    unfold KJ
    iapply KJ $$ %s %x %f %ls %st %⟨hh, hr, hf, hls, hd, (wp_jumpToPcUnless (B := ε.B) (x := x) (f := f) (Φ := Φ) (E := ⊤) ha hb hF hs hc).1,
      hRJ (by simpa using hbr)⟩ [] R HV
    iapply tyOk_ltV $$ Ht

end

/-! ## Type states after guards -/

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.rt_truthy_spec.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- The `S_BOOL` conditional jump after loading the condition `v` into `A0`. -/
theorem wp_cjBool {F t : Nat} {v : BitVec 64} {p : JS} {RF RJ : List (BitVec 64) → List (BitVec 64) → Prop}
    (hF : BrF3 F) (hr : RegsOk ε x ls) (hv : x A0 = v)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt t = st.length) (hs : StW s)
    (hpb : st.length ≤ p.pb) {hd' : List Int} (hh : s.head = hd')
    (hc : CF ε.i q s (exec (guardBool A0 (st.length : Int) >>= fun _ => jumpToPcUnless F A0 S3 t) ε.i s).2)
    (hRF : v = V_TRUE ∨ v = V_FALSE → brCond F v V_FALSE = true → RF ls st)
    (hRJ : v = V_TRUE ∨ v = V_FALSE → brCond F v V_FALSE = false → RJ ls st) :
    ⊢ jCtx ε Φ -∗
      KDP ε Φ q (exec (guardBool A0 (st.length : Int) >>= fun _ => jumpToPcUnless F A0 S3 t) ε.i s).2
        p ls (st ++ [v]) -∗
      KF ε Φ (exec (guardBool A0 (st.length : Int) >>= fun _ => jumpToPcUnless F A0 S3 t) ε.i s).2
        st.length RF -∗
      ▷ KJ ε Φ t hd' RJ -∗ tyOk s ls (st ++ [v]) -∗ jResP ε Φ p.pkind p.parg p.pb x ls (st ++ [v]) -∗ ▷ VC -∗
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
    ihave %hbv : ⌜v = V_TRUE ∨ v = V_FALSE⌝ $$ [Ht]
    · unfold tyOk; icases Ht with ⟨-, #Hs, -⟩
      ihave Hv := Hs $$ %st.length %v %(by simp)
      iapply (show tyV (s.stype.getD st.length 0) v ⊢ ⌜v = V_TRUE ∨ v = V_FALSE⌝ by
        rw [hb]; unfold tyV; iintro ⟨-, %h⟩; ipureintro; exact h.1 rfl) $$ Hv
    have hS3 : x S3 = V_FALSE := hr.2.2.2.2.1
    ihave R := jResP_drop hpb $$ R
    iapply (wp_cjTail (show A0 < 32 by decide) (show S3 < 32 by decide) hF hr hf hls hd hs hh cj
      (fun h => hRF hbv (by rwa [hv, hS3] at h)) (fun h => hRJ hbv (by rwa [hv, hS3] at h)))
      $$ Hj K KJ [] R HV
    iapply tyOk_pop $$ Ht
  · iapply (wp_guardBool (x := x) (f := f) (show A0 < 32 by decide) (by simpa using hb) hr.1
      hr.2.2.2.2.1 hs cg) $$ Hc
    iintro !>
    rw [hv]
    split
    · rename_i hbv
      have eA : updX x T0 1 A0 = v := by rw [updX_ne _ _ _ _ (by decide)]; exact hv
      have eS : updX x T0 1 S3 = V_FALSE := by rw [updX_ne _ _ _ _ (by decide)]; exact hr.2.2.2.2.1
      ihave R := jResP_drop hpb $$ R
      iapply (wp_cjTail (show A0 < 32 by decide) (show S3 < 32 by decide) hF
        (hr.upd (show T0 ∈ callerSaved by decide) 1) hf hls hd hsg
        ((head_exec (fun hd => HK.guardBool_spec hd _ _) _ _).trans hh) cj
        (fun h => hRF (hv ▸ hbv) (by rwa [eA, eS] at h)) (fun h => hRJ (hv ▸ hbv) (by rwa [eA, eS] at h)))
        $$ Hj K KJ [] R HV
      iapply (tyOk_refined (guardBool_types hb))
      isplitl []
      · iexact Ht
      · iapply (tyV_triv (by decide) (fun _ => hbv))
    · unfold KDP
      ihave R := jResP_agree (x := x) (y := updX x T0 0) (fun k _ _ => updX_ne _ _ _ _ (preg_nT0 k)) $$ R
      iapply D $$ %(Ext.guards_ne (jtu_ext hsg) (guardBool_guards (by simpa using hb) cg)) %_ %f
        %⟨hr.upd (show T0 ∈ callerSaved by decide) 0, hf⟩ R

/-- The `S_INT` conditional jump after loading the condition `v` into `A0`. -/
theorem wp_cjInt {F t : Nat} {v : BitVec 64} {p : JS} {RF RJ : List (BitVec 64) → List (BitVec 64) → Prop}
    (hF : BrF3 F) (hr : RegsOk ε x ls) (hv : x A0 = v)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt t = st.length) (hs : StW s)
    (hpb : st.length ≤ p.pb) {hd' : List Int} (hh : s.head = hd')
    (hc : CF ε.i q s (exec (guardInt A0 (st.length : Int) >>= fun _ => jumpToPcUnless F A0 ZERO t) ε.i s).2)
    (hRF : Bc.IsInt v → brCond F ((v.extractLsb' 0 32).signExtend 64) 0 = true → RF ls st)
    (hRJ : Bc.IsInt v → brCond F ((v.extractLsb' 0 32).signExtend 64) 0 = false → RJ ls st) :
    ⊢ jCtx ε Φ -∗
      KDP ε Φ q (exec (guardInt A0 (st.length : Int) >>= fun _ => jumpToPcUnless F A0 ZERO t) ε.i s).2
        p ls (st ++ [v]) -∗
      KF ε Φ (exec (guardInt A0 (st.length : Int) >>= fun _ => jumpToPcUnless F A0 ZERO t) ε.i s).2
        st.length RF -∗
      ▷ KJ ε Φ t hd' RJ -∗ tyOk s ls (st ++ [v]) -∗ jResP ε Φ p.pkind p.parg p.pb x ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  obtain ⟨cg, cj⟩ := CF.bind (f := fun _ => jumpToPcUnless F A0 ZERO t)
    (fun σ => guardInt_spec _ _ σ) (fun σ => jumpToPcUnless_spec _ _ _ _ σ) hs hc
  have hsg := (ext_exec (fun σ => guardInt_spec A0 (st.length : Int) σ) ε.i hs).sw
  simp only [exec_bind]
  iintro #Hj D K KJ #Ht R #HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %htI := tyOk_topInt $$ Ht
  iapply (wp_guardInt (x := x) (f := f) (show A0 < 32 by decide) (by decide) hs hr.2.2.2.2.2.1 cg) $$ Hc
  iintro !>
  isplit
  · iintro %hg
    unfold KDP
    ihave R := jResP_agree (x := x) (y := updX x T0 (x A0 >>> BitVec.ofInt 6 (48 : Int)))
      (fun k _ _ => updX_ne _ _ _ _ (preg_nT0 k)) $$ R
    iapply D $$ %(Ext.guards_ne (jtu_ext hsg) hg) %_ %f %⟨hr.upd (show T0 ∈ callerSaved by decide) _, hf⟩ R
  · iintro %hI
    have hr1 : RegsOk ε (updX (if s.stype.getD (st.length : Int).toNat 0 = AT_INT then x
        else updX x T0 (x A0 >>> BitVec.ofInt 6 (48 : Int))) A0
          ((x A0).extractLsb' 0 32 |>.signExtend 64)) ls := by
      split
      · exact hr.upd (by decide) _
      · exact (hr.upd (show T0 ∈ callerSaved by decide) _).upd (by decide) _
    have h0 := hr1.1
    have hvI : Bc.IsInt v := by
      rcases hI with h | h
      · exact htI (by simpa using h)
      · exact hv ▸ h
    ihave R := jResP_drop hpb $$ R
    iapply (wp_cjTail (show A0 < 32 by decide) (show ZERO < 32 by decide) hF hr1 hf hls hd hsg
      ((head_exec (fun hd => HK.guardInt_spec hd _ _) _ _).trans hh) cj
      (fun h => hRF hvI (by rwa [show ZERO = 0 from rfl, h0, updX_same _ _ _ (by decide), hv] at h))
      (fun h => hRJ hvI (by rwa [show ZERO = 0 from rfl, h0, updX_same _ _ _ (by decide), hv] at h)))
      $$ Hj K KJ [] R HV
    by_cases hb : s.stype.getD st.length 0 = AT_INT
    · obtain ⟨e1, e2, e3⟩ := guardInt_types_triv (r := A0) (i := ε.i) hb
      iapply (tyOk_congr e1 e2 e3)
      iapply tyOk_pop $$ Ht
    · iapply (tyOk_refined (guardInt_types hb))
      isplitl []
      · iexact Ht
      · iapply (tyV_triv (by decide) (fun h => absurd h (by decide))
          (fun _ => hv ▸ hI.resolve_left (by simpa using hb)))

end

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.rt_truthy_spec.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

open Std.Do in
/-- The generic conditional jump (calling `rt_truthy`) after loading the condition into `A0`. -/
theorem wp_cjGen {F t : Nat} {v : BitVec 64} {RF RJ : List (BitVec 64) → List (BitVec 64) → Prop}
    (hF : BrF3 F) (hr : RegsOk ε x ls) (hv : x A0 = v)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt t = st.length) (hs : StW s)
    {hd' : List Int} (hh : s.head = hd')
    (hc : CF ε.i q s (exec (callHelper H_TRUTHY >>= fun _ => ANDI A0 A0 0xff >>= fun _ =>
      jumpToPcUnless F A0 ZERO t) ε.i s).2)
    (hRF : ∀ w : BitVec 64, (w = 0 ∨ w = 1) → Bc.Truthy v (decide (w = 1)) →
      brCond F (w &&& (BitVec.ofInt 12 0xff).signExtend 64) 0 = true → RF ls st)
    (hRJ : ∀ w : BitVec 64, (w = 0 ∨ w = 1) → Bc.Truthy v (decide (w = 1)) →
      brCond F (w &&& (BitVec.ofInt 12 0xff).signExtend 64) 0 = false → RJ ls st) :
    ⊢ jCtx ε Φ -∗
      KF ε Φ (exec (callHelper H_TRUTHY >>= fun _ => ANDI A0 A0 0xff >>= fun _ =>
        jumpToPcUnless F A0 ZERO t) ε.i s).2 st.length RF -∗
      ▷ KJ ε Φ t hd' RJ -∗ tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ □ valOk v -∗ ▷ VC -∗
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
  iintro !> %x' %f' %⟨hr', hfa, h01, htr⟩ R
  iapply (wp_ANDI (show A0 < 32 by decide) (show A0 < 32 by decide) s1 c1) $$ Hc
  iintro !>
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_TRUTHY ε.i s
  obtain ⟨e4, e5, e6⟩ : (exec (ANDI A0 A0 0xff) ε.i (exec (callHelper H_TRUTHY) ε.i s).2).2.stype = s.stype ∧
      (exec (ANDI A0 A0 0xff) ε.i (exec (callHelper H_TRUTHY) ε.i s).2).2.ssrc = s.ssrc ∧
      (exec (ANDI A0 A0 0xff) ε.i (exec (callHelper H_TRUTHY) ε.i s).2).2.ltype = s.ltype := by
    simp [ANDI, exec_put, e1, e2, e3]
  have h0 := (hr'.upd (j := A0) (by decide) (x' A0 &&& (BitVec.ofInt 12 0xff).signExtend 64)).1
  ihave R := jRes_pop $$ R
  iapply (wp_cjTail (show A0 < 32 by decide) (show ZERO < 32 by decide) hF
    (hr'.upd (by decide) _) (hf.trans hfa.fkeep) hls hd s2 (by
      rw [← hh, ← head_exec (fun hd => HK.callHelper_spec hd H_TRUTHY) ε.i s]; simp [ANDI, exec_put]) c2
    (fun h => hRF _ h01 htr (by rwa [show ZERO = 0 from rfl, h0, updX_same _ _ _ (by decide)] at h))
    (fun h => hRJ _ h01 htr (by rwa [show ZERO = 0 from rfl, h0, updX_same _ _ _ (by decide)] at h)))
    $$ Hj K KJ [] R HV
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
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Sep.rt_truthy_spec.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

omit G HG in
theorem cjF_br (op : Nat) : BrF3 (cjF op) := by
  unfold cjF BrF3; split <;> decide

/-! The truthiness that each strategy of a conditional jump tests. -/

omit G HG in
theorem cjR_bool {op : Nat} (hop : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE) {v : BitVec 64}
    (hb : v = V_TRUE ∨ v = V_FALSE) :
    (brCond (cjF op) v V_FALSE = true → Bc.Truthy v (!decide (op = Op.JMP_IF_TRUE))) ∧
    (brCond (cjF op) v V_FALSE = false → Bc.Truthy v (decide (op = Op.JMP_IF_TRUE))) := by
  unfold Bc.Truthy Bc.IsInt Bc.vTrue Bc.vFalse Bc.vNull Bc.vUndef
  rcases hop with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

omit G HG in
theorem cjR_int {op : Nat} (hop : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE) {v : BitVec 64}
    (hi : Bc.IsInt v) :
    (brCond (cjF op) ((v.extractLsb' 0 32).signExtend 64) 0 = true → Bc.Truthy v (!decide (op = Op.JMP_IF_TRUE))) ∧
    (brCond (cjF op) ((v.extractLsb' 0 32).signExtend 64) 0 = false → Bc.Truthy v (decide (op = Op.JMP_IF_TRUE))) := by
  unfold Bc.Truthy Bc.IsInt Bc.lo32 Bc.vTrue Bc.vFalse Bc.vNull Bc.vUndef at *
  rcases hop with rfl | rfl <;> simp +decide only [cjF, brCond, BEQ, BNE] <;> bv_decide

omit G HG in
theorem cjR_gen {op : Nat} (hop : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE) {v w : BitVec 64}
    (h01 : w = 0 ∨ w = 1) (ht : Bc.Truthy v (decide (w = 1))) :
    (brCond (cjF op) (w &&& (BitVec.ofInt 12 0xff).signExtend 64) 0 = true →
      Bc.Truthy v (!decide (op = Op.JMP_IF_TRUE))) ∧
    (brCond (cjF op) (w &&& (BitVec.ofInt 12 0xff).signExtend 64) 0 = false →
      Bc.Truthy v (decide (op = Op.JMP_IF_TRUE))) := by
  unfold Bc.Truthy at *
  rcases hop with rfl | rfl <;> rcases h01 with rfl | rfl <;> simp_all +decide
open Std.Do in

spec_holds wp_CJ := by
  iintro #Hj D K KJ #Ht R #HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hk : (((st ++ [v]).length : Nat) : Int) - 1 = (st.length : Int) := by simp
  simp only [exec_CJ hop hfb] at hc ⊢
  rw [exec_genCJ (by rw [hk]; unfold SmallS; omega)] at hc ⊢
  simp only [hk, Int.toNat_natCast] at hc ⊢
  generalize hL : lsW ε.i.fc.nlocals s A0 (st.length : Int) = L at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ L } := StW.app hs (by simp) rfl rfl
  have hl1 : ({ s with buf := s.buf ++ L } : JS).buf.length = s.buf.length + L.length := by simp
  -- the load of the condition and the rest of the code
  have split : ∀ {T : JM Unit}, (∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ T ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) →
      CF ε.i q s (exec T ε.i { s with buf := s.buf ++ L }).2 →
      Seg (compile ε.i).buf s.buf.length L ∧ CF ε.i q { s with buf := s.buf ++ L } (exec T ε.i { s with buf := s.buf ++ L }).2 :=
    fun hT h => by
      obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec hT ε.i hs1) h
      exact ⟨CF.app hs rfl c0, c1⟩
  have hvk : st.length < s.pb ∨ s.virt = true := by
    cases e : s.virt
    · exact .inl (by have := hvf e; omega)
    · exact .inr rfl
  have ld : Seg (compile ε.i).buf s.buf.length L →
      (⊢ jCtx ε Φ -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [v]) -∗
        ▷ (∀ x', Iris.BI.BIBase.pure (RegsOk ε x' ls ∧ x' A0 = v) -∗
          jResP ε Φ s.pkind s.parg s.pb x' ls (st ++ [v]) -∗ □ valOk v -∗
          WP (AExpr.run ⟨ipc ε.B ({ s with buf := s.buf ++ L } : JS).buf.length, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}) := by
    intro hC
    subst hL
    iintro #Hj R K
    iapply (wp_fetch (s := s) (st := st ++ [v]) (k := st.length) (show A0 < 32 by decide) (by decide) (by decide)
      hC hr hls (by simp) (by omega) hvk) $$ Hj R
    simp only [List.getElem_concat_length]
    iintro !> %x1 %⟨e1, e2⟩ R #Hv
    rw [hl1]
    ihave R := jResP_agree (x := x) (y := x1)
      (fun k _ _ => e2 _ (preg_nA0 k) (preg_nT6 k)) $$ R
    iapply K $$ %_ %⟨hr.fetch (show A0 ∈ callerSaved by decide) e2, e1⟩ R Hv
  by_cases h1 : strategy ε.i pc = S_BOOL ∨ s.stype.getD st.length 0 = AT_BOOL
  · rw [if_pos h1] at hc ⊢
    obtain ⟨hC, c1⟩ := split (cjB_spec _ _ _ _ _ _) hc
    iapply (ld hC) $$ Hj R
    iintro !> %x' %⟨hr', hv'⟩ R #Hv
    iapply (wp_cjBool (p := s) (cjF_br op) hr' hv' hf hls hd hs1 hpb rfl c1
      (fun hb h => ⟨rfl, rfl, (cjR_bool hop hb).1 h⟩) (fun hb h => ⟨rfl, rfl, (cjR_bool hop hb).2 h⟩)) $$ Hj D K KJ [] R HV
    iapply (tyOk_congr (s := s) (s' := { s with buf := s.buf ++ L }) rfl rfl rfl) $$ Ht
  · rw [if_neg h1] at hc ⊢
    by_cases h2 : strategy ε.i pc = S_INT
    · rw [if_pos h2] at hc ⊢
      obtain ⟨hC, c1⟩ := split (cjI_spec _ _ _ _ _ _) hc
      iapply (ld hC) $$ Hj R
      iintro !> %x' %⟨hr', hv'⟩ R #Hv
      iapply (wp_cjInt (v := v) (p := s) (cjF_br op) hr' hv' hf hls hd hs1 hpb rfl c1
        (fun hi h => ⟨rfl, rfl, (cjR_int hop hi).1 h⟩) (fun hi h => ⟨rfl, rfl, (cjR_int hop hi).2 h⟩)) $$ Hj D K KJ [] R HV
      iapply (tyOk_congr (s := s) (s' := { s with buf := s.buf ++ L }) rfl rfl rfl) $$ Ht
    · rw [if_neg h2] at hc ⊢
      have hv0 : s.virt = false := by
        cases e : s.virt
        · rfl
        · exfalso; rcases hvs e with h | h | h
          · exact h1 (.inl h)
          · exact h2 h
          · exact h1 (.inr h)
      obtain ⟨hC, c1⟩ := split (cjG_spec _ _) hc
      iapply (ld hC) $$ Hj R
      iintro !> %x' %⟨hr', hv'⟩ R #Hv
      ihave R := jResP_to (show (st ++ [v]).length ≤ s.pb by have := hvf hv0; simp; omega) $$ R
      iapply (wp_cjGen (cjF_br op) hr' hv' hf hls hd hs1 rfl c1
        (fun _ h01 ht h => ⟨rfl, rfl, (cjR_gen hop h01 ht).1 h⟩)
        (fun _ h01 ht h => ⟨rfl, rfl, (cjR_gen hop h01 ht).2 h⟩)) $$ Hj K KJ [] R Hv HV
      iapply (tyOk_congr (s := s) (s' := { s with buf := s.buf ++ L }) rfl rfl rfl) $$ Ht

end

end SafeJIT.Jit
