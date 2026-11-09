import JuicySteak.Prog.FmtArgs
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! # `snprintf` and `sprintf`

Both build a buffer sink `{NULL, buf, cap, 0}` in their frame, call `__fmt` directly and
terminate the output. -/

/-- A buffer sink at `o` writing at most `cap - 1` bytes of `buf`. -/
def bufSink (o buf cap : Addr) : Sink := ⟨o, 0, buf, cap, cap.toNat - 1⟩

def snprintfAddr : Addr := &snprintf#64

/-- What `snprintf` may write: its frame and those below, the buffer, `fmt_e`'s statics. -/
def snFoot (sp buf : Addr) (cap : Nat) (a : Addr) : Prop :=
  InR (sp - 1328#64) 1328 a ∨ InR buf cap a ∨ InR eStatic 1300 a

/-- The continuation of `snprintf(buf, cap, …)`: some output `out` of at most `m` bytes was
formatted, its first `cap - 1` bytes are stored and terminated, and its length (or `-1`) returned. -/
def SnK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (m : Nat) : Prop :=
  ∀ x' f' μ' os' (out : List Byte), FAg f f' → Clobbers x x' callerSaved →
    Frame μ μ' (snFoot (x 2) (x 10) (x 11).toNat) → KeepPerm μ μ' → textSegment.loaded μ' →
    out.length ≤ m →
    (∀ j < min out.length ((x 11).toNat - 1), μ'.load (x 10 + BitVec.ofNat 64 j) 1 = some (out.getD j 0)) →
    μ'.load (x 10 + BitVec.ofNat 64 (min out.length ((x 11).toNat - 1))) 1 = some 0 →
    x' 10 = (if 0x7fffffff < out.length then 0xffffffffffffffff#64 else BitVec.ofNat 64 out.length) →
    os'.fs = os.fs → os'.fds = os.fds → Wp n ⟨x 1 &&& ~~~1#64, x', f', μ', os'⟩

/-- `SnK`, also learning `E → 'e' ∈ out`. -/
def SnKE (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (m : Nat) (E : Prop) : Prop :=
  ∀ x' f' μ' os' (out : List Byte), FAg f f' → Clobbers x x' callerSaved →
    Frame μ μ' (snFoot (x 2) (x 10) (x 11).toNat) → KeepPerm μ μ' → textSegment.loaded μ' →
    out.length ≤ m →
    (∀ j < min out.length ((x 11).toNat - 1), μ'.load (x 10 + BitVec.ofNat 64 j) 1 = some (out.getD j 0)) →
    μ'.load (x 10 + BitVec.ofNat 64 (min out.length ((x 11).toNat - 1))) 1 = some 0 →
    x' 10 = (if 0x7fffffff < out.length then 0xffffffffffffffff#64 else BitVec.ofNat 64 out.length) →
    os'.fs = os.fs → os'.fds = os.fds → (E → (101#8 : Byte) ∈ out) → Wp n ⟨x 1 &&& ~~~1#64, x', f', μ', os'⟩

/-- The caller-level sink of `snprintf(buf, cap, …)`. -/
abbrev callBuf (x : Nat → BitVec 64) : Sink := bufSink (x 2 - 32#64) (x 10) (x 11)

set_option maxHeartbeats 8000000 in
/-- `snprintf(buf, cap, fmt, …)` with register arguments, `cap ≠ 0` and `buf` of `cap` bytes; a
lowercase `%e` of a finite double emits an `e`. -/
theorem snprintf_spec' (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (fs : List Byte) (m : Nat)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : SpOk 1328 (x 2))
    (hcap : x 11 ≠ 0) (hW : RW μ (x 10) (x 11).toNat) (hbA : AboveSp (x 10) (x 11).toNat (x 2))
    (hbE : Disj (x 10) (x 11).toNat eStatic 1300) (hm : m + 1 < 2 ^ 64)
    (hB : Bytes μ (x 12) (fs ++ [0])) (hR : (callBuf x).Rd μ (x 12) (fs.length + 1) (x 2))
    (hnz : ∀ c ∈ fs, c ≠ 0) (hV : FmtA (callBuf x) μ (x 2) fs [x 13, x 14, x 15, x 16, x 17] m)
    (k : SnKE n x f μ os m (EObA fs [x 13, x 14, x 15, x 16, x 17])) :
    Wp n ⟨snprintfAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD; unfold dataLo dataLen at hD'
  have hW1 := hW.1.lt
  unfold snprintfAddr
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let μ1
  have hF1s : Frame μ μ1 (InR (x 2 - 128#64) 128) := by simp only [μ1]; stack_frame
  have hK1 : KeepPerm μ μ1 := by simp only [μ1]; keep_perm
  have hSB : StackBelow (InR (x 2 - 128#64) 128) (x 2) := fun a h => by unfold InR at h; bv_omega
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1s fun a h => by unfold InR at h; bv_omega
  have hD1 := hD.keep hK1
  have hD1' := hD1; unfold dataLo dataLen at hD1'
  have hA := hbA; unfold AboveSp at hA
  have hE := hbE; unfold Disj eStatic at hE
  have l1 : μ1.load (x 2 + 18446744073709551488#64 + 72#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have l2 : μ1.load (x 2 + 18446744073709551488#64 + 64#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
  have l3 : μ1.load (x 2 + 18446744073709551488#64 + 56#64) 8 = some (x 9) := by simp only [μ1]; mem_simp hD'
  have hT := rdTo_reo (s := callBuf x) (o' := x 2 - 112#64) hF1s hK1 hSB (sp' := x 2 - 128#64)
    (by bv_omega) (by show &__libc_stack ≤ (x 2 - 112#64).toNat; bv_omega) (by bv_omega)
  have e1 : x 2 + 18446744073709551488#64 = x 2 - 128#64 := by bv_omega
  have e2 : x 2 - 128#64 + 16#64 = x 2 - 112#64 := by bv_omega
  have e3 : x 2 - 128#64 + 88#64 = x 2 - 40#64 := by bv_omega
  have hso1 : SinkOk μ1 os (bufSink (x 2 - 112#64) (x 10) (x 11)) [] := by
    simp only [SinkOk, SinkData, bufSink]
    refine ⟨⟨?_, ?_, fun h0 => absurd rfl h0, fun _ => ⟨?_, ?_, ?_, by simp, fun j hj => by simp at hj⟩⟩, ?_⟩
    · exact hD1'.sub (by bv_omega) (by bv_omega)
    · rw [← e2, ← e1]; simp only [μ1]; mem_simp hD'
    · rw [← e2, ← e1]; simp only [μ1]; mem_simp hD'
    · rw [← e2, ← e1]; simp only [μ1]; mem_simp hD'
    · exact (hW.keep hK1).sub (by omega) (by omega)
    · rw [← e2, ← e1]; simp only [μ1]; mem_simp hD'; rfl
  have hAA : ArgsAt (bufSink (x 2 - 112#64) (x 10) (x 11)) μ1 (x 2 - 128#64) (x 2 - 40#64)
      [x 13, x 14, x 15, x 16, x 17] := by
    refine ⟨by bv_omega, fun j l hjl => ?_, fun i hi => ?_⟩
    · simp at hjl
      have ha : (x 2 - 40#64 + BitVec.ofNat 64 j).toNat = (x 2).toNat - 40 + j := by bv_omega
      have hW' := hD1'.sub (b := x 2 - 40#64 + BitVec.ofNat 64 j) (m := l) (by rw [ha]; bv_omega) (by rw [ha]; bv_omega)
      refine ⟨hW'.1, hW'.2.1, ⟨?_, ?_, fun h0 => absurd rfl h0, fun _ => ?_⟩, ?_⟩ <;>
        simp only [AboveSp, Disj, eStatic, bufSink] <;> rw [ha] <;> bv_omega
    · simp at hi
      obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      · rw [show x 2 - 40#64 + BitVec.ofNat 64 (8 * 0) = x 2 + 18446744073709551488#64 + 88#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 40#64 + BitVec.ofNat 64 (8 * 1) = x 2 + 18446744073709551488#64 + 96#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 40#64 + BitVec.ofNat 64 (8 * 2) = x 2 + 18446744073709551488#64 + 104#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 40#64 + BitVec.ofNat 64 (8 * 3) = x 2 + 18446744073709551488#64 + 112#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 40#64 + BitVec.ofNat 64 (8 * 4) = x 2 + 18446744073709551488#64 + 120#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
  wp_step
  refine fmt_spec' n _ f μ1 os (bufSink (x 2 - 112#64) (x 10) (x 11)) [] fs m
    { x0 := by reg_eq hx0
      D := hD1
      sp := by reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
      ok := by
        reg_simp; rw [e1]
        refine ⟨by simp only [bufSink]; bv_omega, by unfold AboveSp; simp only [bufSink]; bv_omega,
          fun h0 => absurd rfl h0, fun _ => ⟨?_, ?_⟩⟩
        · unfold AboveSp; simp only [bufSink]; bv_omega
        · unfold Disj; simp only [bufSink]; bv_omega
      o := by reg_simp; rw [e1, e2]; rfl
      stA := by
        reg_simp; rw [e1]
        refine ⟨by unfold AboveSp eStatic; bv_omega, by unfold Disj eStatic; simp only [bufSink]; bv_omega,
          fun h0 => absurd rfl h0, fun _ => by unfold Disj eStatic; simp only [bufSink]; bv_omega⟩
      fmtB := by
        reg_simp
        exact hB.frame hF1s hK1 fun i hi h => by
          have := hR.1.lt; have := hR.2.2.1.1; unfold AboveSp at this; unfold InR at h; simp at hi; bv_omega
      fmtR := by reg_simp; rw [e1]; exact (hT _ _ hR).1
      nz := hnz } ht1 hso1 ?_ (fun _ => ⟨by simp only [bufSink]; omega, by simp; omega⟩) ?_
  · reg_simp; rw [e1, e3]; exact hV.toV hT hAA
  · intro x3 f3 μ3 os3 out hf3 hc hF3 hK3 ht3 hso3 hlen hfs3 hfds3 hE3
    have hE : EObA fs [x 13, x 14, x 15, x 16, x 17] → (101#8 : Byte) ∈ out := fun h => by
      have := hE3 (by reg_simp; rw [e1, e3]; exact h.toE hV hAA); simpa using this
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF3
    simp only [List.nil_append] at hso3
    have hK13 := hK1.trans hK3
    have hD3' := hD.keep hK13; unfold dataLo dataLen at hD3'
    have hW3 := hW.keep hK13
    have hl : μ3.load (x 2 + 18446744073709551488#64 + 40#64) 8 = some (BitVec.ofNat 64 out.length) := by
      rw [show x 2 + 18446744073709551488#64 + 40#64 = (x 2 - 112#64) + 24#64 by bv_omega]; exact hso3.2
    have nf : ∀ a, fmtFoot (x 2 + 18446744073709551488#64) (bufSink (x 2 - 112#64) (x 10) (x 11)) a →
        ¬ InR (x 2 - 72#64) 24 a := fun a h => by
      unfold fmtFoot Sink.foot bufSink at h; unfold InR at *
      rcases h with h | (h | h | h) | h
      · bv_omega
      · bv_omega
      · exact absurd h.1 (by simp)
      · simp only at h; bv_omega
      · unfold eStatic at h; bv_omega
    have fl : ∀ {j : Nat} {v : BitVec 64}, j < 3 → μ1.load (x 2 + 18446744073709551488#64 + BitVec.ofNat 64 (56 + 8 * j)) 8 = some v →
        μ3.load (x 2 + 18446744073709551488#64 + BitVec.ofNat 64 (56 + 8 * j)) 8 = some v := fun hj h =>
      hF3.load h fun i hi h' => nf _ h' (by unfold InR; bv_omega)
    have m1 := fl (j := 2) (by omega) l1
    have m2 := fl (j := 1) (by omega) l2
    have m3 := fl (j := 0) (by omega) l3
    simp only [Nat.reduceMul, Nat.reduceAdd] at m1 m2 m3
    wps hD3'
    simp only [hl, Option.getD_some]
    wp_step
    rw [if_neg hcap]
    wp_step; wp_step
    pc_cases
    wp_step; wp_step
    all_goals
      wp_step
      wps hW3
      mem_let μ4
      have hK4 : KeepPerm μ3 μ4 := by simp only [μ4]; keep_perm
      have hD4' := hD.keep (hK13.trans hK4); unfold dataLo dataLen at hD4'
      have n1 : μ4.load (x 2 + 18446744073709551488#64 + 72#64) 8 = some (x 1) := by
        simp only [μ4]; rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact m1
      have n2 : μ4.load (x 2 + 18446744073709551488#64 + 64#64) 8 = some (x 8) := by
        simp only [μ4]; rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact m2
      have n3 : μ4.load (x 2 + 18446744073709551488#64 + 56#64) 8 = some (x 9) := by
        simp only [μ4]; rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact m3
      simp only [μ4, show BitVec.extractLsb' 0 8 (0 : BitVec 64) = 0#8 from rfl] at n1 n2 n3
      wp_step; wp_step; wp_step
      pc_cases
      · wp_step; wp_step
        wps hD4'; simp only [n1, Option.getD_some]
        wps hD4'; simp only [n2, Option.getD_some]
        wps hD4'; simp only [n3, Option.getD_some]
        wp_step; wp_step
        refine k _ _ _ _ out hf3 (clobbers_restore' (B := [1, 2, 8, 9]) (by clob (fun _ _ => rfl)) ?_)
          ((hF1s.mono fun a h => ?_).trans ((hF3.mono fun a h => ?_).trans (frame_store _ _ _ fun a h => ?_)))
          (hK13.trans hK4) (loaded_store_w _ ht3 ?_) hlen (fun j hj => ?_) ?_ ?_ hfs3 hfds3 hE
        · intro j hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl <;> reg_simp
          bv_omega
        · left; unfold InR at *; bv_omega
        · unfold fmtFoot Sink.foot bufSink at h; unfold snFoot
          rcases h with h | (h | h | h) | h
          · left; unfold InR at *; bv_omega
          · left; unfold InR at *; bv_omega
          · exact absurd h.1 (by simp)
          · right; left; simp only at h; unfold InR at *; omega
          · exact .inr (.inr h)
        · right; left; simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
        · exact (hW3.sub (by bv_omega) (by bv_omega)).2.2
        · rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]
          exact (hso3.1.2.2.2 rfl).2.2.2.2 j hj
        · exact load_store_eq _ (by bv_omega) (hW3.sub (by bv_omega) (by bv_omega)).2.1
        · reg_simp
          rw [show (18446744071562067968#64 ^^^ 18446744073709551615#64) = 2147483647#64 from rfl] at hpc
          have hl64 : out.length < 2 ^ 64 := by omega
          by_cases hc : 2147483647 < out.length
          · rw [if_pos hc]; all_goals bv_omega
          · rw [if_neg hc]
            first
              | bv_omega
              | (have hv : BitVec.ofNat 64 out.length ≤ 2147483647#64 := by bv_omega
                 generalize BitVec.ofNat 64 out.length = v at hv ⊢; bv_decide)
      · wp_step
        wps hD4'; simp only [n1, Option.getD_some]
        wps hD4'; simp only [n2, Option.getD_some]
        wps hD4'; simp only [n3, Option.getD_some]
        wp_step; wp_step
        refine k _ _ _ _ out hf3 (clobbers_restore' (B := [1, 2, 8, 9]) (by clob (fun _ _ => rfl)) ?_)
          ((hF1s.mono fun a h => ?_).trans ((hF3.mono fun a h => ?_).trans (frame_store _ _ _ fun a h => ?_)))
          (hK13.trans hK4) (loaded_store_w _ ht3 ?_) hlen (fun j hj => ?_) ?_ ?_ hfs3 hfds3 hE
        · intro j hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl <;> reg_simp
          bv_omega
        · left; unfold InR at *; bv_omega
        · unfold fmtFoot Sink.foot bufSink at h; unfold snFoot
          rcases h with h | (h | h | h) | h
          · left; unfold InR at *; bv_omega
          · left; unfold InR at *; bv_omega
          · exact absurd h.1 (by simp)
          · right; left; simp only at h; unfold InR at *; omega
          · exact .inr (.inr h)
        · right; left; simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
        · exact (hW3.sub (by bv_omega) (by bv_omega)).2.2
        · rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]
          exact (hso3.1.2.2.2 rfl).2.2.2.2 j hj
        · exact load_store_eq _ (by bv_omega) (hW3.sub (by bv_omega) (by bv_omega)).2.1
        · reg_simp
          rw [show (18446744071562067968#64 ^^^ 18446744073709551615#64) = 2147483647#64 from rfl] at hpc
          have hl64 : out.length < 2 ^ 64 := by omega
          by_cases hc : 2147483647 < out.length
          · rw [if_pos hc]; all_goals bv_omega
          · rw [if_neg hc]
            first
              | bv_omega
              | (have hv : BitVec.ofNat 64 out.length ≤ 2147483647#64 := by bv_omega
                 generalize BitVec.ofNat 64 out.length = v at hv ⊢; bv_decide)

/-- `snprintf(buf, cap, fmt, …)` with register arguments, `cap ≠ 0` and `buf` of `cap` bytes. -/
theorem snprintf_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (fs : List Byte) (m : Nat)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : SpOk 1328 (x 2))
    (hcap : x 11 ≠ 0) (hW : RW μ (x 10) (x 11).toNat) (hbA : AboveSp (x 10) (x 11).toNat (x 2))
    (hbE : Disj (x 10) (x 11).toNat eStatic 1300) (hm : m + 1 < 2 ^ 64)
    (hB : Bytes μ (x 12) (fs ++ [0])) (hR : (callBuf x).Rd μ (x 12) (fs.length + 1) (x 2))
    (hnz : ∀ c ∈ fs, c ≠ 0) (hV : FmtA (callBuf x) μ (x 2) fs [x 13, x 14, x 15, x 16, x 17] m)
    (k : SnK n x f μ os m) :
    Wp n ⟨snprintfAddr, x, f, μ, os⟩ :=
  snprintf_spec' n x f μ os fs m hx0 hD htext hsp hcap hW hbA hbE hm hB hR hnz hV
    fun x' f' μ' os' out a b c d e g h i j l o _ => k x' f' μ' os' out a b c d e g h i j l o

/-- `"%.*e"` of a finite double (the second argument) emits an `e`. -/
theorem eObA_prec_e (args : List (BitVec 64)) (h : args.getD 1 0 >>> 52#6 &&& 2047#64 ≠ 2047#64) :
    EObA [37, 46, 42, 101] args := by
  refine .here _ _ (by decide) ?_
  rw [show (parseDir [46, 42, 101]).valSlot = 1 by decide]; exact h

/-- `"%.*e"` with precision at most 16 emits at most 30 bytes. -/
theorem fmtA_prec_e (s : Sink) (μ : Mem) (sp : Addr) (args : List (BitVec 64)) (h : 2 ≤ args.length)
    (hp : (argW args 0).toNat ≤ 16) : FmtA s μ sp [37, 46, 42, 101] args 30 := by
  have hd : parseDir [46, 42, 101] = ⟨false, false, false, 0, some none, 0, 101, []⟩ := rfl
  have e : (30 : Nat) = 30 + 0 := rfl
  rw [e]
  refine FmtA.dir [46, 42, 101] args 30 0 ?_ ?_
  · simp only [DirA, hd]
    refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_, fun _ => ?_, fun h => ?_, fun h => ?_⟩
    all_goals first | (simp [Dir.isInt, Dir.hasArg] at h) | skip
    · simp [Dir.nargs, Dir.hasArg]; omega
    · have hs : (argW args 0).slt 0#32 = false := by
        have : ¬ (argW args 0).slt 0#32 := by
          rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_of_msb]; · simp
          rw [BitVec.msb_eq_decide]; simp; omega
        simpa using this
      have ht : (argW args 0).toInt = (argW args 0).toNat := by
        rw [BitVec.toInt_eq_toNat_of_msb]; rw [BitVec.msb_eq_decide]; simp; omega
      simp [Dir.widthA, Dir.precVA, eMax, hs, ht]; omega
  · rw [hd]; exact FmtA.nil _

/-! ## `sprintf` -/

def sprintfAddr : Addr := &sprintf#64

/-- `sprintf`'s sink: unbounded (`cap = -1`), writing at most `m` bytes. -/
def spSink (o buf : Addr) (m : Nat) : Sink := ⟨o, 0, buf, 0xffffffffffffffff#64, m⟩

/-- The continuation of `sprintf(buf, …)`: `out` is stored and terminated in `buf`. -/
def SpK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (m : Nat) : Prop :=
  ∀ x' f' μ' os' (out : List Byte), FAg f f' → Clobbers x x' callerSaved →
    Frame μ μ' (snFoot (x 2) (x 10) (m + 1)) → KeepPerm μ μ' → textSegment.loaded μ' →
    out.length ≤ m →
    (∀ j < out.length, μ'.load (x 10 + BitVec.ofNat 64 j) 1 = some (out.getD j 0)) →
    μ'.load (x 10 + BitVec.ofNat 64 out.length) 1 = some 0 →
    x' 10 = (if 0x7fffffff < out.length then 0xffffffffffffffff#64 else BitVec.ofNat 64 out.length) →
    os'.fs = os.fs → os'.fds = os.fds → Wp n ⟨x 1 &&& ~~~1#64, x', f', μ', os'⟩

abbrev callSp (x : Nat → BitVec 64) (m : Nat) : Sink := spSink (x 2 - 32#64) (x 10) m

set_option maxHeartbeats 8000000 in
/-- `sprintf(buf, fmt, …)` with register arguments, emitting at most `m` bytes into `buf`. -/
theorem sprintf_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (fs : List Byte) (m : Nat)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : SpOk 1328 (x 2))
    (hW : RW μ (x 10) (m + 1)) (hbA : AboveSp (x 10) (m + 1) (x 2))
    (hbE : Disj (x 10) (m + 1) eStatic 1300) (hm : m + 2 < 2 ^ 64)
    (hB : Bytes μ (x 11) (fs ++ [0])) (hR : (callSp x m).Rd μ (x 11) (fs.length + 1) (x 2))
    (hnz : ∀ c ∈ fs, c ≠ 0) (hV : FmtA (callSp x m) μ (x 2) fs (regArgs x) m)
    (k : SpK n x f μ os m) :
    Wp n ⟨sprintfAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD; unfold dataLo dataLen at hD'
  have hW1 := hW.1.lt
  unfold sprintfAddr
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let μ1
  have hF1s : Frame μ μ1 (InR (x 2 - 128#64) 128) := by simp only [μ1]; stack_frame
  have hK1 : KeepPerm μ μ1 := by simp only [μ1]; keep_perm
  have hSB : StackBelow (InR (x 2 - 128#64) 128) (x 2) := fun a h => by unfold InR at h; bv_omega
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1s fun a h => by unfold InR at h; bv_omega
  have hD1 := hD.keep hK1
  have hD1' := hD1; unfold dataLo dataLen at hD1'
  have hA := hbA; unfold AboveSp at hA
  have hE := hbE; unfold Disj eStatic at hE
  have l1 : μ1.load (x 2 + 18446744073709551488#64 + 72#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have l2 : μ1.load (x 2 + 18446744073709551488#64 + 64#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
  have l3 : μ1.load (x 2 + 18446744073709551488#64 + 56#64) 8 = some (x 9) := by simp only [μ1]; mem_simp hD'
  have hT := rdTo_reo (s := callSp x m) (o' := x 2 - 112#64) hF1s hK1 hSB (sp' := x 2 - 128#64)
    (by bv_omega) (by show &__libc_stack ≤ (x 2 - 112#64).toNat; bv_omega) (by bv_omega)
  have e1 : x 2 + 18446744073709551488#64 = x 2 - 128#64 := by bv_omega
  have e2 : x 2 - 128#64 + 16#64 = x 2 - 112#64 := by bv_omega
  have e3 : x 2 - 128#64 + 80#64 = x 2 - 48#64 := by bv_omega
  have hso1 : SinkOk μ1 os (spSink (x 2 - 112#64) (x 10) m) [] := by
    simp only [SinkOk, SinkData, spSink]
    refine ⟨⟨?_, ?_, fun h0 => absurd rfl h0, fun _ => ⟨?_, ?_, ?_, by simp, fun j hj => by simp at hj⟩⟩, ?_⟩
    · exact hD1'.sub (by bv_omega) (by bv_omega)
    · rw [← e2, ← e1]; simp only [μ1]; mem_simp hD'
    · rw [← e2, ← e1]; simp only [μ1]; mem_simp hD'
    · rw [← e2, ← e1]; simp only [μ1]; mem_simp hD'
    · exact (hW.keep hK1).sub (by omega) (by omega)
    · rw [← e2, ← e1]; simp only [μ1]; mem_simp hD'; rfl
  wp_step
  refine fmt_spec n _ f μ1 os (spSink (x 2 - 112#64) (x 10) m) [] fs m
    { x0 := by reg_eq hx0
      D := hD1
      sp := by reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
      ok := by
        reg_simp; rw [e1]
        refine ⟨by simp only [spSink]; bv_omega, by unfold AboveSp; simp only [spSink]; bv_omega,
          fun h0 => absurd rfl h0, fun _ => ⟨?_, ?_⟩⟩
        · unfold AboveSp; simp only [spSink]; bv_omega
        · unfold Disj; simp only [spSink]; bv_omega
      o := by reg_simp; rw [e1, e2]; rfl
      stA := by
        reg_simp; rw [e1]
        refine ⟨by unfold AboveSp eStatic; bv_omega, by unfold Disj eStatic; simp only [spSink]; bv_omega,
          fun h0 => absurd rfl h0, fun _ => by unfold Disj eStatic; simp only [spSink]; bv_omega⟩
      fmtB := by
        reg_simp
        exact hB.frame hF1s hK1 fun i hi h => by
          have := hR.1.lt; have := hR.2.2.1.1; unfold AboveSp at this; unfold InR at h; simp at hi; bv_omega
      fmtR := by reg_simp; rw [e1]; exact (hT _ _ hR).1
      nz := hnz } ht1 hso1 ?_ (fun _ => ⟨by simp only [spSink, List.length_nil, Nat.zero_add]; exact Nat.min_le_left _ _, by simp; omega⟩) ?_
  · reg_simp; rw [e1, e3]
    refine hV.toV hT ⟨by bv_omega, fun j l hjl => ?_, fun i hi => ?_⟩
    · simp at hjl
      have ha : (x 2 - 48#64 + BitVec.ofNat 64 j).toNat = (x 2).toNat - 48 + j := by bv_omega
      have hW' := hD1'.sub (b := x 2 - 48#64 + BitVec.ofNat 64 j) (m := l) (by rw [ha]; bv_omega) (by rw [ha]; bv_omega)
      refine ⟨hW'.1, hW'.2.1, ⟨?_, ?_, fun h0 => absurd rfl h0, fun _ => ?_⟩, ?_⟩ <;>
        simp only [AboveSp, Disj, eStatic, spSink] <;> rw [ha] <;> bv_omega
    · simp at hi
      obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      · rw [show x 2 - 48#64 + BitVec.ofNat 64 (8 * 0) = x 2 + 18446744073709551488#64 + 80#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 48#64 + BitVec.ofNat 64 (8 * 1) = x 2 + 18446744073709551488#64 + 88#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 48#64 + BitVec.ofNat 64 (8 * 2) = x 2 + 18446744073709551488#64 + 96#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 48#64 + BitVec.ofNat 64 (8 * 3) = x 2 + 18446744073709551488#64 + 104#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 48#64 + BitVec.ofNat 64 (8 * 4) = x 2 + 18446744073709551488#64 + 112#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
      · rw [show x 2 - 48#64 + BitVec.ofNat 64 (8 * 5) = x 2 + 18446744073709551488#64 + 120#64 by bv_omega]
        simp only [μ1]; mem_simp hD'; rfl
  · intro x3 f3 μ3 os3 out hf3 hc hF3 hK3 ht3 hso3 hlen hfs3 hfds3
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF3
    simp only [List.nil_append] at hso3
    have hK13 := hK1.trans hK3
    have hD3' := hD.keep hK13; unfold dataLo dataLen at hD3'
    have hW3 := hW.keep hK13
    have hl : μ3.load (x 2 + 18446744073709551488#64 + 40#64) 8 = some (BitVec.ofNat 64 out.length) := by
      rw [show x 2 + 18446744073709551488#64 + 40#64 = (x 2 - 112#64) + 24#64 by bv_omega]; exact hso3.2
    have nf : ∀ a, fmtFoot (x 2 + 18446744073709551488#64) (spSink (x 2 - 112#64) (x 10) m) a →
        ¬ InR (x 2 - 72#64) 24 a := fun a h => by
      unfold fmtFoot Sink.foot spSink at h; unfold InR at *
      rcases h with h | (h | h | h) | h
      · bv_omega
      · bv_omega
      · exact absurd h.1 (by simp)
      · simp only at h; bv_omega
      · unfold eStatic at h; bv_omega
    have fl : ∀ {j : Nat} {v : BitVec 64}, j < 3 → μ1.load (x 2 + 18446744073709551488#64 + BitVec.ofNat 64 (56 + 8 * j)) 8 = some v →
        μ3.load (x 2 + 18446744073709551488#64 + BitVec.ofNat 64 (56 + 8 * j)) 8 = some v := fun hj h =>
      hF3.load h fun i hi h' => nf _ h' (by unfold InR; bv_omega)
    have m1 := fl (j := 2) (by omega) l1
    have m2 := fl (j := 1) (by omega) l2
    have m3 := fl (j := 0) (by omega) l3
    simp only [Nat.reduceMul, Nat.reduceAdd] at m1 m2 m3
    wps hD3'
    simp only [hl, Option.getD_some]
    wp_step
    pc_cases
    all_goals try (exfalso; revert hpc; simp only [Decidable.not_not]; bv_omega)
    wp_step; wp_step
    wps hW3
    mem_let μ4
    have hK4 : KeepPerm μ3 μ4 := by simp only [μ4]; keep_perm
    have hD4' := hD.keep (hK13.trans hK4); unfold dataLo dataLen at hD4'
    have n1 : μ4.load (x 2 + 18446744073709551488#64 + 72#64) 8 = some (x 1) := by
      simp only [μ4]; rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact m1
    have n2 : μ4.load (x 2 + 18446744073709551488#64 + 64#64) 8 = some (x 8) := by
      simp only [μ4]; rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact m2
    have n3 : μ4.load (x 2 + 18446744073709551488#64 + 56#64) 8 = some (x 9) := by
      simp only [μ4]; rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]; exact m3
    simp only [μ4, show BitVec.extractLsb' 0 8 (0 : BitVec 64) = 0#8 from rfl] at n1 n2 n3
    wp_step; wp_step; wp_step
    pc_cases
    wp_step; wp_step
    all_goals
      wps hD4'; simp only [n1, Option.getD_some]
      wps hD4'; simp only [n2, Option.getD_some]
      wps hD4'; simp only [n3, Option.getD_some]
      wp_step; wp_step
      refine k _ _ _ _ out hf3 (clobbers_restore' (B := [1, 2, 8, 9]) (by clob (fun _ _ => rfl)) ?_)
        ((hF1s.mono fun a h => ?_).trans ((hF3.mono fun a h => ?_).trans (frame_store _ _ _ fun a h => ?_)))
        (hK13.trans hK4) (loaded_store_w _ ht3 ?_) hlen (fun j hj => ?_) ?_ ?_ hfs3 hfds3
      · intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> reg_simp
        bv_omega
      · left; unfold InR at *; bv_omega
      · unfold fmtFoot Sink.foot spSink at h; unfold snFoot
        rcases h with h | (h | h | h) | h
        · left; unfold InR at *; bv_omega
        · left; unfold InR at *; bv_omega
        · exact absurd h.1 (by simp)
        · right; left; simp only at h; unfold InR at *; omega
        · exact .inr (.inr h)
      · right; left; simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
      · exact (hW3.sub (by bv_omega) (by bv_omega)).2.2
      · rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]
        exact (hso3.1.2.2.2 rfl).2.2.2.2 j (by simp only [spSink]; simp; omega)
      · exact load_store_eq _ (by bv_omega) (hW3.sub (by bv_omega) (by bv_omega)).2.1
      · reg_simp
        rw [show (18446744071562067968#64 ^^^ 18446744073709551615#64) = 2147483647#64 from rfl] at hpc
        have hl64 : out.length < 2 ^ 64 := by omega
        by_cases hc : 2147483647 < out.length
        · rw [if_pos hc]; all_goals bv_omega
        · rw [if_neg hc]
          first
            | bv_omega
            | (have hv : BitVec.ofNat 64 out.length ≤ 2147483647#64 := by bv_omega
               generalize BitVec.ofNat 64 out.length = v at hv ⊢; bv_decide)

end JuicySteak.Image
