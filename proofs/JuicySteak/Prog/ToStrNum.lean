/-
`to_string` of a double (`number_to_cstr`, inlined into `to_string`).
-/
import JuicySteak.Prog.ToString
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-- The registers of the number path, with `s3`–`s6` read as the caller's (they are saved in the
frame). -/
def nv (x y : Nat → BitVec 64) : Nat → BitVec 64 := fun j => if 19 ≤ j ∧ j ≤ 22 then x j else y j

/-- The state of the number path: `TsSt` with `s3`–`s6` and `fs0` also saved. -/
structure NSt (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) : Prop where
  T : TsSt x f μ os c e G D (nv x y) (updF g 8 (f 8)) ν os1
  s3 : ν.load (x 2 - 256#64 + 216#64) 8 = some (x 19)
  s4 : ν.load (x 2 - 256#64 + 208#64) 8 = some (x 20)
  s5 : ν.load (x 2 - 256#64 + 200#64) 8 = some (x 21)
  s6 : ν.load (x 2 - 256#64 + 192#64) 8 = some (x 22)
  fs0 : ν.load (x 2 - 256#64 + 136#64) 8 = some (f 8)

variable {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {c e : Addr} {G : Ghost} {D : Nat}
  {y g : Nat → BitVec 64} {ν : Mem} {os1 : OS}

theorem NSt.upd (I : NSt x f μ os c e G D y g ν os1) {j : Nat} {v : BitVec 64}
    (hj : j ∈ callerSaved ++ [1, 8, 9, 18, 19, 20, 21, 22]) :
    NSt x f μ os c e G D (updX y j v) g ν os1 := by
  by_cases h : 19 ≤ j ∧ j ≤ 22
  · have : nv x (updX y j v) = nv x y := by
      funext i; simp only [nv, updX]; repeat' split
      all_goals first | rfl | omega
    exact { I with T := this ▸ I.T }
  · have : nv x (updX y j v) = updX (nv x y) j v := by
      funext i; simp only [nv, updX]; repeat' split
      all_goals first | rfl | omega
    have T := I.T.upd (j := j) (v := v) (by simp [callerSaved] at hj ⊢; omega)
      (by simp [callerSaved] at hj; omega)
    exact { I with T := this ▸ T }

theorem NSt.updF (I : NSt x f μ os c e G D y g ν os1) {r : Nat} {v : BitVec 64}
    (hr : r = 8 ∨ ¬ (r = 9 ∨ (18 ≤ r ∧ r ≤ 27))) :
    NSt x f μ os c e G D y (JuicySteak.Proc.updF g r v) ν os1 := by
  by_cases h8 : r = 8
  · subst h8
    have : JuicySteak.Proc.updF (JuicySteak.Proc.updF g 8 v) 8 (f 8) = JuicySteak.Proc.updF g 8 (f 8) := by
      funext i; simp only [JuicySteak.Proc.updF]; repeat' split
      all_goals first | rfl | omega
    exact { I with T := this ▸ I.T }
  · have hr' : ¬ (r = 9 ∨ (18 ≤ r ∧ r ≤ 27)) := hr.resolve_left h8
    have hg : FKeep f (JuicySteak.Proc.updF (JuicySteak.Proc.updF g r v) 8 (f 8)) := by
      intro i hi
      have := I.T.hg i hi; simp only [JuicySteak.Proc.updF] at this ⊢
      by_cases h1 : i = 8
      · simp [h1]
      · have h2 : i ≠ r := fun h => hr' (h ▸ by omega)
        simp only [h1, h2, if_false] at this ⊢; exact this
    exact { I with T := { I.T with hg := hg } }

/-- `NSt` for `updX`/`updF … y …` from `NSt` for `y`. -/
macro "nst " h:term : tactic => `(tactic| repeat' (first | exact $h | refine NSt.upd ?_ (by decide) |
  refine NSt.updF ?_ (by decide)))

/-- `NSt` after a call writing below `fs0`'s slot or libc's statics. -/
theorem NSt.call (I : NSt x f μ os c e G D y g ν os1)
    (hsp : SpOk D (x 2)) (hD : 256 ≤ D) {y' g' : Nat → BitVec 64} {ν' : Mem} {os2 : OS}
    {S : Addr → Prop} (hc : Clobbers y y' callerSaved)
    (hfa : ∀ r, (r = 9 ∨ (18 ≤ r ∧ r ≤ 27)) → g' r = g r) (hF : Frame ν ν' S)
    (hS : ∀ a, S a → InR (x 2 - BitVec.ofNat 64 D) (D - 120) a ∨ InR &cur_line#64 0x2c a ∨
      InR &errno#64 0x12ba0 a)
    (hK : KeepPerm ν ν') (hfs : os2.fs = os1.fs) (hfds : os2.fds = os1.fds) :
    NSt x f μ os c e G D y' g' ν' os2 := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have ld : ∀ (o : Nat) (v : BitVec 64), 136 ≤ o → o + 8 ≤ 256 →
      ν.load (x 2 - 256#64 + BitVec.ofNat 64 o) 8 = some v →
      ν'.load (x 2 - 256#64 + BitVec.ofNat 64 o) 8 = some v := fun o v ho ho' h =>
    hF.load h fun i hi h' => by
      rcases hS _ h' with h' | h' | h' <;> unfold InR at h' <;> bv_omega
  exact {
    T := I.T.call hsp hD (fun j hj => by simp only [nv]; split; rfl; exact hc j hj)
      (fun r hr => by
        simp only [JuicySteak.Proc.updF]; split; rfl; exact hfa r (by omega))
      hF (fun a h => (hS a h).imp_left fun h => by unfold InR at *; bv_omega) hK hfs hfds
    s3 := ld 216 _ (by omega) (by omega) I.s3
    s4 := ld 208 _ (by omega) (by omega) I.s4
    s5 := ld 200 _ (by omega) (by omega) I.s5
    s6 := ld 192 _ (by omega) (by omega) I.s6
    fs0 := ld 136 _ (by omega) (by omega) I.fs0 }

/-- `NSt` after stores to `[sp, sp+136)`. -/
theorem NSt.stk (I : NSt x f μ os c e G D y g ν os1) (hsp : SpOk D (x 2)) (hD : 256 ≤ D) {ν' : Mem}
    (hF : Frame ν ν' (InR (x 2 - 256#64) 136)) (hK : KeepPerm ν ν') :
    NSt x f μ os c e G D y g ν' os1 := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have ld : ∀ (o : Nat) (v : BitVec 64), 136 ≤ o → o + 8 ≤ 256 →
      ν.load (x 2 - 256#64 + BitVec.ofNat 64 o) 8 = some v →
      ν'.load (x 2 - 256#64 + BitVec.ofNat 64 o) 8 = some v := fun o v ho ho' h =>
    hF.load h fun i hi h' => by unfold InR at h'; bv_omega
  exact {
    T := I.T.stk hsp hD (hF.mono fun a h => by unfold InR at *; bv_omega) hK
    s3 := ld 216 _ (by omega) (by omega) I.s3
    s4 := ld 208 _ (by omega) (by omega) I.s4
    s5 := ld 200 _ (by omega) (by omega) I.s5
    s6 := ld 192 _ (by omega) (by omega) I.s6
    fs0 := ld 136 _ (by omega) (by omega) I.fs0 }

theorem load1_of_cell {ν : Mem} {a : Addr} {cl : Cell} (h : ν a = some cl) : ν.load a 1 = some cl.val :=
  load_of_bytes (n := 1) cl.val fun i hi => by
    obtain rfl : i = 0 := by omega
    exact ⟨cl, by simpa using h, by bv_decide⟩

/-- A readable range whose last byte is 0 holds a C string. -/
theorem cstring_of_term {ν : Mem} {a : Addr} {L : Nat} (hr : ν.readable a (L + 1))
    (h0 : ν.load (a + BitVec.ofNat 64 L) 1 = some 0) : ∃ cs : List Byte, ν.cstring a cs ∧ cs.length ≤ L := by
  have hc : ∀ j ≤ L, ∃ cl, ν (a + BitVec.ofNat 64 j) = some cl := fun j hj =>
    let ⟨cl, h, _⟩ := hr.2 j (by omega); ⟨cl, h⟩
  classical
  refine cstring_of_prefix (fun j => if h : j < L then ((hc j (by omega)).choose).val else 0) hr
    (fun j hj => ?_) (by simp)
  by_cases h : j < L
  · simp only [h, dif_pos]; exact load1_of_cell (hc j hj).choose_spec
  · obtain rfl : j = L := by omega
    simpa using h0

theorem NSt.y2 (I : NSt x f μ os c e G D y g ν os1) : y 2 = x 2 - 256#64 := by
  have := I.T.y2; simpa [nv] using this

theorem NSt.y0 (I : NSt x f μ os c e G D y g ν os1) (hx0 : x 0 = 0) : y 0 = 0 := by
  have := I.T.hy 0 (by decide); simp [nv] at this; rw [this]; exact hx0

theorem NSt.y3 (I : NSt x f μ os c e G D y g ν os1) (hgp : x 3 = gpAddr) : y 3 = gpAddr := by
  have := I.T.hy 3 (by decide); simp [nv] at this; rw [this]; exact hgp

set_option maxHeartbeats 4000000 in
/-- The end of the number path at `&to_string+0x368`: terminate the output at `a0`, restore `s3`–`s6`
and `fs0`, and return the buffer as a string. -/
theorem tn_out (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (L : Nat) (hL : L < 64)
    (hy10 : y 10 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 L)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x368#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 := I.y0 hx0
  wps hD'
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 136) := by stack_frame
  have I1 := I.stk hsp (by omega) hF1 hK1
  have h0 : ν1.load (x 2 - 256#64 + 64#64 + BitVec.ofNat 64 L) 1 = some 0 := by
    rw [← hy10]; simp only [ν1]; mem_simp hD'; rfl
  have hD1 := I1.T.W.data; unfold dataLo dataLen at hD1
  obtain ⟨cs, hcs, hcl⟩ := cstring_of_term (hD1.sub (by bv_omega) (by simp; bv_omega)).2.1 h0
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wp_step
  rw [y2, show ν.store (y 10) 1 0#8 = ν1 from rfl, I1.s3, I1.s4, I1.s5, I1.s6, I1.fs0]
  simp only [Option.getD_some]
  have e : ∀ Y, Y = nv x y → Wp n ⟨&to_string+0x1d8#64, Y, updF g 8 (f 8), ν1, os1⟩ := by
    rintro _ rfl
    exact ts_tail n x f μ os c e G D hx0 hgp hsp hD _ _ ν1 os1 I1.T (by simp [nv, hy9]) cs (by simpa [nv, hy9] using hcs) (by omega) k
  apply e; funext i
  by_cases h : 19 ≤ i ∧ i ≤ 22
  · obtain rfl | rfl | rfl | rfl : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
    all_goals rfl
  · have : i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 21 ∧ i ≠ 22 := by omega
    simp [updX, nv, h, this]

/-- `"e%c%d"` emits at most 28 bytes. -/
theorem fmtA_ecd (s : Sink) (μ : Mem) (sp : Addr) (args : List (BitVec 64)) (h : 2 ≤ args.length) :
    FmtA s μ sp [101, 37, 99, 37, 100] args 28 := by
  have hc : parseDir [99, 37, 100] = ⟨false, false, false, 0, none, 0, 99, [37, 100]⟩ := rfl
  refine FmtA.lit 101 _ args 27 (by decide) ?_
  refine FmtA.dir [99, 37, 100] args 1 26 ?_ ?_
  · simp only [DirA, hc]
    refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    all_goals first | (simp at h) | skip
    · simp [Dir.nargs, Dir.hasArg]; omega
    · simp [Dir.isInt] at h
    · simp [Dir.widthA]
    · simp [Dir.hasArg] at h
  · rw [hc]; exact fmtA_d _ _ _ _ (by simp [Dir.nargs, Dir.hasArg]; omega)

set_option maxHeartbeats 8000000 in
/-- `o += sprintf(o, "e%c%d", sign, abs(n - 1))` at `&to_string+0x2b0`, then the end. -/
theorem tn_778 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (P : Nat) (hP : P ≤ 35)
    (hy8 : y 8 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 P)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x2b0#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 := I.y0 hx0
  have hst := rodata_cstring (μ := ν) I.T.W.text 0xb5c [101, 37, 99, 37, 100] (by decide) (by decide +kernel) (by decide)
  rw [show &_etext#64 + BitVec.ofNat 64 0xb5c = &"e%c%d"#64 from rfl] at hst
  iterate 7 wp_step
  refine sprintf_spec n _ g ν os1 [101, 37, 99, 37, 100] 28 (by reg_simp; exact y0) I.T.W.data I.T.W.text
    ?_ ?_ ?_ ?_ (by decide) ?_ ?_ (by decide) (fmtA_ecd _ _ _ _ (by simp)) ?_
  · reg_simp; rw [y2]; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; rw [hy8]; exact hD'.sub (by bv_omega) (by simp; bv_omega)
  · reg_simp; rw [hy8, y2]; unfold AboveSp; bv_omega
  · reg_simp; rw [hy8]; unfold Disj eStatic; bv_omega
  · reg_simp; exact cstring_Bytes hst (by unfold DataRange; right; simp)
  · simp only [callSp, spSink]; reg_simp; rw [y2, hy8]
    refine ⟨by unfold DataRange; right; simp, by simpa using hst.1, ⟨?_, ?_, fun h => absurd rfl h, fun _ => ?_⟩, ?_⟩ <;>
      simp only [AboveSp, Disj, eStatic, List.length_cons, List.length_nil] <;> bv_omega
  intro x' f' μ' os' out hfa hc hF hK ht hlen hb hnul hx10 hfs hfds
  have I2 := NSt.call (x := x) (f := f) (μ := μ) (os := os) (c := c) (e := e) (G := G) (by nst I) hsp
    (by omega) hc (fun r _ => hfa r (by omega)) hF (fun a h => by
      unfold snFoot at h; reg_simp at h; rw [y2, hy8] at h
      rcases h with h | h | h
      · left; unfold InR at *; bv_omega
      · left; unfold InR at *; bv_omega
      · right; right; unfold InR eStatic at *; bv_omega) hK hfs hfds
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step; wp_step
  have hl : ¬ 0x7fffffff < out.length := by omega
  refine tn_out n x f μ os c e G D hx0 hgp hsp (by omega) _ f' μ' os' (by nst I2) ?_ (P + out.length)
    (by omega) ?_ k
  · reg_simp; rw [hc 9 (by decide)]; reg_simp; exact hy9
  · reg_simp; rw [hc 8 (by decide), hx10]; reg_simp; rw [hy8, if_neg hl]
    simp only [BitVec.add_assoc]; congr 1; bv_omega

theorem RW.loadList_ex {μ : Mem} {a : Addr} {L : Nat} (h : RW μ a L) :
    ∃ bs, μ.loadList a L = some bs ∧ bs.length = L := by
  classical
  have hc : ∀ i < L, ∃ cl, μ (a + BitVec.ofNat 64 i) = some cl := fun i hi =>
    let ⟨cl, h, _⟩ := h.2.1.2 i hi; ⟨cl, h⟩
  refine ⟨(List.range L).map fun i => if hi : i < L then (hc i hi).choose.val else 0,
    loadList_of_bytes (by simp) fun i hi => ⟨_, (hc i hi).choose_spec, by simp [hi]⟩, by simp⟩

set_option maxHeartbeats 4000000 in
/-- `memcpy(sp + d, sp + s, L)` within the number path's scratch area. -/
theorem tn_memcpy (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hsp : SpOk D (x 2)) (hD : 256 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (d s L : Nat) (hd : d + L ≤ 136) (hs : s + L ≤ 136) (hds : d + L ≤ s ∨ s + L ≤ d)
    (h10 : y 10 = x 2 - 256#64 + BitVec.ofNat 64 d) (h11 : y 11 = x 2 - 256#64 + BitVec.ofNat 64 s)
    (h12 : y 12 = BitVec.ofNat 64 L)
    (k : ∀ y' ν', NSt x f μ os c e G D y' g ν' os1 → Clobbers y y' [11, 12, 14, 15] →
      Wp n ⟨y 1 &&& ~~~1#64, y', g, ν', os1⟩) :
    Wp n ⟨memcpyAddr, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have hS : RW ν (x 2 - 256#64 + BitVec.ofNat 64 s) L := hD'.sub (by bv_omega) (by simp; bv_omega)
  have hT : RW ν (x 2 - 256#64 + BitVec.ofNat 64 d) L := hD'.sub (by bv_omega) (by simp; bv_omega)
  obtain ⟨bs, hbs, hl⟩ := hS.loadList_ex
  refine memcpy_spec n y g ν os1 (I.y0 hx0) bs (by rw [hl, h12]; simp; omega) (by rw [hl, h11]; exact hbs)
    (by rw [hl, h11]; exact hS.1) (by rw [hl, h11]; exact hS.2.1) (by rw [hl, h10]; exact hT)
    (by unfold Disjoint; rw [h10, h11, hl]; bv_omega) fun y' hc => ?_
  refine k y' _ (I.call hsp hD (hc.mono fun j hj => by simp [callerSaved] at hj ⊢; omega) (fun _ _ => rfl)
    (frame_storeList (S := InR (x 2 - 256#64 + BitVec.ofNat 64 d) L) _ _ fun a ha => by
      rw [hl, h10] at *; unfold InR; bv_omega)
    (fun a h => .inl (by unfold InR at *; bv_omega)) (keepPerm_storeList _ _ _) rfl rfl) hc

theorem sext32_of_lt (v : BitVec 64) (h : v.toNat < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 v) = v := by
  have : v < 0x80000000#64 := by bv_omega
  bv_decide

theorem subw_ofNat (K M : Nat) (h : M ≤ K) (hK : K < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 K) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 M))
      = BitVec.ofNat 64 (K - M) := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 K) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 M)
      = BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (K - M)) by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
        omega]
  exact sext32_of_lt _ (by simp; omega)

theorem slt_ofNat (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  have h1 : BitVec.ofNat 64 a < 0x8000000000000000#64 := by bv_omega
  have h2 : BitVec.ofNat 64 b < 0x8000000000000000#64 := by bv_omega
  have : (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) := by
    revert h1 h2; generalize BitVec.ofNat 64 a = u; generalize BitVec.ofNat 64 b = v; intro h1 h2; bv_decide
  rw [this]; congr 1; apply propext; constructor <;> intro h <;> bv_omega

theorem ofNat_add_eq_iff (a : BitVec 64) (P E : Nat) (hP : P < 2 ^ 63) (hE : E < 2 ^ 63) :
    (a + BitVec.ofNat 64 E = a + BitVec.ofNat 64 P) ↔ E = P := by
  constructor
  · intro h; have := congrArg (· - a) h; simp at this; bv_omega
  · rintro rfl; rfl

theorem add_ofNat_succ (a : BitVec 64) (P : Nat) :
    a + BitVec.ofNat 64 P + 1#64 = a + BitVec.ofNat 64 (P + 1) := by
  bv_omega
theorem zext_subw (v : BitVec 64) (M K : Nat) (hv : BitVec.extractLsb' 0 32 v = BitVec.ofNat 32 (M - 1))
    (hKM : K < M) (hM : M ≤ 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 v - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 K)) <<< 32#6 >>> 32#6
      + 1#64 = BitVec.ofNat 64 (M - K) := by
  rw [hv]
  have : BitVec.ofNat 32 (M - 1) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 K) = BitVec.ofNat 32 (M - 1 - K) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
    omega
  rw [this]
  generalize hw : BitVec.ofNat 32 (M - 1 - K) = w
  have hw' : w.toNat = M - 1 - K := by rw [← hw]; simp; omega
  have : BitVec.signExtend 64 w <<< 32#6 >>> 32#6 = BitVec.setWidth 64 w := by bv_decide
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw']
  omega
theorem zext_ofNat (Z : Nat) (h : Z < 2 ^ 32) : BitVec.ofNat 64 Z <<< 32#6 >>> 32#6 = BitVec.ofNat 64 Z := by
  have : BitVec.ofNat 64 Z < 0x100000000#64 := by bv_omega
  revert this; generalize BitVec.ofNat 64 Z = v; intro; bv_decide
theorem ofNat_succ' (j : Nat) : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by bv_omega

theorem sext_not_ofNat (A : BitVec 64) (Z : Nat) (hZ : Z ≤ 5)
    (hA : BitVec.extractLsb' 0 32 A = BitVec.ofNat 32 (4294967295 - Z)) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (A ^^^ 18446744073709551615#64)) = BitVec.ofNat 64 Z := by
  have e : BitVec.extractLsb' 0 32 (A ^^^ 18446744073709551615#64) = BitVec.extractLsb' 0 32 A ^^^ 4294967295#32 := by
    bv_decide
  rw [e, hA]
  rcases (by omega : Z = 0 ∨ Z = 1 ∨ Z = 2 ∨ Z = 3 ∨ Z = 4 ∨ Z = 5) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem add_ofNat_split' (a : BitVec 64) (d s : Nat) :
    a + BitVec.ofNat 64 d + BitVec.ofNat 64 s = a + BitVec.ofNat 64 (d + s) := by
  bv_omega

theorem add_ofNat_split (a : BitVec 64) (σ K M : Nat) (h : M ≤ K) :
    a + BitVec.ofNat 64 σ + BitVec.ofNat 64 M + 1#64 + BitVec.ofNat 64 (K - M)
      = a + BitVec.ofNat 64 (σ + K + 1) := by
  bv_omega

set_option maxHeartbeats 8000000 in
/-- `*o++ = '.'; memcpy(o, digits + 1, k - 1); o += k - 1` at `&to_string+0x478`, then the exponent. -/
theorem tn_940 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (σ K : Nat) (hσ : σ ≤ 1) (hK : 2 ≤ K) (hσK : σ + K ≤ 29)
    (hy19 : y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ) (hy18 : y 18 = BitVec.ofNat 64 K)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x478#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 := I.y0 hx0
  iterate 5 wp_step
  wps hD'
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 136) := by stack_frame
  have I1 := I.stk hsp (by omega) hF1 hK1
  wp_step; wp_step
  refine tn_memcpy n x f μ os c e G D hx0 hsp (by omega) _ g ν1 os1 (by nst I1) (64 + σ + 2) 1 (K - 1)
    (by omega) (by omega) (by omega) ?_ ?_ ?_ fun y' ν' I2 hc => ?_
  · reg_simp; rw [hy19]; bv_omega
  · reg_simp; rw [y2]
  · reg_simp; rw [hy18]
    rw [show BitVec.ofNat 64 K + 18446744073709551615#64 = BitVec.ofNat 64 (K - 1) by bv_omega]
    exact sext32_of_lt _ (by simp; omega)
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step; wp_step; wp_step
  have e8 : ∀ Y : Nat → BitVec 64, Y 8 = y' 8 + y' 18 → Y 9 = y' 9 →
      NSt x f μ os c e G D Y g ν' os1 → Wp n ⟨&to_string+0x2b0#64, Y, g, ν', os1⟩ := by
    intro Y h8 h9 I3
    refine tn_778 n x f μ os c e G D hx0 hgp hsp hD Y g ν' os1 I3 ?_ (σ + K + 1) (by omega) ?_ k
    · rw [h9, hc 9 (by decide)]; reg_simp; exact hy9
    · rw [h8, hc 8 (by decide), hc 18 (by decide)]; reg_simp; rw [hy19, hy18]
      bv_omega
  pc_cases
  · exact e8 _ (by reg_simp) (by reg_simp) (by nst I2)
  · wp_step; wp_step
    exact e8 _ (by reg_simp) (by reg_simp) (by nst I2)

set_option maxHeartbeats 8000000 in
/-- `*o++ = digits[0]` at `&to_string+0x464`, then the fraction (if `k > 1`) and the exponent. -/
theorem tn_92c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (σ K : Nat) (hσ : σ ≤ 1) (hσK : σ + K ≤ 29)
    (hy19 : y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ) (hy18 : y 18 = BitVec.ofNat 64 K)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x464#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 := I.y0 hx0
  iterate 3 wp_step
  wps hD'
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 136) := by stack_frame
  have I1 := I.stk hsp (by omega) hF1 hK1
  wp_step
  pc_cases
  · have e8 : ∀ Y : Nat → BitVec 64, Y 8 = y 19 + 1#64 → Y 9 = y 9 →
        NSt x f μ os c e G D Y g ν1 os1 → Wp n ⟨&to_string+0x2b0#64, Y, g, ν1, os1⟩ := by
      intro Y h8 h9 I3
      refine tn_778 n x f μ os c e G D hx0 hgp hsp hD Y g ν1 os1 I3 (by rw [h9]; exact hy9) (σ + 1) (by omega)
        (by rw [h8, hy19]; bv_omega) k
    wp_step; wp_step; pc_cases
    · exact e8 _ (by reg_simp) (by reg_simp) (by nst I1)
    · wp_step; wp_step
      exact e8 _ (by reg_simp) (by reg_simp) (by nst I1)
  · have hK : 2 ≤ K := by
      rcases (by omega : K = 0 ∨ K = 1 ∨ 2 ≤ K) with rfl | rfl | h
      · rw [hy18] at hpc; exact absurd hpc (by decide)
      · rw [hy18] at hpc; exact absurd hpc (by decide)
      · exact h
    exact tn_940 n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 (by nst I1) (by reg_simp; exact hy9) σ K hσ hK hσK
      (by reg_simp; exact hy19) (by reg_simp; exact hy18) k

set_option maxHeartbeats 8000000 in
/-- `*o++ = digits[0]` at `&to_string+0x298` (positive exponent), then the fraction and the exponent. -/
theorem tn_760 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (σ K : Nat) (hσ : σ ≤ 1) (hσK : σ + K ≤ 29)
    (hy19 : y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ) (hy18 : y 18 = BitVec.ofNat 64 K)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x298#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 := I.y0 hx0
  iterate 2 wp_step
  wps hD'
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 136) := by stack_frame
  have I1 := I.stk hsp (by omega) hF1 hK1
  wp_step
  pc_cases
  · have hK : 2 ≤ K := by
      rcases (by omega : K = 0 ∨ K = 1 ∨ 2 ≤ K) with rfl | rfl | h
      · rw [hy18] at hpc; exact absurd hpc (by decide)
      · rw [hy18] at hpc; exact absurd hpc (by decide)
      · exact h
    exact tn_940 n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 (by nst I1) (by reg_simp; exact hy9) σ K hσ hK hσK
      (by reg_simp; exact hy19) (by reg_simp; exact hy18) k
  · wp_step; wp_step
    exact tn_778 n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 (by nst I1) (by reg_simp; exact hy9) (σ + 1)
      (by omega) (by reg_simp; rw [hy19]; bv_omega) k

set_option maxHeartbeats 8000000 in
/-- Case 2 at `&to_string+0x648` (`0 < M < K`): `digits[0..M) . digits[M..K)`. -/
theorem tn_b10 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (σ K M : Nat) (hσ : σ ≤ 1) (hσK : σ + K ≤ 29) (hMK : M < K)
    (hy19 : y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ) (hy18 : y 18 = BitVec.ofNat 64 K)
    (hy21 : y 21 = BitVec.ofNat 64 M) (hy22 : y 22 = BitVec.ofNat 64 M)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x648#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have y2 := I.y2
  have y0 := I.y0 hx0
  iterate 4 wp_step
  refine tn_memcpy n x f μ os c e G D hx0 hsp (by omega) _ g ν os1 (by nst I) (64 + σ) 0 M
    (by omega) (by omega) (by omega) ?_ ?_ ?_ fun y' ν' I2 hc => ?_
  · reg_simp; rw [hy19]; bv_omega
  · reg_simp; rw [y2]; bv_omega
  · reg_simp; exact hy21
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  have hD' := I2.T.W.data
  unfold dataLo dataLen at hD'
  have y2' := I2.y2
  have h19 : y' 19 = y 19 := by rw [hc 19 (by decide)]; reg_simp
  have h18 : y' 18 = y 18 := by rw [hc 18 (by decide)]; reg_simp
  have h21 : y' 21 = y 21 := by rw [hc 21 (by decide)]; reg_simp
  have h22 : y' 22 = y 22 := by rw [hc 22 (by decide)]; reg_simp
  have h9 : y' 9 = y 9 := by rw [hc 9 (by decide)]; reg_simp
  iterate 7 wp_step
  wps hD'
  mem_let ν1
  have hK1 : KeepPerm ν' ν1 := by keep_perm
  have hF1 : Frame ν' ν1 (InR (x 2 - 256#64) 136) := by
    have hy19' : y' 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ := h19.trans hy19
    stack_frame
  have I3 := I2.stk hsp (by omega) hF1 hK1
  wp_step
  refine tn_memcpy n x f μ os c e G D hx0 hsp (by omega) _ g ν1 os1 (by nst I3) (64 + σ + M + 1) M (K - M)
    (by omega) (by omega) (by omega) ?_ ?_ ?_ fun y'' ν'' I4 hc' => ?_
  · reg_simp; rw [h19, h21, hy19, hy21]; bv_omega
  · reg_simp; rw [y2', h21, hy21]
  · reg_simp; rw [h18, h22, hy18, hy22]; exact subw_ofNat K M (by omega) (by omega)
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step; wp_step
  refine tn_out n x f μ os c e G D hx0 hgp hsp (by omega) _ g ν'' os1 (by nst I4) ?_ (σ + K + 1) (by omega) ?_ k
  · reg_simp
    have e9 : y'' 9 = y' 9 := by rw [hc' 9 (by decide)]; reg_simp
    rw [e9, h9, hy9]
  · reg_simp
    have e10 : y'' 10 = y' 19 + y' 21 + 1#64 := by rw [hc' 10 (by decide)]; reg_simp
    have e22 : y'' 22 = BitVec.ofNat 64 (K - M) := by
      rw [hc' 22 (by decide)]; reg_simp; rw [h18, h22, hy18, hy22]; exact subw_ofNat K M (by omega) (by omega)
    rw [e10, e22, h19, h21, hy19, hy21]
    exact add_ofNat_split _ σ K M (by omega)

set_option maxHeartbeats 8000000 in
/-- The zero-fill loop at `&to_string+0x6b4`: `do *o++ = '0'; while (o != end)`. -/
theorem tn_b7c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D) (E : Nat) (hE : E < 64)
    (k : TsK n x f μ os c e G D) :
    ∀ r P (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS), NSt x f μ os c e G D y g ν os1 → P + r + 1 = E →
    y 9 = x 2 - 256#64 + 64#64 → y 14 = 48#64 →
    y 15 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 P → y 10 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 E →
    Wp n ⟨&to_string+0x6b4#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  intro r
  induction r with
  | zero =>
    intro P y g ν os1 I hPE hy9 hy14 hy15 hy10
    have hD' := I.T.W.data
    unfold dataLo dataLen at hD'
    have y2 := I.y2
    have y0 := I.y0 hx0
    have hy15' : y 15 + 1#64 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 (P + 1) := by
      rw [hy15]; exact add_ofNat_succ _ _
    wp_step
    wps hD'
    mem_let ν1
    have hK1 : KeepPerm ν ν1 := by keep_perm
    have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 136) := by stack_frame
    have I1 := I.stk hsp (by omega) hF1 hK1
    wp_step
    pc_cases
    · exact absurd (by rw [hy10, hy15', show P + 1 = E by omega]) hpc
    · wp_step
      exact tn_out n x f μ os c e G D hx0 hgp hsp (by omega) _ g ν1 os1 (by nst I1) (by reg_simp; exact hy9) E hE
        (by reg_simp; exact hy10) k
  | succ r ih =>
    intro P y g ν os1 I hPE hy9 hy14 hy15 hy10
    have hD' := I.T.W.data
    unfold dataLo dataLen at hD'
    have y2 := I.y2
    have y0 := I.y0 hx0
    have hy15' : y 15 + 1#64 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 (P + 1) := by
      rw [hy15]; exact add_ofNat_succ _ _
    wp_step
    wps hD'
    mem_let ν1
    have hK1 : KeepPerm ν ν1 := by keep_perm
    have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 136) := by stack_frame
    have I1 := I.stk hsp (by omega) hF1 hK1
    wp_step
    pc_cases
    · exact ih (P + 1) _ g ν1 os1 (by nst I1) (by omega) (by reg_simp; exact hy9) (by reg_simp; exact hy14)
        (by reg_simp; exact hy15') (by reg_simp; exact hy10)
    · refine absurd ?_ hpc
      rw [hy10, hy15']
      exact fun h => absurd ((ofNat_add_eq_iff _ (P + 1) E (by omega) (by omega)).1 h) (by omega)

set_option maxHeartbeats 8000000 in
/-- Case 1 at `&to_string+0x684` (`K ≤ M ≤ 21`): `digits[0..K)` followed by `M - K` zeros. -/
theorem tn_b4c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (σ K M : Nat) (hσ : σ ≤ 1) (hKM : K ≤ M) (hM : M ≤ 21)
    (hy19 : y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ) (hy18 : y 18 = BitVec.ofNat 64 K)
    (hy8 : y 8 = BitVec.ofNat 64 K) (hy21 : y 21 = BitVec.ofNat 64 M)
    (hA : K < M → BitVec.extractLsb' 0 32 (y 20) = BitVec.ofNat 32 (M - 1))
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x684#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have y2 := I.y2
  have y0 := I.y0 hx0
  iterate 4 wp_step
  refine tn_memcpy n x f μ os c e G D hx0 hsp (by omega) _ g ν os1 (by nst I) (64 + σ) 0 K
    (by omega) (by omega) (by omega) ?_ ?_ ?_ fun y' ν' I2 hc => ?_
  · reg_simp; rw [hy19]; exact add_ofNat_split' _ _ _
  · reg_simp; rw [y2]; exact (BitVec.add_zero _).symm
  · reg_simp; exact hy18
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  have h19 : y' 19 = y 19 := by rw [hc 19 (by decide)]; reg_simp
  have h18 : y' 18 = y 18 := by rw [hc 18 (by decide)]; reg_simp
  have h21 : y' 21 = y 21 := by rw [hc 21 (by decide)]; reg_simp
  have h20 : y' 20 = y 20 := by rw [hc 20 (by decide)]; reg_simp
  have h8 : y' 8 = y 8 := by rw [hc 8 (by decide)]; reg_simp
  have h9 : y' 9 = y 9 := by rw [hc 9 (by decide)]; reg_simp
  wp_step; wp_step
  have h15 : y' 19 + y' 18 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 (σ + K) := by
    rw [h19, h18, hy19, hy18]; exact add_ofNat_split' _ _ _
  pc_cases <;> rw [h18, h21, hy18, hy21, slt_ofNat _ _ (by omega) (by omega)] at hpc
  · have hKM' : K = M := by simp at hpc; omega
    wp_step; wp_step
    exact tn_out n x f μ os c e G D hx0 hgp hsp (by omega) _ g ν' os1 (by nst I2) (by reg_simp; rw [h9, hy9])
      (σ + K) (by omega) (by reg_simp; exact h15) k
  · have hKM' : K < M := by simp at hpc; omega
    iterate 6 wp_step
    refine tn_b7c n x f μ os c e G D hx0 hgp hsp hD (σ + M) (by omega) k (M - K - 1) (σ + K) _ g ν' os1
      (by nst I2) (by omega) (by reg_simp; rw [h9, hy9]) (by reg_simp; rw [I2.y0 hx0]; rfl) (by reg_simp; exact h15) ?_
    reg_simp
    rw [h20, h8, hy8, h15, zext_subw _ M K (hA hKM') hKM' (by omega), add_ofNat_split']
    congr 2; omega

set_option maxHeartbeats 8000000 in
/-- `memcpy(o, digits, K); o += K` at `&to_string+0x354`, then the terminator. -/
theorem tn_81c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (P K : Nat) (hPK : P + K < 64)
    (hy19 : y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 P) (hy18 : y 18 = BitVec.ofNat 64 K)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x354#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have y2 := I.y2
  iterate 4 wp_step
  refine tn_memcpy n x f μ os c e G D hx0 hsp (by omega) _ g ν os1 (by nst I) (64 + P) 0 K
    (by omega) (by omega) (by omega) ?_ ?_ ?_ fun y' ν' I2 hc => ?_
  · reg_simp; rw [hy19]; exact add_ofNat_split' _ _ _
  · reg_simp; rw [y2]; exact (BitVec.add_zero _).symm
  · reg_simp; exact hy18
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  have h19 : y' 19 = y 19 := by rw [hc 19 (by decide)]; reg_simp
  have h18 : y' 18 = y 18 := by rw [hc 18 (by decide)]; reg_simp
  have h9 : y' 9 = y 9 := by rw [hc 9 (by decide)]; reg_simp
  wp_step
  exact tn_out n x f μ os c e G D hx0 hgp hsp (by omega) _ g ν' os1 (by nst I2) (by reg_simp; rw [h9, hy9])
    (P + K) (by omega) (by reg_simp; rw [h19, h18, hy19, hy18]; exact add_ofNat_split' _ _ _) k

set_option maxHeartbeats 8000000 in
/-- The zero loop at `&to_string+0x338`: `do *p++ = '0'; while (++j < Z)`, then `o += Z` and the digits. -/
theorem tn_800 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (σ K Z W : Nat) (hZW : Z ≤ W) (hW : W ≤ 5) (hσK : σ + K ≤ 29) (hσ : σ ≤ 1)
    (k : TsK n x f μ os c e G D) :
    ∀ r j (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS), NSt x f μ os c e G D y g ν os1 → j + r + 1 = W →
    y 9 = x 2 - 256#64 + 64#64 → y 11 = 48#64 →
    y 13 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 (σ + 2 + j) → y 14 = BitVec.ofNat 64 j →
    y 12 = BitVec.ofNat 64 Z → y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 (σ + 2) →
    y 18 = BitVec.ofNat 64 K →
    Wp n ⟨&to_string+0x338#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  intro r
  induction r with
  | zero =>
    intro j y g ν os1 I hj hy9 hy11 hy13 hy14 hy12 hy19 hy18
    have hD' := I.T.W.data
    unfold dataLo dataLen at hD'
    have y2 := I.y2
    have hy13' : y 13 + 1#64 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 (σ + 2 + (j + 1)) := by
      rw [hy13, add_ofNat_succ, Nat.add_assoc]
    have hj1 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 14 + 1#64)) = BitVec.ofNat 64 (j + 1) := by
      rw [hy14, ofNat_succ']; exact sext32_of_lt _ (by simp; omega)
    wps hD'
    mem_let ν1
    have hK1 : KeepPerm ν ν1 := by keep_perm
    have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 136) := by stack_frame
    have I1 := I.stk hsp (by omega) hF1 hK1
    iterate 3 wp_step
    pc_cases <;> rw [hj1, hy12, slt_ofNat _ _ (by omega) (by omega)] at hpc <;> simp at hpc
    · omega
    ·
      iterate 3 wp_step
      exact tn_81c n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 (by nst I1) (by reg_simp; exact hy9)
        (σ + 2 + Z) K (by omega) (by reg_simp; rw [hy19, hy12, zext_ofNat _ (by omega), add_ofNat_split']) (by reg_simp; exact hy18) k
  | succ r ih =>
    intro j y g ν os1 I hj hy9 hy11 hy13 hy14 hy12 hy19 hy18
    have hD' := I.T.W.data
    unfold dataLo dataLen at hD'
    have y2 := I.y2
    have hy13' : y 13 + 1#64 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 (σ + 2 + (j + 1)) := by
      rw [hy13, add_ofNat_succ, Nat.add_assoc]
    have hj1 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 14 + 1#64)) = BitVec.ofNat 64 (j + 1) := by
      rw [hy14, ofNat_succ']; exact sext32_of_lt _ (by simp; omega)
    wps hD'
    mem_let ν1
    have hK1 : KeepPerm ν ν1 := by keep_perm
    have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 136) := by stack_frame
    have I1 := I.stk hsp (by omega) hF1 hK1
    iterate 3 wp_step
    pc_cases <;> rw [hj1, hy12, slt_ofNat _ _ (by omega) (by omega)] at hpc <;> simp at hpc
    · exact ih (j + 1) _ g ν1 os1 (by nst I1) (by omega) (by reg_simp; exact hy9) (by reg_simp; exact hy11)
        (by reg_simp; exact hy13') (by reg_simp; exact hj1) (by reg_simp; exact hy12) (by reg_simp; exact hy19)
        (by reg_simp; exact hy18)
    ·
      iterate 3 wp_step
      exact tn_81c n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 (by nst I1) (by reg_simp; exact hy9)
        (σ + 2 + Z) K (by omega) (by reg_simp; rw [hy19, hy12, zext_ofNat _ (by omega), add_ofNat_split']) (by reg_simp; exact hy18) k

set_option maxHeartbeats 8000000 in
/-- Case 3 at `&to_string+0x308` (exponent `-(Z+1)`, `Z ≤ 5`): `0.` followed by `Z` zeros and the digits. -/
theorem tn_7d0 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (σ K Z : Nat) (hσ : σ ≤ 1) (hσK : σ + K ≤ 29) (hZ : Z ≤ 5)
    (hy19 : y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ) (hy18 : y 18 = BitVec.ofNat 64 K)
    (hA : BitVec.extractLsb' 0 32 (y 20) = BitVec.ofNat 32 (4294967295 - Z))
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x308#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 := I.y0 hx0
  wp_step
  wps hD'
  wp_step; wp_step
  wps hD'
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 136) := by stack_frame
  have I1 := I.stk hsp (by omega) hF1 hK1
  iterate 4 wp_step
  have h2 : y 19 + 2#64 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 (σ + 2) := by
    rw [hy19]; exact add_ofNat_split' _ _ _
  pc_cases
  · exact tn_81c n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 (by nst I1) (by reg_simp; exact hy9)
      (σ + 2) K (by omega) (by reg_simp; exact h2) (by reg_simp; exact hy18) k
  · iterate 3 wp_step
    exact tn_800 n x f μ os c e G D hx0 hgp hsp hD σ K Z (max Z 1) (by omega) (by omega) hσK hσ k
      (max Z 1 - 1) 0 _ g ν1 os1 (by nst I1) (by omega) (by reg_simp; exact hy9) (by reg_simp; rfl)
      (by reg_simp; exact h2) (by reg_simp; rfl) (by reg_simp; exact sext_not_ofNat _ Z hZ hA)
      (by reg_simp; exact h2) (by reg_simp; exact hy18)

theorem ext_add_one (A : BitVec 64) :
    BitVec.extractLsb' 0 32 (A + 1#64) = BitVec.extractLsb' 0 32 A + 1#32 := by bv_decide

theorem sext_small32 (b : BitVec 32) (h : b ≤ 0x7fffffff#32) :
    BitVec.signExtend 64 b = BitVec.ofNat 64 b.toNat := by
  have : BitVec.signExtend 64 b = BitVec.setWidth 64 b := by bv_decide
  rw [this]; apply BitVec.eq_of_toNat_eq; simp

theorem tn_cls2 (A : BitVec 64) (h : ¬ 20#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 A)) :
    ∃ M, M ≤ 20 ∧ BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (A + 1#64)) = BitVec.ofNat 64 (M + 1) := by
  rw [ext_add_one]
  generalize BitVec.extractLsb' 0 32 A = a at *
  have ha : a ≤ 20#32 := by bv_decide
  refine ⟨a.toNat, by bv_omega, ?_⟩
  rw [sext_small32 _ (by bv_decide)]; congr 1; bv_omega

theorem tn_cls3 (A : BitVec 64) (h : ¬ 5#64 < BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 A) + 6#64))) :
    ∃ Z, Z ≤ 5 ∧ BitVec.extractLsb' 0 32 A = BitVec.ofNat 32 (4294967295 - Z) := by
  generalize BitVec.extractLsb' 0 32 A = a at *
  have hb : a + 6#32 ≤ 5#32 := by bv_decide
  refine ⟨5 - (a + 6#32).toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have := BitVec.toNat_add a 6#32
  simp only [BitVec.toNat_ofNat] at *
  bv_omega

theorem tn_cls1 (A : BitVec 64) (K : Nat) (hK' : K ≤ 29)
    (h1 : ¬ (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (A + 1#64))).slt (BitVec.ofNat 64 K) = true)
    (h2 : (!(21#64).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (A + 1#64)))) = true) :
    ∃ M, K ≤ M ∧ M ≤ 21 ∧ BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (A + 1#64)) = BitVec.ofNat 64 M ∧
      (K < M → BitVec.extractLsb' 0 32 A = BitVec.ofNat 32 (M - 1)) := by
  rw [ext_add_one] at *
  generalize BitVec.extractLsb' 0 32 A = a at *
  have hk2 : BitVec.ofNat 64 K ≤ 29#64 := by bv_omega
  have hb : a + 1#32 ≤ 21#32 := by
    revert hk2 h1; generalize BitVec.ofNat 64 K = kk; intro hk2 h1; bv_decide
  have hs := sext_small32 (a + 1#32) (by bv_decide)
  have hbn : (a + 1#32).toNat ≤ 21 := by bv_omega
  rw [hs, slt_ofNat _ _ (by omega) (by omega)] at h1
  refine ⟨(a + 1#32).toNat, by simp only [decide_eq_true_eq] at h1; omega, hbn, hs, fun hlt => ?_⟩
  apply BitVec.eq_of_toNat_eq
  have := BitVec.toNat_add a 1#32
  simp only [BitVec.toNat_ofNat] at *
  omega

set_option maxHeartbeats 8000000 in
/-- The case dispatch at `&to_string+0x28c` on the decimal exponent `N = A + 1` (`A` from `atoi`). -/
theorem tn_754 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (σ K : Nat) (hσ : σ ≤ 1) (hσK : σ + K ≤ 29)
    (hy19 : y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ) (hy18 : y 18 = BitVec.ofNat 64 K)
    (hy8 : y 8 = BitVec.ofNat 64 K)
    (hy21 : y 21 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 20 + 1#64)))
    (hy22 : y 22 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 20 + 1#64)))
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x28c#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have y0 := I.y0 hx0
  have hA1 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 20 + 1#64)) = y 21 := hy21.symm
  wp_step
  pc_cases h1
  · iterate 3 wp_step
    pc_cases h2
    · obtain ⟨M, hM, hN⟩ := tn_cls2 (y 20) h2
      rw [hy21, hN, hy18, slt_ofNat _ _ (by omega) (by omega)] at h1
      simp only [decide_eq_true_eq] at h1
      exact tn_b10 n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 (by nst I) (by reg_simp; exact hy9) σ K (M + 1)
        hσ hσK h1 (by reg_simp; exact hy19) (by reg_simp; exact hy18) (by reg_simp; rw [hy21, hN])
        (by reg_simp; rw [hy22, hN]) k
    · iterate 3 wp_step
      pc_cases h3
      · exact tn_92c n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 (by nst I) (by reg_simp; exact hy9) σ K
          hσ hσK (by reg_simp; exact hy19) (by reg_simp; exact hy18) k
      · obtain ⟨Z, hZ, hA⟩ := tn_cls3 (y 20) h3
        exact tn_7d0 n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 (by nst I) (by reg_simp; exact hy9) σ K Z
          hσ hσK hZ (by reg_simp; exact hy19) (by reg_simp; exact hy18) (by reg_simp; exact hA) k
  · wp_step; wp_step
    pc_cases h2
    · rw [hy21, hy18] at h1; rw [hy21] at h2
      obtain ⟨M, hKM, hM, hN, hA⟩ := tn_cls1 (y 20) K (by omega) h1 h2
      exact tn_b4c n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 (by nst I) (by reg_simp; exact hy9) σ K M
        hσ hKM hM (by reg_simp; exact hy19) (by reg_simp; exact hy18) (by reg_simp; exact hy8)
        (by reg_simp; rw [hy21, hN]) (fun h => by reg_simp; exact hA h) k
    · exact tn_760 n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 (by nst I) (by reg_simp; exact hy9) σ K
        hσ hσK (by reg_simp; exact hy19) (by reg_simp; exact hy18) k

set_option maxHeartbeats 8000000 in
/-- The trailing-zero loop at `&to_string+0x284`: `while (k > 1 && digits[k-1] == '0') k--`. -/
theorem tn_74c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D) (σ : Nat) (hσ : σ ≤ 1)
    (k : TsK n x f μ os c e G D) :
    ∀ K (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS), NSt x f μ os c e G D y g ν os1 → σ + K ≤ 29 →
    y 9 = x 2 - 256#64 + 64#64 → y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ →
    y 8 = BitVec.ofNat 64 K → y 12 = 1#64 → y 11 = 48#64 →
    y 21 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 20 + 1#64)) →
    y 22 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 20 + 1#64)) →
    Wp n ⟨&to_string+0x284#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  intro K
  induction K with
  | zero =>
    intro y g ν os1 I hσK hy9 hy19 hy8 hy12 hy11 hy21 hy22
    have hs : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 8)) = BitVec.ofNat 64 0 := by
      rw [hy8]; exact sext32_of_lt _ (by simp)
    wp_step; wp_step
    pc_cases
    · exact absurd hpc (by decide)
    exact tn_754 n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 (by nst I) (by (try reg_simp); exact hy9) σ 0 hσ hσK
      (by (try reg_simp); exact hy19) (by (try reg_simp); try rfl) (by (try reg_simp); exact hy8) (by (try reg_simp); exact hy21)
      (by (try reg_simp); exact hy22) k
  | succ K ih =>
    intro y g ν os1 I hσK hy9 hy19 hy8 hy12 hy11 hy21 hy22
    have hs : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 8)) = BitVec.ofNat 64 (K + 1) := by
      rw [hy8]; exact sext32_of_lt _ (by simp; omega)
    have hD' := I.T.W.data
    unfold dataLo dataLen at hD'
    have y2 := I.y2
    wp_step; wp_step
    pc_cases h1 <;> rw [hs, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      slt_ofNat _ _ (by omega) (by omega)] at h1 <;> simp only [decide_eq_true_eq] at h1
    · have hK1 : y 8 + 18446744073709551615#64 = BitVec.ofNat 64 K := by rw [hy8]; bv_omega
      iterate 2 wp_step
      wps hD'
      wp_step
      pc_cases h2
      · exact tn_754 n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 (by nst I) (by (try reg_simp); exact hy9) σ (K + 1) hσ
          hσK (by (try reg_simp); exact hy19) (by (try reg_simp); exact hs) (by (try reg_simp); exact hy8) (by (try reg_simp); exact hy21)
          (by (try reg_simp); exact hy22) k
      · wp_step
        exact ih _ g ν os1 (by nst I) (by omega) (by (try reg_simp); exact hy9) (by (try reg_simp); exact hy19)
          (by (try reg_simp); exact hK1) (by (try reg_simp); exact hy12) (by (try reg_simp); exact hy11)
          (by (try reg_simp); exact hy21) (by (try reg_simp); exact hy22)
    · exact tn_754 n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 (by nst I) (by (try reg_simp); exact hy9) σ (K + 1) hσ
        hσK (by (try reg_simp); exact hy19) (by (try reg_simp); exact hs) (by (try reg_simp); exact hy8) (by (try reg_simp); exact hy21)
        (by (try reg_simp); exact hy22) k

set_option maxHeartbeats 8000000 in
/-- `atoi(tmp + P)` at `&to_string+0x24c` (the exponent of the `%e` output), then the trailing-zero loop. -/
theorem tn_714 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (σ K P T : Nat) (hσ : σ ≤ 1) (hσK : σ + K ≤ 29) (hPT : P ≤ T)
    (hT : T < 40) (h0 : ν.load (x 2 - 256#64 + 24#64 + BitVec.ofNat 64 T) 1 = some 0)
    (hy19 : y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ) (hy8 : y 8 = BitVec.ofNat 64 K)
    (hy10 : y 10 = BitVec.ofNat 64 P)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x24c#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 := I.y0 hx0
  have ha : x 2 - 256#64 + 24#64 + BitVec.ofNat 64 P + BitVec.ofNat 64 (T - P)
      = x 2 - 256#64 + 24#64 + BitVec.ofNat 64 T := by
    rw [add_ofNat_split']; congr 2; omega
  have hR : RW ν (x 2 - 256#64 + 24#64 + BitVec.ofNat 64 P) (T - P + 1) :=
    hD'.sub (by bv_omega) (by simp; bv_omega)
  obtain ⟨cs, hcs, hcl⟩ := cstring_of_term (L := T - P) hR.2.1 (by rw [ha]; exact h0)
  iterate 3 wp_step
  refine atoi_spec n _ g ν os1 (by reg_simp; exact y0) (by reg_simp; exact I.y3 hgp) I.T.W.data ?_ cs ?_ ?_ ?_ ?_
  · reg_simp; rw [y2, show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]
    bv_omega
  · reg_simp; rw [y2, hy10]; exact hcs
  · reg_simp; rw [y2, hy10]; unfold DataRange; right; bv_omega
  · reg_simp; rw [y2, hy10]; intro i hi h; unfold atoiFoot InR errnoAddr at h; bv_omega
  intro y' ν' hc hF hK
  have I2 := NSt.call (x := x) (f := f) (μ := μ) (os := os) (c := c) (e := e) (G := G) (g := g) (ν := ν)
    (os1 := os1) (g' := g) (os2 := os1) (by nst I) hsp
    (by omega) hc (fun r _ => rfl) hF (fun a h => by
      unfold atoiFoot at h; reg_simp at h; rw [y2] at h
      rcases h with h | h
      · left; unfold InR at *; bv_omega
      · right; right; unfold InR errnoAddr at *; bv_omega) hK rfl rfl
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  have h19 : y' 19 = y 19 := by rw [hc 19 (by decide)]; reg_simp
  have h8 : y' 8 = y 8 := by rw [hc 8 (by decide)]; reg_simp
  have h9 : y' 9 = y 9 := by rw [hc 9 (by decide)]; reg_simp
  iterate 6 wp_step
  exact tn_74c n x f μ os c e G D hx0 hgp hsp hD σ hσ k K _ g ν' os1 (by nst I2) hσK
    (by reg_simp; rw [h9, hy9]) (by reg_simp; rw [h19, hy19]) (by reg_simp; rw [h8, hy8])
    (by reg_simp; rw [I2.y0 hx0]; rfl) (by reg_simp; rw [I2.y0 hx0]; rfl) (by reg_simp) (by reg_simp)

theorem addiw_ofNat (i d : Nat) (h : i + d < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i + BitVec.ofNat 64 d)) = BitVec.ofNat 64 (i + d) := by
  rw [show BitVec.ofNat 64 i + BitVec.ofNat 64 d = BitVec.ofNat 64 (i + d) by bv_omega]
  exact sext32_of_lt _ (by simp; omega)

theorem byte_ne_e {v : Byte} (h : ¬ BitVec.setWidth 64 v = 101#64) : v ≠ 101#8 := by
  rintro rfl; exact h (by decide)

set_option maxHeartbeats 8000000 in
/-- The scan step at `&to_string+0x1a4`: read `tmp[i+1]`; on `'e'` go to `atoi`, else continue. -/
theorem tn_66c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (σ i K T E : Nat) (b : Nat → Byte) (hσ : σ ≤ 1)
    (hσK : σ + K ≤ i + 1) (hT : T ≤ 30) (hiE : i < E) (hET : E < T) (hbE : b E = 101#8) (hbT : b T = 0)
    (hb : ∀ j, i < j → j ≤ T → ν.load (x 2 - 256#64 + 24#64 + BitVec.ofNat 64 j) 1 = some (b j))
    (hy19 : y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ) (hy8 : y 8 = BitVec.ofNat 64 K)
    (hy13 : y 13 = BitVec.ofNat 64 i) (hy14 : y 14 = x 2 - 256#64 + 24#64 + BitVec.ofNat 64 i)
    (hy16 : y 16 = 46#64) (hy11 : y 11 = 101#64)
    (k : TsK n x f μ os c e G D)
    (ih : ∀ K', σ + K' ≤ i + 1 → ∀ (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS), NSt x f μ os c e G D y g ν os1 →
      y 9 = x 2 - 256#64 + 64#64 → y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ →
      (∀ j, i + 1 < j → j ≤ T → ν.load (x 2 - 256#64 + 24#64 + BitVec.ofNat 64 j) 1 = some (b j)) →
      i + 1 < E → y 8 = BitVec.ofNat 64 K' → y 13 = BitVec.ofNat 64 (i + 1) →
      y 14 = x 2 - 256#64 + 24#64 + BitVec.ofNat 64 (i + 1) → y 16 = 46#64 → y 11 = 101#64 →
      Wp n ⟨&to_string+0x190#64, y, g, ν, os1⟩) :
    Wp n ⟨&to_string+0x1a4#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have hl := hb (i + 1) (by omega) (by omega)
  rw [← add_ofNat_succ] at hl
  wps hD'
  rw [hy14, hl]; simp only [Option.getD_some]
  wp_step; wp_step; wp_step
  have y2 := I.y2
  pc_cases h1
  · wp_step
    rw [hy13, addiw_ofNat i 2 (by omega)]
    refine tn_714 n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 ?_ ?_ σ K (i + 2) T
      hσ (by omega) (by omega) (by omega) (by rw [← hbT]; exact hb T (by omega) (Nat.le_refl T))
      ?_ ?_ ?_ k
    · nst I
    · reg_simp; exact hy9
    · reg_simp; exact hy19
    · reg_simp; exact hy8
    · reg_simp
  · have hne : i + 1 ≠ E := fun h => byte_ne_e h1 (h ▸ hbE)
    wp_step; wp_step
    rw [hy13, addiw_ofNat i 1 (by omega), hy14, add_ofNat_succ]
    exact ih K (by omega) _ g ν os1 (by nst I) (by (try reg_simp); exact hy9) (by (try reg_simp); exact hy19)
      (fun j h1 h2 => hb j (by omega) h2) (by omega) (by (try reg_simp); exact hy8) (by reg_simp)
      (by reg_simp) (by (try reg_simp); exact hy16) (by (try reg_simp); exact hy11)

theorem load_scan {ν : Mem} (s : BitVec 64) (hs : s.toNat < 2 ^ 63) (K j : Nat) (w : BitVec 8)
    (h : K < 24 + j) (hj : j ≤ 30) :
    (ν.store (s + BitVec.ofNat 64 K) 1 w).load (s + 24#64 + BitVec.ofNat 64 j) 1
      = ν.load (s + 24#64 + BitVec.ofNat 64 j) 1 :=
  load_store_disjoint (n := 1) w (by bv_omega) (by bv_omega) (by bv_omega)

theorem st_addr (a : BitVec 64) (K : Nat) :
    BitVec.ofNat 64 K + 128#64 + a + 18446744073709551488#64 = a + BitVec.ofNat 64 K := by bv_omega

set_option maxHeartbeats 8000000 in
/-- The scan loop head at `&to_string+0x190`: store a non-`'.'` byte as the next digit. -/
theorem tn_658s (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (σ i K T E : Nat) (b : Nat → Byte) (hσ : σ ≤ 1)
    (hσK : σ + K ≤ i) (hT : T ≤ 30) (hiE : i < E) (hET : E < T) (hbE : b E = 101#8) (hbT : b T = 0)
    (hb : ∀ j, i < j → j ≤ T → ν.load (x 2 - 256#64 + 24#64 + BitVec.ofNat 64 j) 1 = some (b j))
    (hy19 : y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ) (hy8 : y 8 = BitVec.ofNat 64 K)
    (hy13 : y 13 = BitVec.ofNat 64 i) (hy14 : y 14 = x 2 - 256#64 + 24#64 + BitVec.ofNat 64 i)
    (hy16 : y 16 = 46#64) (hy11 : y 11 = 101#64)
    (k : TsK n x f μ os c e G D)
    (ih : ∀ K', σ + K' ≤ i + 1 → ∀ (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS), NSt x f μ os c e G D y g ν os1 →
      y 9 = x 2 - 256#64 + 64#64 → y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ →
      (∀ j, i + 1 < j → j ≤ T → ν.load (x 2 - 256#64 + 24#64 + BitVec.ofNat 64 j) 1 = some (b j)) →
      i + 1 < E → y 8 = BitVec.ofNat 64 K' → y 13 = BitVec.ofNat 64 (i + 1) →
      y 14 = x 2 - 256#64 + 24#64 + BitVec.ofNat 64 (i + 1) → y 16 = 46#64 → y 11 = 101#64 →
      Wp n ⟨&to_string+0x190#64, y, g, ν, os1⟩) :
    Wp n ⟨&to_string+0x190#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  wp_step
  pc_cases h1
  · exact tn_66c n x f μ os c e G D hx0 hgp hsp hD y g ν os1 I hy9 σ i K T E b hσ (by omega) hT hiE hET hbE hbT hb
      hy19 hy8 hy13 hy14 hy16 hy11 k ih
  · wp_step; wp_step
    wps hD'
    wp_step
    rw [hy8, y2, st_addr]
    mem_let ν1
    have hK1 : KeepPerm ν ν1 := by keep_perm
    have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 136) := by stack_frame
    have I1 := I.stk hsp (by omega) hF1 hK1
    refine tn_66c n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 (by nst I1) (by (try reg_simp); exact hy9)
      σ i (K + 1) T E b hσ (by omega) hT hiE hET hbE hbT ?_ (by (try reg_simp); exact hy19) ?_
      (by (try reg_simp); exact hy13) (by (try reg_simp); exact hy14) (by (try reg_simp); exact hy16)
      (by (try reg_simp); exact hy11) k ?_
    · intro j h1 h2
      simp only [ν1]
      rw [load_scan _ (by bv_omega) K j _ (by omega) (by omega)]
      exact hb j (by omega) h2
    · reg_simp; exact addiw_ofNat K 1 (by omega)
    · exact ih

/-- The digit-scan loop from `&to_string+0x190`, by induction on the distance to the `'e'`. -/
theorem tn_658 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (σ T E : Nat) (b : Nat → Byte) (hσ : σ ≤ 1) (hT : T ≤ 30) (hET : E < T) (hbE : b E = 101#8)
    (hbT : b T = 0) (k : TsK n x f μ os c e G D) :
    ∀ d i K (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS), E = i + 1 + d → NSt x f μ os c e G D y g ν os1 →
    y 9 = x 2 - 256#64 + 64#64 → y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ → σ + K ≤ i →
    (∀ j, i < j → j ≤ T → ν.load (x 2 - 256#64 + 24#64 + BitVec.ofNat 64 j) 1 = some (b j)) →
    y 8 = BitVec.ofNat 64 K → y 13 = BitVec.ofNat 64 i →
    y 14 = x 2 - 256#64 + 24#64 + BitVec.ofNat 64 i → y 16 = 46#64 → y 11 = 101#64 →
    Wp n ⟨&to_string+0x190#64, y, g, ν, os1⟩ := by
  intro d
  induction d with
  | zero =>
    intro i K y g ν os1 hE I hy9 hy19 hσK hb hy8 hy13 hy14 hy16 hy11
    exact tn_658s n x f μ os c e G D hx0 hgp hsp hD y g ν os1 I hy9 σ i K T E b hσ hσK hT (by omega) hET hbE
      hbT hb hy19 hy8 hy13 hy14 hy16 hy11 k fun _ _ _ _ _ _ _ _ _ _ h => absurd h (by omega)
  | succ d ih =>
    intro i K y g ν os1 hE I hy9 hy19 hσK hb hy8 hy13 hy14 hy16 hy11
    exact tn_658s n x f μ os c e G D hx0 hgp hsp hD y g ν os1 I hy9 σ i K T E b hσ hσK hT (by omega) hET hbE
      hbT hb hy19 hy8 hy13 hy14 hy16 hy11 k
      fun K' hK' y g ν os1 I hy9 hy19 hb _ hy8 hy13 hy14 hy16 hy11 =>
        ih (i + 1) K' y g ν os1 (by omega) I hy9 hy19 hK' hb hy8 hy13 hy14 hy16 hy11

set_option maxHeartbeats 8000000 in
/-- The digit scan's entry at `&to_string+0x174`, at `tmp[σ]` (after the sign). -/
theorem tn_63c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (σ T E : Nat) (b : Nat → Byte) (hσ : σ ≤ 1) (hT : T ≤ 30)
    (hσE : σ ≤ E) (hET : E < T) (hbE : b E = 101#8) (hbT : b T = 0)
    (hb : ∀ j, σ < j → j ≤ T → ν.load (x 2 - 256#64 + 24#64 + BitVec.ofNat 64 j) 1 = some (b j))
    (hy19 : y 19 = x 2 - 256#64 + 64#64 + BitVec.ofNat 64 σ) (hy15 : y 15 = BitVec.setWidth 64 (b σ))
    (hy13 : y 13 = BitVec.ofNat 64 σ) (hy10 : y 10 = BitVec.ofNat 64 (σ + 1))
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x174#64, y, g, ν, os1⟩ := by
  have y2 := I.y2
  have y0 := I.y0 hx0
  iterate 7 wp_step
  rw [y0] at *
  pc_cases h1
  · refine tn_714 n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 ?_ ?_ σ 0 (σ + 1) T
      hσ (by omega) (by omega) (by omega) (by rw [← hbT]; exact hb T (by omega) (Nat.le_refl T))
      ?_ ?_ ?_ k
    · nst I
    · reg_simp; exact hy9
    · reg_simp; exact hy19
    · reg_simp; rw [y0]; rfl
    · reg_simp; exact hy10
  · have hne : σ ≠ E := fun h => byte_ne_e (by rw [← hy15]; exact h1) (h ▸ hbE)
    refine tn_658 n x f μ os c e G D hx0 hgp hsp hD σ T E b hσ hT hET hbE hbT k (E - σ - 1) σ 0 _ g ν os1
      (by omega) (by nst I) ?_ ?_ (by omega) hb ?_ ?_ ?_ ?_ ?_
    · reg_simp; exact hy9
    · reg_simp; exact hy19
    · reg_simp; rw [y0]; rfl
    · reg_simp; exact hy13
    · reg_simp; rw [y2, hy13]
    · reg_simp
    · reg_simp

theorem add24_ofNat (a : BitVec 64) : a + 24#64 + BitVec.ofNat 64 0 = a + 24#64 := by bv_omega
theorem add25_ofNat (a : BitVec 64) : a + 24#64 + BitVec.ofNat 64 1 = a + 25#64 := by bv_omega
theorem add64_ofNat (a : BitVec 64) : a + 64#64 + BitVec.ofNat 64 0 = a + 64#64 := by bv_omega
theorem add65_ofNat (a : BitVec 64) : a + 64#64 + BitVec.ofNat 64 1 = a + 65#64 := by bv_omega

theorem load_sign {ν : Mem} (s : BitVec 64) (hs : s.toNat < 2 ^ 63) (j : Nat) (w : BitVec 8) (hj : j ≤ 30) :
    (ν.store (s + 64#64) 1 w).load (s + 24#64 + BitVec.ofNat 64 j) 1 = ν.load (s + 24#64 + BitVec.ofNat 64 j) 1 :=
  load_store_disjoint (n := 1) w (by bv_omega) (by bv_omega) (by bv_omega)

set_option maxHeartbeats 8000000 in
/-- The sign check at `&to_string+0x158`: copy a leading `'-'` of the `%e` output to the buffer, then scan. -/
theorem tn_620 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1)
    (T E : Nat) (b : Nat → Byte) (hT : T ≤ 30) (hET : E < T) (hbE : b E = 101#8) (hbT : b T = 0)
    (hb : ∀ j, j ≤ T → ν.load (x 2 - 256#64 + 24#64 + BitVec.ofNat 64 j) 1 = some (b j))
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x158#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 := I.y0 hx0
  have h0 := hb 0 (by omega)
  rw [add24_ofNat] at h0
  wps hD'
  rw [y2, h0]; simp only [Option.getD_some]
  wp_step; wp_step
  rw [y0] at *
  pc_cases h1
  · have hE0 : E ≠ 0 := by
      rintro rfl; rw [hbE] at h1; exact absurd h1 (by decide)
    wps hD'
    wp_step
    wps hD'
    rw [y2] at *
    mem_let ν1
    have hK1 : KeepPerm ν ν1 := by keep_perm
    have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 136) := by stack_frame
    have I1 := I.stk hsp (by omega) hF1 hK1
    have hb1 : ∀ j, j ≤ T → ν1.load (x 2 - 256#64 + 24#64 + BitVec.ofNat 64 j) 1 = some (b j) := fun j hj => by
      simp only [ν1]; rw [load_sign _ (by bv_omega) j _ (by omega)]; exact hb j hj
    rw [← add25_ofNat, hb1 1 (by omega)]; simp only [Option.getD_some]
    iterate 4 wp_step
    refine tn_63c n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 (by nst I1) ?_ 1 T E b (by omega) hT
      (by omega) hET hbE hbT (fun j _ hj => hb1 j hj) ?_ ?_ ?_ ?_ k
    · reg_simp; rw [I.y2]
    · reg_simp; rw [I.y2, add65_ofNat]
    · reg_simp
    · reg_simp; rw [I.y0 hx0]; rfl
    · reg_simp; rw [I.y0 hx0]; rfl
  · iterate 4 wp_step
    refine tn_63c n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 (by nst I) ?_ 0 T E b (by omega) hT
      (by omega) hET hbE hbT (fun j _ hj => hb j hj) ?_ ?_ ?_ ?_ k
    · reg_simp; rw [y2]
    · reg_simp; rw [y2, add64_ofNat]
    · reg_simp
    · reg_simp; rw [I.y0 hx0]; rfl
    · reg_simp; rw [I.y0 hx0]; rfl

set_option maxHeartbeats 8000000 in
/-- After `snprintf(tmp, 40, "%.*e", p, d)` at `&to_string+0x144`: `strtod(tmp)`, compare, and either
retry with precision `p + 1` or go to the sign check. -/
theorem tn_60c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1) (p : Nat) (hp : p ≤ 16)
    (dv : BitVec 64) (hy8 : y 8 = BitVec.ofNat 64 p) (hy9 : y 9 = &"%sw"#64) (hy18 : y 18 = 17#64)
    (hg8 : g 8 = dv)
    (T E : Nat) (b : Nat → Byte) (hT : T ≤ 30) (hET : E < T) (hbE : b E = 101#8) (hbT : b T = 0)
    (hb : ∀ j, j ≤ T → ν.load (x 2 - 256#64 + 24#64 + BitVec.ofNat 64 j) 1 = some (b j))
    (k : TsK n x f μ os c e G D)
    (ih : p + 1 ≤ 16 → ∀ (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS), NSt x f μ os c e G D y g ν os1 →
      y 8 = BitVec.ofNat 64 (p + 1) → y 9 = &"%sw"#64 → y 18 = 17#64 → g 8 = dv →
      Wp n ⟨&to_string+0x12c#64, y, g, ν, os1⟩) :
    Wp n ⟨&to_string+0x144#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 := I.y0 hx0
  have hR : RW ν (x 2 - 256#64 + 24#64) (T + 1) := hD'.sub (by bv_omega) (by simp; bv_omega)
  obtain ⟨cs, hcs, hcl⟩ := cstring_of_term (L := T) hR.2.1 (hb T (Nat.le_refl T) ▸ hbT ▸ rfl)
  iterate 3 wp_step
  refine strtod_spec (str := cs) ⟨?_, ?_, I.T.W.data, ?_, I.T.W.text, ?_, ?_, ?_, ?_, ?_⟩
  · reg_simp; exact y0
  · reg_simp; exact I.y3 hgp
  · reg_simp; rw [y2]; unfold SpOk
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; rw [y2]; exact hcs
  · reg_simp; rw [y2]; unfold DataRange; right; bv_omega
  · reg_simp; rw [y2]; intro i hi h; unfold sdFoot InR errnoAddr at h; reg_simp at h; rw [y2] at h
    bv_omega
  · left; reg_simp
  intro y' g' ν' hc hfa hF hK ht
  have I2 := NSt.call (x := x) (f := f) (μ := μ) (os := os) (c := c) (e := e) (G := G) (g := g) (ν := ν)
    (os1 := os1) (os2 := os1) (by nst I) hsp
    (by omega) hc (fun r hr => hfa r (by omega) (by omega) (by omega)) hF (fun a h => by
      unfold sdFoot at h; reg_simp at h; rw [y2] at h
      rcases h with h | h | h | h
      · left; unfold InR at *; bv_omega
      · right; right; unfold InR at *; bv_omega
      · right; right; unfold InR errnoAddr at *; bv_omega
      · exact absurd h.1 (by simp)) hK rfl rfl
  have hb2 : ∀ j, j ≤ T → ν'.load (x 2 - 256#64 + 24#64 + BitVec.ofNat 64 j) 1 = some (b j) := fun j hj =>
    hF.load (hb j hj) fun i hi h => by
      unfold sdFoot at h; reg_simp at h; rw [y2] at h
      rcases h with h | h | h | h
      · unfold InR at *; bv_omega
      · unfold InR at *; bv_omega
      · unfold InR errnoAddr at *; bv_omega
      · exact absurd h.1 (by simp)
  have h8 : y' 8 = y 8 := by rw [hc 8 (by decide)]; reg_simp
  have h9 : y' 9 = y 9 := by rw [hc 9 (by decide)]; reg_simp
  have h18 : y' 18 = y 18 := by rw [hc 18 (by decide)]; reg_simp
  have g8 : g' 8 = g 8 := hfa 8 (by decide) (by decide) (by decide)
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step; wp_step
  pc_cases h1
  · wp_step
    rw [h8, hy8, addiw_ofNat p 1 (by omega)]
    wp_step
    pc_cases h2
    · exact tn_620 n x f μ os c e G D hx0 hgp hsp hD _ g' ν' os1 (by nst I2) T E b hT hET hbE hbT hb2 k
    · have hp1 : p + 1 ≤ 16 := by
        rw [h18, hy18] at h2
        rcases Nat.lt_or_ge p 16 with h | h
        · omega
        · exact absurd (by rw [show p + 1 = 17 by omega]) h2
      exact ih hp1 _ g' ν' os1 (by nst I2) (by reg_simp) (by (try reg_simp); rw [h9, hy9])
        (by (try reg_simp); rw [h18, hy18]) (by rw [g8, hg8])
  · exact tn_620 n x f μ os c e G D hx0 hgp hsp hD _ g' ν' os1 (by nst I2) T E b hT hET hbE hbT hb2 k

theorem tn_out_e {out : List Byte} (h : (101#8 : Byte) ∈ out) :
    ∃ E, E < out.length ∧ out.getD E 0 = 101#8 := by
  obtain ⟨E, hE, he⟩ := List.mem_iff_getElem.1 h
  exact ⟨E, hE, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hE]; simpa using he⟩

set_option maxHeartbeats 8000000 in
/-- One try at `&to_string+0x12c`: `snprintf(tmp, 40, "%.*e", p, d)`, then `strtod`. -/
theorem tn_5f4 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : NSt x f μ os c e G D y g ν os1) (p : Nat) (hp : p ≤ 16)
    (dv : BitVec 64) (hfin : dv >>> 52#6 &&& 2047#64 ≠ 2047#64)
    (hy8 : y 8 = BitVec.ofNat 64 p) (hy9 : y 9 = &"%sw"#64) (hy18 : y 18 = 17#64) (hg8 : g 8 = dv)
    (k : TsK n x f μ os c e G D)
    (ih : p + 1 ≤ 16 → ∀ (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS), NSt x f μ os c e G D y g ν os1 →
      y 8 = BitVec.ofNat 64 (p + 1) → y 9 = &"%sw"#64 → y 18 = 17#64 → g 8 = dv →
      Wp n ⟨&to_string+0x12c#64, y, g, ν, os1⟩) :
    Wp n ⟨&to_string+0x12c#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.T.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 := I.y0 hx0
  have hst := rodata_cstring (μ := ν) I.T.W.text 0xb54 [37, 46, 42, 101] (by decide) (by decide +kernel) (by decide)
  rw [show &_etext#64 + BitVec.ofNat 64 0xb54 = &"%.*e"#64 from rfl] at hst
  iterate 6 wp_step
  refine snprintf_spec' n _ g ν os1 [37, 46, 42, 101] 30 (by reg_simp; exact y0) I.T.W.data I.T.W.text ?_ ?_ ?_ ?_ ?_
    (by decide) ?_ ?_ (by decide) (fmtA_prec_e _ _ _ _ (by simp) ?_) ?_
  · reg_simp; rw [y2]; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; decide
  · reg_simp; rw [y2]; exact hD'.sub (by bv_omega) (by simp; bv_omega)
  · reg_simp; rw [y2]; unfold AboveSp; bv_omega
  · reg_simp; rw [y2]; unfold Disj eStatic; bv_omega
  · reg_simp; exact cstring_Bytes hst (by unfold DataRange; right; simp)
  · simp only [callBuf, bufSink]; reg_simp; rw [y2]
    refine ⟨by unfold DataRange; right; simp, by simpa using hst.1, ⟨?_, ?_, fun h => absurd rfl h, fun _ => ?_⟩, ?_⟩ <;>
      simp only [AboveSp, Disj, eStatic, List.length_cons, List.length_nil] <;> bv_omega
  · simp only [argW, List.getD_cons_zero]; reg_simp; rw [hy8]; simp; omega
  intro x' f' μ' os' out hfa hc hF hK ht hlen hb hnul hx10 hfs hfds hE
  have I2 := NSt.call (x := x) (f := f) (μ := μ) (os := os) (c := c) (e := e) (G := G) (g := g) (ν := ν)
    (os1 := os1) (by nst I) hsp (by omega) hc (fun r hr => hfa r (by omega)) hF (fun a h => by
      unfold snFoot at h; reg_simp at h; rw [y2] at h
      rcases h with h | h | h
      · left; unfold InR at *; bv_omega
      · left; unfold InR at *; bv_omega
      · right; right; unfold InR eStatic at *; bv_omega) hK hfs hfds
  have h8 : x' 8 = y 8 := by rw [hc 8 (by decide)]; reg_simp
  have h9 : x' 9 = y 9 := by rw [hc 9 (by decide)]; reg_simp
  have h18 : x' 18 = y 18 := by rw [hc 18 (by decide)]; reg_simp
  have g8 : f' 8 = g 8 := hfa 8 (by decide)
  reg_simp at hb hnul; rw [y2] at hb hnul
  rw [show (40#64).toNat - 1 = 39 from rfl, show min out.length 39 = out.length by omega] at hb hnul
  obtain ⟨E, hEl, hEe⟩ := tn_out_e (hE (eObA_prec_e _ (by simp; rw [hg8]; exact hfin)))
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  refine tn_60c n x f μ os c e G D hx0 hgp hsp hD x' f' μ' os' I2 p hp dv (by rw [h8, hy8]) (by rw [h9, hy9])
    (by rw [h18, hy18]) (by rw [g8, hg8]) out.length E (fun j => out.getD j 0) (by omega) hEl hEe
    (by simp) (fun j hj => ?_) k ih
  rcases Nat.lt_or_ge j out.length with h | h
  · exact hb j h
  · obtain rfl : j = out.length := by omega
    rw [hnul]; simp

/-- The precision loop from `&to_string+0x12c`. -/
theorem tn_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (dv : BitVec 64) (hfin : dv >>> 52#6 &&& 2047#64 ≠ 2047#64) (k : TsK n x f μ os c e G D) :
    ∀ d p (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS), p + d = 16 → NSt x f μ os c e G D y g ν os1 →
    y 8 = BitVec.ofNat 64 p → y 9 = &"%sw"#64 → y 18 = 17#64 → g 8 = dv →
    Wp n ⟨&to_string+0x12c#64, y, g, ν, os1⟩ := by
  intro d
  induction d with
  | zero =>
    intro p y g ν os1 hp I hy8 hy9 hy18 hg8
    exact tn_5f4 n x f μ os c e G D hx0 hgp hsp hD y g ν os1 I p (by omega) dv hfin hy8 hy9 hy18 hg8 k
      fun h => absurd h (by omega)
  | succ d ih =>
    intro p y g ν os1 hp I hy8 hy9 hy18 hg8
    exact tn_5f4 n x f μ os c e G D hx0 hgp hsp hD y g ν os1 I p (by omega) dv hfin hy8 hy9 hy18 hg8 k
      fun _ y g ν os1 I hy8 hy9 hy18 hg8 => ih (p + 1) y g ν os1 (by omega) I hy8 hy9 hy18 hg8

theorem fin_of_and (v : BitVec 64) (h : ¬ (v &&& 9218868437227405312#64 = 9218868437227405312#64)) :
    v >>> 52#6 &&& 2047#64 ≠ 2047#64 := by
  intro h'; apply h; bv_decide

set_option maxHeartbeats 8000000 in
/-- The number path's entry at `&to_string+0xfc` (a finite, non-zero double `a0`): save `s3`–`s6` and
`fs0`, then format. -/
theorem tn_5c4 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (hfin : ¬ (y 10 &&& 9218868437227405312#64 = 9218868437227405312#64))
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0xfc#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 : y 0 = 0 := by rw [I.hy 0 (by decide)]; exact hx0
  wps hD'; wps hD'; wp_step; wps hD'; wps hD'; wps hD'
  iterate 4 wp_step
  rw [y2]
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 224) := by stack_frame
  have I1 := I.stk hsp (by omega) hF1 hK1
  have hyx : ∀ j, 19 ≤ j → j ≤ 22 → y j = x j := fun j h1 h2 => by
    rw [I.hy j (by simp [callerSaved]; omega)]
  have hg8 : g 8 = f 8 := I.hg 8 (by decide)
  have T1 : TsSt x f μ os c e G D (updX (updX (updX y 8 0) 9 1073803264#64) 18 17#64) g ν1 os1 := by tsst I1
  have eN : nv x (updX (updX (updX y 8 0) 9 1073803264#64) 18 17#64) = updX (updX (updX y 8 0) 9 1073803264#64) 18 17#64 := by
    funext j; simp only [nv, updX]; split
    · rename_i h; rw [hyx j h.1 h.2]; repeat' split
      all_goals first | rfl | omega
    · rfl
  have eG : updF (updF g 8 (y 10)) 8 (f 8) = g := by
    funext j; simp only [updF]; split
    · subst_vars; exact hg8.symm
    · rfl
  have N : NSt x f μ os c e G D (updX (updX (updX y 8 0) 9 1073803264#64) 18 17#64) (updF g 8 (y 10)) ν1 os1 :=
    { T := by rw [eN, eG]; exact T1
      s3 := by rw [← hyx 19 (by omega) (by omega)]; simp only [ν1]; mem_simp hD'
      s4 := by rw [← hyx 20 (by omega) (by omega)]; simp only [ν1]; mem_simp hD'
      s5 := by rw [← hyx 21 (by omega) (by omega)]; simp only [ν1]; mem_simp hD'
      s6 := by rw [← hyx 22 (by omega) (by omega)]; simp only [ν1]; mem_simp hD'
      fs0 := by rw [← hg8]; simp only [ν1]; mem_simp hD' }
  exact tn_loop n x f μ os c e G D hx0 hgp hsp hD (y 10) (fin_of_and _ hfin) k 16 0 _ _ ν1 os1 rfl N
    (by reg_simp; rfl) (by reg_simp) (by reg_simp) (by simp [updF])

end JuicySteak.Image
