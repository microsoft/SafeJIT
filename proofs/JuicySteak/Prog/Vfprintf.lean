import JuicySteak.Prog.FmtStep
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! # `vfprintf` and `fprintf`

`vfprintf(f, fmt, ap)` runs `__fmt` on a `FILE` sink in its frame, then `end_call`. The
format facts are stated at the caller's `sp`; `FmtV.transfer` moves them below the frame. -/

/-! ## Moving format facts down the stack -/

/-- `S` lies on the stack below `sp`. -/
def StackBelow (S : Addr → Prop) (sp : Addr) : Prop := ∀ a, S a → &__libc_stack ≤ a.toNat ∧ a.toNat < sp.toNat

section
variable {μ ν : Mem} {S : Addr → Prop} {sp sp' : Addr} {s : Sink}

theorem StackBelow.byte (hF : Frame μ ν S) (hS : StackBelow S sp) {a : Addr} {n : Nat}
    (hA : AboveSp a n sp) (hl : a.toNat + n < 2 ^ 64) (hr : μ.readable a n) :
    ∀ i < n, ν (a + BitVec.ofNat 64 i) = μ (a + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨c, hc, -⟩ := hr.2 i hi
  rw [hc, hF _ _ hc fun h => ?_]
  have := hS _ h; unfold AboveSp at hA
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega

theorem StackBelow.load (hF : Frame μ ν S) (hS : StackBelow S sp) {a : Addr} {n : Nat}
    (hA : AboveSp a n sp) (hl : a.toNat + n < 2 ^ 64) (hr : μ.readable a n) (j k : Nat) (hjk : j + k ≤ n) :
    ν.load (a + BitVec.ofNat 64 j) k = μ.load (a + BitVec.ofNat 64 j) k := by
  apply load_congr; intro i hi
  rw [ofNat_add_ofNat]; exact hS.byte hF hA hl hr (j + i) (by omega)

theorem Sink.Rd.transfer {a : Addr} {n : Nat} (h : s.Rd μ a n sp) (hK : KeepPerm μ ν) (hsp : sp'.toNat ≤ sp.toNat) :
    s.Rd ν a n sp' :=
  ⟨h.1, hK.can h.2.1, h.2.2.1.mono hsp, h.2.2.2⟩

theorem Sink.Rd.ld {a : Addr} {n : Nat} (h : s.Rd μ a n sp) (hF : Frame μ ν S) (hS : StackBelow S sp) (j k : Nat)
    (hjk : j + k ≤ n) : ν.load (a + BitVec.ofNat 64 j) k = μ.load (a + BitVec.ofNat 64 j) k :=
  hS.load hF h.2.2.1.1 h.1.lt h.2.1 j k hjk

theorem DirOk.transfer {t : List Byte} {ap : Addr} {b : Nat} (h : DirOk s μ sp t ap b) (hF : Frame μ ν S)
    (hK : KeepPerm μ ν) (hS : StackBelow S sp) (hsp : sp'.toNat ≤ sp.toNat) : DirOk s ν sp' t ap b := by
  obtain ⟨hal, hR, hi, hc, hs, he, hp, hn⟩ := h
  have ld := hR.ld hF hS
  have hw : (parseDir t).width ν ap = (parseDir t).width μ ap := by
    unfold Dir.width Dir.arg32; split
    · rw [ld 0 4 (by unfold Dir.nargs; split <;> simp_all <;> omega)]
    · rfl
  have hpv : (parseDir t).precV ν ap = (parseDir t).precV μ ap := by
    unfold Dir.precV Dir.arg32; split
    · rfl
    · rename_i hpn
      rw [ld (8 * if (parseDir t).wstar then 1 else 0) 4 (by unfold Dir.nargs; rw [hpn]; split <;> simp <;> omega)]
    · rfl
  refine ⟨hal, hR.transfer hK hsp, ?_, ?_, ?_, ?_, hp, hn⟩
  · rw [hw, hpv]; exact hi
  · rw [hw]; exact hc
  · intro h115
    have hv : ν.load (ap + BitVec.ofNat 64 (8 * (parseDir t).valSlot)) 8 =
        μ.load (ap + BitVec.ofNat 64 (8 * (parseDir t).valSlot)) 8 :=
      ld _ 8 (by
        have : (parseDir t).hasArg = true := by simp [Dir.hasArg, h115]
        unfold Dir.nargs Dir.valSlot; rw [this]; split <;> split <;> simp <;> omega)
    obtain ⟨n, h1, h2, h3⟩ := hs h115
    refine ⟨n, fun hv0 => ?_, fun hv0 => h2 (by simpa [hv] using hv0), by rw [hw]; exact h3⟩
    simp only [hv] at hv0 ⊢
    obtain ⟨q1, q2, q3, q4⟩ := h1 hv0
    rw [hpv]
    refine ⟨q1, q2.transfer hK hsp, fun i hi => ?_, fun hq => ?_⟩
    · rw [q2.ld hF hS i 1 (by omega)]; exact q3 i hi
    · obtain ⟨r1, r2⟩ := q4 hq
      exact ⟨r1.transfer hK hsp, by rw [r1.ld hF hS n 1 (by omega)]; exact r2⟩
  · rw [hw, hpv]; exact he

theorem FmtV.transfer {t : List Byte} {ap : Addr} {m : Nat} (h : FmtV s μ sp t ap m) (hF : Frame μ ν S)
    (hK : KeepPerm μ ν) (hS : StackBelow S sp) (hsp : sp'.toNat ≤ sp.toNat) : FmtV s ν sp' t ap m := by
  induction h with
  | nil ap => exact .nil ap
  | lit c t ap m hc _ ih => exact .lit c t ap m hc ih
  | dir t ap b m hd _ ih => exact .dir t ap b m (hd.transfer hF hK hS hsp) ih

end

/-! ## `vfprintf` -/

def vfprintfAddr : Addr := &vfprintf#64

/-- `vfprintf`'s sink: `{f, NULL, 0, 0}` at `sp`. -/
def fileSink (fp sp : Addr) : Sink := ⟨sp, fp, 0, 0, 0⟩

/-- `vfprintf`'s frame pointer. -/
abbrev vsp (x : Nat → BitVec 64) : Addr := x 2 + 18446744073709551568#64

/-- What `vfprintf` may write: its frame and those below, the `FILE`'s state, `fmt_e`'s statics. -/
def vfFoot (sp fp a : Addr) : Prop := InR (sp - 1248#64) 1248 a ∨ InR (fp + 12#64) 4108 a ∨ InR eStatic 1300 a

/-- The continuation of `vfprintf(f, …)`. -/
def VfK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) : Prop :=
  ∀ x' f' μ' os', FAg f f' → Clobbers x x' callerSaved → Frame μ μ' (vfFoot (x 2) (x 10)) →
    KeepPerm μ μ' → textSegment.loaded μ' → PosOk μ' (x 10) → os'.fs = os.fs → os'.fds = os.fds →
    Wp n ⟨x 1 &&& ~~~1#64, x', f', μ', os'⟩

set_option maxHeartbeats 2000000 in
/-- `end_call`'s error check, the length check and the epilogue. -/
theorem vf_tail (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 1248 (x 2)) (hf : FilePtr (x 10))
    (k : VfK n x f μ os) (y f' : Nat → BitVec 64) (ν : Mem) (os' : OS) (hf' : FAg f f')
    (hy : Clobbers x y (callerSaved ++ [1, 2, 8])) (hy2 : y 2 = vsp x) (hy8 : y 8 = x 10)
    (hra : ν.load (vsp x + 40#64) 8 = some (x 1)) (hs0 : ν.load (vsp x + 32#64) 8 = some (x 8))
    (hF : Frame μ ν (vfFoot (x 2) (x 10))) (hK : KeepPerm μ ν) (htext : textSegment.loaded ν)
    (hpos : PosOk ν (x 10)) (hfs : os'.fs = os.fs) (hfds : os'.fds = os.fds) :
    Wp n ⟨&vfprintf+0x30#64, y, f', ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf2 := hf; unfold FilePtr at hf2
  have hD' := hD.keep hK
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have fin : ∀ z : Nat → BitVec 64, Clobbers x z (callerSaved ++ [1, 2, 8]) →
      z 2 = vsp x → Wp n ⟨&vfprintf+0x4c#64, z, f', ν, os'⟩ := by
    intro z hz hz2
    have hz0 : z 0 = 0 := (hz 0 (by decide)).trans hx0
    wps hD'; wps hD'
    rw [hz2]; simp only [hra, hs0, Option.getD_some]
    wp_step; wp_step
    refine k _ _ _ _ hf' (clobbers_restore hz ?_ ?_) hF hK htext hpos hfs hfds
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> reg_simp <;> try rfl
      rw [hz2]; bv_omega
    · clobbers
  wp_step <;> try simp only [hy8]
  rotate_left
  · rw_pre hD'
  wp_step
  pc_cases
  · wp_step; wp_step
    exact fin _ (by clob hy) (by reg_eq hy2)
  · wp_step <;> try simp only [hy2]
    rotate_left
    · rw_pre hD'
    wp_step; wp_step; wp_step
    pc_cases
    · wp_step; wp_step
      exact fin _ (by clob hy) (by reg_eq hy2)
    · wp_step
      exact fin _ (by clob hy) (by reg_eq hy2)

set_option maxHeartbeats 8000000 in
/-- `vfprintf(f, fmt, ap)` on an output stream `f`, with a valid format `fs` at `fmt`. -/
theorem vfprintf_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (fs : List Byte) (m : Nat)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : SpOk 1248 (x 2))
    (hf : FilePtr (x 10)) (hpos : PosOk μ (x 10)) (hout : FileOut μ os (x 10))
    (hB : Bytes μ (x 11) (fs ++ [0])) (hR : (fileSink (x 10) (vsp x)).Rd μ (x 11) (fs.length + 1) (x 2))
    (hnz : ∀ c ∈ fs, c ≠ 0) (hV : FmtV (fileSink (x 10) (vsp x)) μ (x 2) fs (x 12) m)
    (k : VfK n x f μ os) :
    Wp n ⟨vfprintfAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf2 := hf; unfold FilePtr at hf2
  have hD' := hD; unfold dataLo dataLen at hD'
  obtain ⟨pos, hpos, hp4⟩ := hpos
  unfold vfprintfAddr
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let μ1
  have hF1s : Frame μ μ1 (InR (x 2 - 48#64) 48) := by simp only [μ1]; stack_frame
  have hK1 : KeepPerm μ μ1 := by simp only [μ1]; keep_perm
  have hSB : StackBelow (InR (x 2 - 48#64) 48) (x 2) := fun a h => by unfold InR at h; bv_omega
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1s fun a h => by unfold InR at h; bv_omega
  have hD1 := hD.keep hK1
  have hD1' := hD1; unfold dataLo dataLen at hD1'
  have hpos1 : μ1.load (x 10 + 16#64) 8 = some pos := hF1s.load hpos fun i hi h => by unfold InR at h; bv_omega
  have hout1 : FileOut μ1 os (x 10) := hout.frame hF1s (fun i hi h => by unfold InR at h; bv_omega) rfl
  have l1 : μ1.load (vsp x + 40#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have l2 : μ1.load (vsp x + 32#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
  have hlt : (vsp x).toNat ≤ (x 2).toNat := by bv_omega
  have hso1 : SinkOk μ1 os (fileSink (x 10) (vsp x)) [] := by
    simp only [SinkOk, SinkData, fileSink]
    refine ⟨⟨?_, ?_, fun _ => ⟨hf, ⟨pos, hpos1, hp4⟩, hout1⟩, fun h0 => absurd h0 (by bv_omega)⟩, ?_⟩
    · exact hD1'.sub (by bv_omega) (by bv_omega)
    · simp only [μ1]; mem_simp hD'
    · simp only [μ1]; mem_simp hD'; rfl
  wp_step
  refine fmt_spec n _ f μ1 os (fileSink (x 10) (vsp x)) [] fs m
    { x0 := by reg_eq hx0
      D := hD1
      sp := by reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
      ok := by
        reg_simp
        refine ⟨by simp only [fileSink]; bv_omega, by unfold AboveSp; simp only [fileSink]; bv_omega,
          fun _ => by unfold Disj; simp only [fileSink]; bv_omega, fun h0 => absurd h0 (by simp only [fileSink]; bv_omega)⟩
      o := by reg_simp; rfl
      stA := by
        reg_simp
        refine ⟨by unfold AboveSp eStatic; bv_omega, by unfold Disj eStatic; simp only [fileSink]; bv_omega,
          fun _ => by unfold Disj eStatic; simp only [fileSink]; bv_omega, fun h0 => absurd h0 (by simp only [fileSink]; bv_omega)⟩
      fmtB := by
        reg_simp
        exact hB.frame hF1s hK1 fun i hi h => by
          have := hR.1.lt; have := hR.2.2.1.1; unfold AboveSp at this; unfold InR at h; simp at hi; bv_omega
      fmtR := by reg_simp; exact hR.transfer hK1 hlt
      nz := hnz } ht1 hso1 (by reg_simp; exact hV.transfer hF1s hK1 hSB hlt) (fun h0 => absurd h0 (by simp only [fileSink]; bv_omega)) ?_
  intro x2 f2 μ2 os2 out hf2' hc hF2 hK2 ht2 hso2 hlen hfs2 hfds2
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  reg_simp at hF2
  have hOl : (vsp x).toNat + 32 < 2 ^ 64 := by bv_omega
  have hF2' : Frame μ1 μ2 (vfFoot (x 2) (x 10)) := hF2.mono fun a h => by
    unfold fmtFoot Sink.foot fileSink at h; unfold vfFoot
    rcases h with h | (h | h | h) | h
    · left; unfold InR at *; bv_omega
    · left; unfold InR at *; bv_omega
    · exact .inr (.inl h.2)
    · exact absurd h.1 (by simp only [fileSink]; bv_omega)
    · exact .inr (.inr h)
  have hF12 : Frame μ μ2 (vfFoot (x 2) (x 10)) :=
    (hF1s.mono fun a h => .inl (by unfold InR at *; bv_omega)).trans hF2'
  have hK12 := hK1.trans hK2
  have m1 : μ2.load (vsp x + 40#64) 8 = some (x 1) := hF2.load l1 fun i hi h => by
    unfold fmtFoot Sink.foot fileSink at h
    rcases h with h | (h | h | h) | h
    · unfold InR at h; bv_omega
    · unfold InR at h; bv_omega
    · unfold InR at h; bv_omega
    · exact absurd h.1 (by simp only [fileSink]; bv_omega)
    · unfold InR eStatic at h; bv_omega
  have m2 : μ2.load (vsp x + 32#64) 8 = some (x 8) := hF2.load l2 fun i hi h => by
    unfold fmtFoot Sink.foot fileSink at h
    rcases h with h | (h | h | h) | h
    · unfold InR at h; bv_omega
    · unfold InR at h; bv_omega
    · unfold InR at h; bv_omega
    · exact absurd h.1 (by simp only [fileSink]; bv_omega)
    · unfold InR eStatic at h; bv_omega
  obtain ⟨-, hpos2, hout2⟩ := hso2.1.2.2.1 (by simp only [fileSink]; bv_omega)
  have hD2' := hD.keep hK12; unfold dataLo dataLen at hD2'
  wp_step <;> try simp only [BitVec.add_zero]
  rotate_left
  · rw_pre hD2'
  wp_step
  pc_cases
  · wp_step; wp_step
    obtain ⟨pos2, hp2, hp24⟩ := hpos2
    refine flush_buf_spec n _ f2 μ2 os2 (by reg_eq hx0) (hD.keep hK12) ht2 ?_ ?_ ?_ ?_
    · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
    · reg_simp; exact hf
    · reg_simp; obtain ⟨w, s, hw, hs⟩ := hout2; exact ⟨pos2, hp2, hp24, fun _ => ⟨w, s, hw, hs⟩⟩
    intro x3 μ3 os3 hc3 hF3 hK3 ht3 hpos3 hfs3 hfds3
    rw [clobbers_eq hc3 (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF3 hpos3
    have hF3' : Frame μ2 μ3 (vfFoot (x 2) (x 10)) := hF3.mono fun a h => by
      unfold flushFoot at h; unfold vfFoot
      rcases h with h | h
      · left; unfold InR at *; bv_omega
      · right; left; unfold InR at *; bv_omega
    have fr3 : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ2.load a m = some v →
        (∀ i < m, ¬ flushFoot (vsp x) (x 10) (a + BitVec.ofNat 64 i)) → μ3.load a m = some v :=
      fun h h' => hF3.load h h'
    wp_step
    exact vf_tail n x f μ os hx0 hD hsp hf k _ f2 μ3 os3 hf2' (by clob (fun _ _ => rfl)) (by reg_simp)
      (by reg_simp) (fr3 m1 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega)
      (fr3 m2 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega)
      (hF12.trans hF3') (hK12.trans hK3) ht3 ⟨0, hpos3, by decide⟩
      (hfs3.trans hfs2) (hfds3.trans hfds2)
  · exact vf_tail n x f μ os hx0 hD hsp hf k _ f2 μ2 os2 hf2' (by clob (fun _ _ => rfl)) (by reg_simp)
      (by reg_simp) m1 m2 hF12 hK12 ht2 hpos2 hfs2 hfds2

end JuicySteak.Image
