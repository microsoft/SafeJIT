/-
`stdio`: the buffered `FILE` layer of the libc (`src/libc/stdio.c`).

The safety invariant of a stream is `FileOk`: at most `BUFSIZ` bytes are
pending, and when some are, the stream's descriptor is an output stream (so
the eventual `write` is accepted by the syscall contract).
-/
import JuicySteak.Prog.Strtol
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-- `static FILE files[11]`: `{int fd, used, autoflush, err; size_t pos; char buf[4096]}`. -/
def filesAddr : Addr := &files#64

/-- `f` points to one of the `FILE`s. -/
def FilePtr (fp : Addr) : Prop :=
  &files ≤ fp.toNat ∧ fp.toNat + 4120 ≤ &__SDATA_BEGIN__ ∧ fp.toNat % 8 = 0

/-- The stream invariant of one `FILE`: at most `BUFSIZ` bytes are pending, and
pending bytes go to an output stream. -/
def FileOk (μ : Mem) (os : OS) (fp : Addr) : Prop :=
  ∃ pos : BitVec 64, μ.load (fp + 16#64) 8 = some pos ∧ pos.toNat ≤ 4096 ∧
    (pos ≠ 0 → ∃ w s, μ.load fp 4 = some w ∧ os.fds (w.signExtend 64).toNat = some (.out s))

/-- Stack frame `[sp, sp + d)` below `sp` fits in the static stack. -/
def SpOk (d : Nat) (sp : Addr) : Prop :=
  stackLo.toNat + d ≤ sp.toNat ∧ sp.toNat ≤ stackTop.toNat ∧ sp.toNat % 16 = 0

/-- What `flush_buf` writes: its frame, `err` and `pos`. -/
def flushFoot (sp fp a : Addr) : Prop := InR (sp - 48) 48 a ∨ InR (fp + 12#64) 12 a

def flushBufAddr : Addr := &flush_buf#64

theorem clobbers_restore {x y z : Nat → BitVec 64} {A B : List Nat} (hy : Clobbers x y (A ++ B))
    (hB : ∀ j ∈ B, z j = x j) (hz : Clobbers y z B) : Clobbers x z A := by
  intro j hj
  by_cases hb : j ∈ B
  · exact hB j hb
  · rw [hz j hb, hy j (by simp [hj, hb])]

theorem Clobbers.upd {x y : Nat → BitVec 64} {rs : List Nat} {j : Nat} {v : BitVec 64}
    (h : Clobbers x y rs) (hj : j ∈ rs) : Clobbers x (updX y j v) rs := by
  intro i hi
  have : i ≠ j := fun e => hi (e ▸ hj)
  simp only [updX, this, false_and, if_false]; exact h i hi

/-- `Clobbers x (updX … y …) rs` from `Clobbers x y rs`, all updated registers in `rs`. -/
macro "clob" h:term : tactic => `(tactic| repeat' (first | exact $h | refine Clobbers.upd ?_ (by decide)))

theorem Frame.text {μ μ' : Mem} {S : Addr → Prop} (h : textSegment.loaded μ) (hF : Frame μ μ' S)
    (hS : ∀ a, S a → &__rx_end ≤ a.toNat) : textSegment.loaded μ' := by
  intro i hi
  have hv : textSegment.vaddr = &__ehdr_start#64 := rfl
  have hm : textSegment.memsz = 0x128f4 := rfl
  refine hF _ _ (h i hi) fun hs => ?_
  have := hS _ hs
  rw [hv] at this; rw [hm] at hi
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

/-- The continuation of `flush_buf`. -/
def FlushK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) : Prop :=
  ∀ x' μ' os', Clobbers x x' callerSaved → Frame μ μ' (flushFoot (x 2) (x 10)) →
    KeepPerm μ μ' → textSegment.loaded μ' → μ'.load (x 10 + 16#64) 8 = some 0 →
    os'.fs = os.fs → os'.fds = os.fds → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩

set_option maxHeartbeats 1000000 in
theorem flush_ret (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 48 (x 2)) (hf : FilePtr (x 10))
    (k : FlushK n x f μ os)
    (m : Nat) (hm : m ≤ n) (y : Nat → BitVec 64) (ν : Mem) (os' : OS)
    (hy : Clobbers x y (callerSaved ++ [1, 2, 9])) (hy2 : y 2 = x 2 + 18446744073709551568#64)
    (hy9 : y 9 = x 10)
    (hra : ν.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1))
    (hs1 : ν.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9))
    (hF : Frame μ ν (flushFoot (x 2) (x 10))) (hK : KeepPerm μ ν) (htext : textSegment.loaded ν)
    (hfs : os'.fs = os.fs) (hfds : os'.fds = os.fds) :
    Wp m ⟨&flush_buf+0x94#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD.keep hK
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  wps hD'
  rw [hy2]; simp only [hra, Option.getD_some]
  wp_step <;> simp only [hy9]
  rotate_left
  · rw_pre hD'
  wps hD'
  have h1 : (ν.store (x 10 + 16#64) 8 0).load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9) := by
    mem_simp hD'; exact hs1
  rw [hy2, h1]
  wp_step; wp_step
  have hW : ν.writable (x 10 + 16#64) 8 := (hD'.access (by bv_omega) (by bv_omega) (by decide) (by bvo)).2.2
  refine (k _ _ _ (clobbers_restore hy ?_ ?_) (hF.trans (frame_store _ _ _ fun a h => .inr ?_))
    (hK.trans (keepPerm_store _ _ _ _)) (Segment.loaded_store textSegment_perm_w htext _ hW) ?_ hfs hfds).mono hm
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> reg_simp <;> try rfl
    rw [hy2]; bv_omega
  · clobbers
  · simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
  · mem_simp hD'

set_option maxHeartbeats 1000000 in
theorem flush_exit (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 48 (x 2)) (hf : FilePtr (x 10))
    (k : FlushK n x f μ os)
    (m : Nat) (hm : m ≤ n) (y : Nat → BitVec 64) (ν : Mem) (os' : OS)
    (hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9, 18, 19, 20])) (hy2 : y 2 = x 2 + 18446744073709551568#64)
    (hy9 : y 9 = x 10)
    (hra : ν.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1))
    (hs0 : ν.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8))
    (hs1 : ν.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9))
    (hs2 : ν.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18))
    (hs3 : ν.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19))
    (hs4 : ν.load (x 2 + 18446744073709551568#64) 8 = some (x 20))
    (hF : Frame μ ν (flushFoot (x 2) (x 10))) (hK : KeepPerm μ ν) (htext : textSegment.loaded ν)
    (hfs : os'.fs = os.fs) (hfds : os'.fds = os.fds) :
    Wp m ⟨&flush_buf+0x84#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD.keep hK
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  wps hD'; wps hD'; wps hD'; wps hD'
  rw [hy2]; simp only [hs0, hs2, hs3, hs4, Option.getD_some]
  refine flush_ret n x f μ os hx0 hD hsp hf k m hm _ ν os' (clobbers_restore (y := y) (B := [8, 18, 19, 20]) ?_ ?_ ?_)
    (by reg_eq hy2) (by reg_eq hy9) hra hs1 hF hK htext hfs hfds
  · intro j hj; refine hy j fun h => hj ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h | h | h | h | h | h <;> simp [h]
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> reg_simp
  · clobbers

theorem sysStep_write (a : Nat → BitVec 64) (μ : Mem) (os : OS) (o : SysOutcome) :
    sysStep 64#64 a μ os o ↔
      (∃ s, os.fds (a 0).toNat = some (.out s)) ∧ μ.readable (a 1) (a 2).toNat ∧
      ((∃ r, Sys.isErr r ∧ o = .ret r μ os) ∨ ∃ (k : Nat) (bs : List Byte),
        (k ≤ (a 2).toNat ∧ (0 < k ∨ (a 2).toNat = 0)) ∧ μ.loadList (a 1) k = some bs ∧
        ∃ s, os.fds (a 0).toNat = some (.out s) ∧
          o = .ret (BitVec.ofNat 64 k) μ { os with out := os.out ++ [(s, bs)] }) :=
  Iff.rfl

/-- A `write` returns an error or a count in `(0, len]` (for `len > 0`), and changes
neither memory nor the open files. -/
theorem sysStep_write_ret {a : Nat → BitVec 64} {μ μ' : Mem} {os os' : OS} {r : BitVec 64}
    (h : sysStep 64#64 a μ os (.ret r μ' os')) (hlen : 0 < (a 2).toNat) :
    μ' = μ ∧ os'.fs = os.fs ∧ os'.fds = os.fds ∧
      (sysFailed r ∨ (0 < r.toNat ∧ r.toNat ≤ (a 2).toNat)) := by
  rcases ((sysStep_write _ _ _ _).1 h).2.2 with ⟨r', hr, he⟩ | ⟨k, bs, ⟨hk, hk0⟩, -, s, -, he⟩
  · cases he; exact ⟨rfl, rfl, rfl, .inl ((sysFailed_iff _).2 hr)⟩
  · cases he
    have : k < 2 ^ 64 := by have := (a 2).isLt; omega
    refine ⟨rfl, rfl, rfl, .inr ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]; omega

/-- The loop state of `flush_buf` at `&flush_buf+0x48`. -/
structure FlushInv (x : Nat → BitVec 64) (μ : Mem) (os : OS) (pos w : BitVec 64) (w32 : BitVec 32)
    (y : Nat → BitVec 64) (ν : Mem) (os' : OS) : Prop where
  hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9, 18, 19, 20])
  y2 : y 2 = x 2 + 18446744073709551568#64
  y9 : y 9 = x 10
  y18 : y 18 = x 10 + 24#64
  y19 : y 19 = 18446744073709551612#64
  y20 : y 20 = 1#64
  y13 : y 13 = pos
  y8 : (y 8).toNat < pos.toNat
  ra : ν.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1)
  s0 : ν.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8)
  s1 : ν.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9)
  s2 : ν.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18)
  s3 : ν.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19)
  s4 : ν.load (x 2 + 18446744073709551568#64) 8 = some (x 20)
  pos : ν.load (x 10 + 16#64) 8 = some pos
  fd : ν.load (x 10) 4 = some w32
  F : Frame μ ν (flushFoot (x 2) (x 10))
  K : KeepPerm μ ν
  text : textSegment.loaded ν
  fs : os'.fs = os.fs
  fds : os'.fds = os.fds

set_option maxHeartbeats 4000000 in
theorem flush_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 48 (x 2)) (hf : FilePtr (x 10))
    (k : FlushK n x f μ os) (pos w : BitVec 64) (w32 : BitVec 32) (hp : pos.toNat ≤ 4096)
    (st : Nat) (hfd : os.fds (w32.signExtend 64).toNat = some (.out st)) :
    ∀ m, m ≤ n → ∀ y ν os', FlushInv x μ os pos w w32 y ν os' → Wp m ⟨&flush_buf+0x48#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro hm y ν os' I
  cases m with
  | zero => exact Wp.zero _
  | succ m =>
  have hD' := hD.keep I.K
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  wp_step_later <;> simp only [I.y9]
  rotate_left
  · rw_pre hD'
  iterate 6 wp_step
  wp_step
  pc_cases
  · exact flush_exit n x f μ os hx0 hD hsp hf k m (by omega) _ ν os' (by clob I.hy) (by reg_eq I.y2)
      (by reg_eq I.y9) I.ra I.s0 I.s1 I.s2 I.s3 I.s4 I.F I.K I.text I.fs I.fds
  wp_step <;> try simp only [I.y9]
  rotate_left
  · rw_pre hD'
  rw [I.fd]; simp only [Option.getD_some]
  have hlen : 0 < (y 13 - y 8).toNat := by have := I.y8; rw [I.y13] at *; bv_omega
  have hrd : ν.readable (y 18 + y 8) (y 13 - y 8).toNat := by
    have := I.y8; rw [I.y13, I.y18] at *
    exact readable_of_RW (hD'.sub (by bv_omega) (by bv_omega))
  wp_step
  refine syscall_spec _ _ _ _ _ ?_ ?_ <;> reg_simp
  · exact ⟨_, (sysStep_write _ _ _ _).2 ⟨⟨st, by simpa [args6, I.fds] using hfd⟩, hrd,
      .inl ⟨-1, ⟨1, by decide, by decide, rfl⟩, rfl⟩⟩⟩
  intro r μ' os2 h
  obtain ⟨rfl, hfs2, hfds2, hr⟩ := sysStep_write_ret h hlen
  refine ⟨I.text, fun x' hc hx => ?_⟩
  rw [clobbers_eq hc (by decide)]; simp only [List.foldl]
  simp only [BitVec.reduceAnd, BitVec.reduceNot, hx]
  have hc' : Clobbers x (updX (updX (updX (updX (updX (updX (updX (updX (updX (updX (updX (updX (updX (updX
      (updX (updX y 11 (BitVec.signExtend 64 ((μ'.load (x 10 + 12#64) 4).getD 0))) 16 0) 15 0) 14 0)
      13 (y 13 - y 8)) 12 (y 18 + y 8)) 10 64#64) 11 (BitVec.signExtend 64 w32)) 1 1073793628#64)
      10 r) 11 (x' 11)) 12 (x' 12)) 13 (x' 13)) 14 (x' 14)) 15 (x' 15)) 17 (x' 17))
      (callerSaved ++ [1, 2, 8, 9, 18, 19, 20]) := by clob I.hy
  wp_step
  pc_cases
  · wp_step <;> try simp only [I.y9]
    rotate_left
    · rw_pre hD'
    rw [I.pos]; simp only [Option.getD_some]
    wp_step
    pc_cases
    · exfalso; have := I.y8; (try reg_simp at hpc); bv_omega
    · exact ih m (by omega) (by omega) _ μ' os2
        ⟨hc'.upd (by decide), by reg_eq I.y2, by reg_eq I.y9, by reg_eq I.y18, by reg_eq I.y19,
          by reg_eq I.y20, by reg_simp, by reg_simp; exact I.y8, I.ra, I.s0, I.s1, I.s2, I.s3, I.s4,
          I.pos, I.fd, I.F, I.K, I.text, hfs2.trans I.fs, hfds2.trans I.fds⟩
  wp_step
  pc_cases
  · have hr' : 0 < r.toNat ∧ r.toNat ≤ (y 13 - y 8).toNat := by
      rcases hr with hr | hr
      · exfalso; unfold sysFailed at hr; (try reg_simp at hpc); bv_decide
      · exact hr
    wp_step
    wp_step <;> try simp only [I.y9]
    rotate_left
    · rw_pre hD'
    rw [I.pos]; simp only [Option.getD_some]
    wp_step
    pc_cases
    · exact flush_exit n x f μ os hx0 hD hsp hf k m (by omega) _ μ' os2 (by clob hc')
        (by reg_eq I.y2) (by reg_eq I.y9) I.ra I.s0 I.s1 I.s2 I.s3 I.s4 I.F I.K I.text
        (hfs2.trans I.fs) (hfds2.trans I.fds)
    · exact ih m (by omega) (by omega) _ μ' os2
        ⟨hc'.upd (by decide) |>.upd (by decide), by reg_eq I.y2, by reg_eq I.y9, by reg_eq I.y18,
          by reg_eq I.y19, by reg_eq I.y20, by reg_simp, by reg_simp at hpc ⊢; bv_omega,
          I.ra, I.s0, I.s1, I.s2, I.s3, I.s4,
          I.pos, I.fd, I.F, I.K, I.text, hfs2.trans I.fs, hfds2.trans I.fds⟩
  · wp_step <;> try simp only [I.y9]
    rotate_left
    · rw_pre hD'
    rw [I.pos]; simp only [Option.getD_some]
    wp_step <;> try simp only [I.y9, I.y20]
    rotate_left
    · rw_pre hD'
    have hW : μ'.writable (x 10 + 12#64) 4 := (hD'.access (by bv_omega) (by bv_omega) (by decide) (by bvo)).2.2
    mem_let μ2
    have hF2 : Frame μ μ2 (flushFoot (x 2) (x 10)) := I.F.trans (frame_store _ _ _ fun a h => .inr (by
      simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega))
    have hK2 : KeepPerm μ μ2 := I.K.trans (keepPerm_store _ _ _ _)
    have ht2 : textSegment.loaded μ2 := Segment.loaded_store textSegment_perm_w I.text _ hW
    have l1 : μ2.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1) := by simp only [μ2]; mem_simp hD'; exact I.ra
    have l2 : μ2.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8) := by simp only [μ2]; mem_simp hD'; exact I.s0
    have l3 : μ2.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9) := by simp only [μ2]; mem_simp hD'; exact I.s1
    have l4 : μ2.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18) := by simp only [μ2]; mem_simp hD'; exact I.s2
    have l5 : μ2.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19) := by simp only [μ2]; mem_simp hD'; exact I.s3
    have l6 : μ2.load (x 2 + 18446744073709551568#64) 8 = some (x 20) := by simp only [μ2]; mem_simp hD'; exact I.s4
    have l7 : μ2.load (x 10 + 16#64) 8 = some pos := by simp only [μ2]; mem_simp hD'; exact I.pos
    have l8 : μ2.load (x 10) 4 = some w32 := by simp only [μ2]; mem_simp hD'; exact I.fd
    wp_step
    pc_cases
    · exact ih m (by omega) (by omega) _ μ2 os2
        ⟨hc'.upd (by decide), by reg_eq I.y2, by reg_eq I.y9, by reg_eq I.y18,
          by reg_eq I.y19, by reg_eq I.y20, by reg_simp, by reg_simp; exact I.y8,
          l1, l2, l3, l4, l5, l6, l7, l8, hF2, hK2, ht2, hfs2.trans I.fs, hfds2.trans I.fds⟩
    · exfalso; have := I.y8; (try reg_simp at hpc); bv_omega

set_option maxHeartbeats 4000000 in
/-- `flush_buf(f)`: writes out the pending bytes of `f` (retrying on `EINTR`, setting
`err` on failure) and empties the buffer. -/
theorem flush_buf_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 48 (x 2)) (hf : FilePtr (x 10)) (hok : FileOk μ os (x 10))
    (k : FlushK n x f μ os) :
    Wp n ⟨flushBufAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD
  unfold dataLo dataLen at hD'
  obtain ⟨pos, hpos, hp, hfd⟩ := hok
  unfold flushBufAddr
  wps hD'
  rw [hpos]; simp only [Option.getD_some]
  wp_step; wps hD'; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (flushFoot (x 2) (x 10)) := by
    refine Frame.mono (S := InR (x 2 - 48) 48) ?_ fun a h => .inl h
    stack_frame
  have hD1 := hD'.keep hK1
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun a h => by
    unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  wp_step; wp_step
  pc_cases
  · refine flush_ret n x f μ os hx0 hD hsp hf k n (Nat.le_refl _) _ μ1 os ?_ ?_ ?_ ?_ ?_ hF1 hK1 ht1 rfl rfl
    · clob (fun _ _ => rfl)
    · reg_simp
    · reg_simp
    · simp only [μ1]; mem_simp hD'
    · simp only [μ1]; mem_simp hD'
  have hp0 : pos ≠ 0 := by (try reg_simp at hpc); exact hpc
  obtain ⟨w32, st, hw, hfd⟩ := hfd hp0
  wps hD'; wps hD'; wps hD'; wps hD'
  mem_let μ2
  have hK2 : KeepPerm μ μ2 :=
    hK1.trans <| (keepPerm_store _ _ _ _).trans <| (keepPerm_store _ _ _ _).trans <|
      (keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)
  have hF2 : Frame μ μ2 (flushFoot (x 2) (x 10)) := by
    refine Frame.mono (S := InR (x 2 - 48) 48) ?_ fun a h => .inl h
    stack_frame
  have ht2 : textSegment.loaded μ2 := Frame.text htext hF2 fun a h => by
    unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  iterate 5 wp_step
  refine flush_loop n x f μ os hx0 hD hsp hf k pos 0 w32 hp st hfd n (Nat.le_refl _) _ μ2 os
    ⟨by clob (fun _ _ => rfl), by reg_simp, by reg_simp, by reg_simp, by reg_simp, by reg_simp,
      by reg_simp, by reg_simp; bv_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF2, hK2, ht2, rfl, rfl⟩
  all_goals simp only [μ2]; mem_simp hD'
  · exact hpos
  · exact hw

/-! ## `__stdio_write` -/

/-- The stream writes to an output descriptor. -/
def FileOut (μ : Mem) (os : OS) (fp : Addr) : Prop :=
  ∃ w s, μ.load fp 4 = some w ∧ os.fds (w.signExtend 64).toNat = some (.out s)

/-- At most `BUFSIZ` bytes are pending. -/
def PosOk (μ : Mem) (fp : Addr) : Prop :=
  ∃ pos : BitVec 64, μ.load (fp + 16#64) 8 = some pos ∧ pos.toNat ≤ 4096

theorem readable_byte {μ : Mem} {a : Addr} {n i : Nat} (h : DataRange a n) (hr : μ.readable a n)
    (hi : i < n) :
    DataAddr (a + BitVec.ofNat 64 i) 1 ∧ (∃ v, μ.load (a + BitVec.ofNat 64 i) 1 = some v) ∧
      μ.readable (a + BitVec.ofNat 64 i) 1 :=
  ⟨h.byte hi, let ⟨_, hc, _⟩ := hr.2 i hi; load_one_some hc, can_sub hr i 1 (by omega)⟩

/-- What `__stdio_write` writes: its frame and `flush_buf`'s, and `err`, `pos`, `buf`. -/
def writeFoot (sp fp a : Addr) : Prop := InR (sp - 96) 96 a ∨ InR (fp + 12#64) 4108 a

theorem writeFoot_text {sp fp a : Addr} (hsp : SpOk 96 sp) (hf : FilePtr fp) (h : writeFoot sp fp a) :
    &__rx_end ≤ a.toNat := by
  unfold SpOk at hsp; unfold FilePtr at hf
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  unfold writeFoot InR at h; rcases h with h | h <;> bv_omega

def stdioWriteAddr : Addr := &__stdio_write#64

/-- The continuation of `__stdio_write`. -/
def WriteK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) : Prop :=
  ∀ x' μ' os', Clobbers x x' callerSaved → Frame μ μ' (writeFoot (x 2) (x 10)) →
    KeepPerm μ μ' → textSegment.loaded μ' → PosOk μ' (x 10) →
    os'.fs = os.fs → os'.fds = os.fds → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩

set_option maxHeartbeats 1000000 in
theorem write_exit (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 96 (x 2))
    (k : WriteK n x f μ os) (y : Nat → BitVec 64) (ν : Mem) (os' : OS)
    (hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9, 18, 19])) (hy2 : y 2 = x 2 + 18446744073709551568#64)
    (hra : ν.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1))
    (hs0 : ν.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8))
    (hs1 : ν.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9))
    (hs2 : ν.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18))
    (hs3 : ν.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19))
    (hF : Frame μ ν (writeFoot (x 2) (x 10))) (hK : KeepPerm μ ν) (htext : textSegment.loaded ν)
    (hpos : PosOk ν (x 10)) (hfs : os'.fs = os.fs) (hfds : os'.fds = os.fds) :
    Wp n ⟨&__stdio_write+0x80#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD.keep hK
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  rw [hy2]; simp only [hra, hs0, hs1, hs2, hs3, Option.getD_some]
  wp_step; wp_step
  refine k _ _ _ (clobbers_restore hy ?_ ?_) hF hK htext hpos hfs hfds
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> reg_simp <;> try rfl
    rw [hy2]; bv_omega
  · clobbers

/-- The loop state of `__stdio_write` at `&__stdio_write+0x50`, with `i` bytes copied. -/
structure WriteInv (x : Nat → BitVec 64) (μ : Mem) (os : OS) (w32 : BitVec 32) (i : Nat)
    (y : Nat → BitVec 64) (ν : Mem) (os' : OS) : Prop where
  hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9, 18, 19])
  y2 : y 2 = x 2 + 18446744073709551568#64
  y9 : y 9 = x 10
  y18 : y 18 = x 11 + x 12
  y19 : y 19 = 4096#64
  y8 : y 8 = x 11 + BitVec.ofNat 64 i
  hi : i < (x 12).toNat
  y14 : (y 14).toNat ≤ 4096
  pos : ν.load (x 10 + 16#64) 8 = some (y 14)
  ra : ν.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1)
  s0 : ν.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8)
  s1 : ν.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9)
  s2 : ν.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18)
  s3 : ν.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19)
  fd : ν.load (x 10) 4 = some w32
  F : Frame μ ν (writeFoot (x 2) (x 10))
  K : KeepPerm μ ν
  text : textSegment.loaded ν
  fs : os'.fs = os.fs
  fds : os'.fds = os.fds

set_option maxHeartbeats 4000000 in
theorem write_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 96 (x 2)) (hf : FilePtr (x 10))
    (hp : DataRange (x 11) (x 12).toNat) (hrd : μ.readable (x 11) (x 12).toNat)
    (k : WriteK n x f μ os) (w32 : BitVec 32) (st : Nat)
    (hfd : os.fds (w32.signExtend 64).toNat = some (.out st)) :
    ∀ j i y ν os', i + j = (x 12).toNat → WriteInv x μ os w32 i y ν os' →
      Wp n ⟨&__stdio_write+0x50#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  intro j
  induction j with
  | zero => intro i y ν os' hj I; exfalso; have := I.hi; omega
  | succ j ih =>
  intro i y ν os' hj I
  have hD' := hD.keep I.K
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  have hrd' := I.K.can hrd
  wp_step; wp_step
  pc_cases
  · have h14 : (y 14).toNat < 4096 := by have := I.y14; (try reg_simp at hpc); rw [I.y19] at hpc; bv_omega
    wp_step
    wp_step <;> try simp only [I.y9]
    rotate_left
    · rw_pre hD'
    wp_step <;> try simp only [I.y8]
    rotate_left
    · exact readable_byte hp ((keepPerm_store _ _ _ _).can hrd') I.hi
    wp_step; wp_step
    wp_step <;> try simp only [I.y9]
    rotate_left
    · rw_pre hD'
    mem_let μ2
    have hK2 : KeepPerm μ μ2 := I.K.trans ((keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _))
    have hF2' : Frame ν μ2 (writeFoot (x 2) (x 10)) :=
      (frame_store _ _ _ fun a h => .inr (by simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega)).trans
      (frame_store _ _ _ fun a h => .inr (by simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega))
    have hF2 := I.F.trans hF2'
    have ht2 : textSegment.loaded μ2 := Frame.text I.text hF2' fun _ => writeFoot_text hsp hf
    have l1 : μ2.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1) := by simp only [μ2]; mem_simp hD'; exact I.ra
    have l2 : μ2.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8) := by simp only [μ2]; mem_simp hD'; exact I.s0
    have l3 : μ2.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9) := by simp only [μ2]; mem_simp hD'; exact I.s1
    have l4 : μ2.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18) := by simp only [μ2]; mem_simp hD'; exact I.s2
    have l5 : μ2.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19) := by simp only [μ2]; mem_simp hD'; exact I.s3
    have l7 : μ2.load (x 10 + 16#64) 8 = some (y 14 + 1#64) := by simp only [μ2]; mem_simp hD'
    have l8 : μ2.load (x 10) 4 = some w32 := by simp only [μ2]; mem_simp hD'; exact I.fd
    wp_step
    pc_cases
    · exact write_exit n x f μ os hx0 hD hsp k _ μ2 os' (by clob I.hy) (by reg_eq I.y2) l1 l2 l3 l4 l5
        hF2 hK2 ht2 ⟨_, l7, by bv_omega⟩ I.fs I.fds
    · refine ih (i + 1) _ μ2 os' (by omega)
        ⟨by clob I.hy, by reg_eq I.y2, by reg_eq I.y9, by reg_eq I.y18, by reg_eq I.y19,
          by reg_simp; rw [I.y8, BitVec.add_assoc, BitVec.ofNat_add], ?_, by reg_simp; bv_omega, by reg_simp; exact l7,
          l1, l2, l3, l4, l5, l8, hF2, hK2, ht2, I.fs, I.fds⟩
      have := I.hi; have := (x 12).isLt
      (try reg_simp at hpc); rw [I.y8, I.y18] at hpc
      refine Nat.lt_of_le_of_ne (by omega) fun he => hpc ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, he, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have h14 : y 14 = 4096#64 := by (try reg_simp at hpc); rw [I.y19] at hpc; exact Decidable.of_not_not hpc
    wp_step; wp_step
    refine flush_buf_spec n _ f ν os' (by reg_eq hy0) (hD.keep I.K) I.text ?_ ?_ ?_ ?_
    · reg_simp; rw [I.y2]; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
    · reg_simp; rw [I.y9]; exact hf
    · reg_simp; rw [I.y9]
      exact ⟨_, I.pos, I.y14, fun _ => ⟨w32, st, I.fd, by rw [I.fds]; exact hfd⟩⟩
    intro x' μ3 os3 hc hF3 hK3 ht3 hpos3 hfs3 hfds3
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF3 hpos3
    rw [I.y2, I.y9] at hF3; rw [I.y9] at hpos3
    have hF3' : Frame ν μ3 (writeFoot (x 2) (x 10)) := hF3.mono fun a h => by
      unfold flushFoot at h; unfold writeFoot InR at *; rcases h with h | h
      · left; bv_omega
      · right; bv_omega
    have hD3 := hD'.keep hK3
    have hrd3 := hK3.can hrd'
    have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, ν.load a m = some v →
        (∀ i < m, ¬ flushFoot (x 2 + 18446744073709551568#64) (x 10) (a + BitVec.ofNat 64 i)) →
        μ3.load a m = some v := fun h h' => hF3.load h h'
    have l1 : μ3.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1) :=
      fr I.ra fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
    have l2 : μ3.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8) :=
      fr I.s0 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
    have l3 : μ3.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9) :=
      fr I.s1 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
    have l4 : μ3.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18) :=
      fr I.s2 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
    have l5 : μ3.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19) :=
      fr I.s3 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
    have l8 : μ3.load (x 10) 4 = some w32 :=
      fr I.fd fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
    wp_step <;> try simp only [I.y9]
    rotate_left
    · rw_pre hD3
    rw [hpos3]; simp only [Option.getD_some]
    wp_step; wp_step
    wp_step <;> try simp only [I.y9]
    rotate_left
    · rw_pre hD3
    have ha : y 8 + 1#64 + 18446744073709551615#64 = x 11 + BitVec.ofNat 64 i := by rw [I.y8]; bv_omega
    wp_step <;> try simp only [ha]
    rotate_left
    · exact readable_byte hp ((keepPerm_store _ _ _ _).can hrd3) I.hi
    wp_step
    wp_step <;> try simp only [I.y9]
    rotate_left
    · rw_pre hD3
    mem_let μ4
    have hF4' : Frame μ3 μ4 (writeFoot (x 2) (x 10)) :=
      (frame_store _ _ _ fun a h => .inr (by simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega)).trans
      (frame_store _ _ _ fun a h => .inr (by simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega))
    have hF4 := I.F.trans (hF3'.trans hF4')
    have hK4 : KeepPerm μ μ4 :=
      I.K.trans (hK3.trans ((keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)))
    have ht4 : textSegment.loaded μ4 := Frame.text ht3 hF4' fun _ => writeFoot_text hsp hf
    have m1 : μ4.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1) := by simp only [μ4]; mem_simp hD3; exact l1
    have m2 : μ4.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8) := by simp only [μ4]; mem_simp hD3; exact l2
    have m3 : μ4.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9) := by simp only [μ4]; mem_simp hD3; exact l3
    have m4 : μ4.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18) := by simp only [μ4]; mem_simp hD3; exact l4
    have m5 : μ4.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19) := by simp only [μ4]; mem_simp hD3; exact l5
    have m7 : μ4.load (x 10 + 16#64) 8 = some 1#64 := by simp only [μ4]; mem_simp hD3
    have m8 : μ4.load (x 10) 4 = some w32 := by simp only [μ4]; mem_simp hD3; exact l8
    have hfs4 := hfs3.trans I.fs
    have hfds4 := hfds3.trans I.fds
    wp_step
    pc_cases
    · refine ih (i + 1) _ μ4 os3 (by omega)
        ⟨by clob I.hy, by reg_eq I.y2, by reg_eq I.y9, by reg_eq I.y18, by reg_eq I.y19,
          by reg_simp; rw [I.y8, BitVec.add_assoc, BitVec.ofNat_add], ?_, by reg_simp; decide, by reg_simp; exact m7,
          m1, m2, m3, m4, m5, m8, hF4, hK4, ht4, hfs4, hfds4⟩
      have := I.hi; have := (x 12).isLt
      (try reg_simp at hpc); rw [I.y8, I.y18] at hpc
      refine Nat.lt_of_le_of_ne (by omega) fun he => hpc ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, he, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact write_exit n x f μ os hx0 hD hsp k _ μ4 os3 (by clob I.hy) (by reg_eq I.y2) m1 m2 m3 m4 m5
        hF4 hK4 ht4 ⟨_, m7, by decide⟩ hfs4 hfds4

set_option maxHeartbeats 4000000 in
/-- `__stdio_write(f, p, n)`: appends `p[0..n)` to `f`'s buffer, flushing it when full. -/
theorem stdio_write_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 96 (x 2)) (hf : FilePtr (x 10)) (hpos : PosOk μ (x 10)) (hout : FileOut μ os (x 10))
    (hp : DataRange (x 11) (x 12).toNat) (hrd : μ.readable (x 11) (x 12).toNat)
    (k : WriteK n x f μ os) :
    Wp n ⟨stdioWriteAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD
  unfold dataLo dataLen at hD'
  obtain ⟨pos, hpos, hp4⟩ := hpos
  obtain ⟨w32, st, hw, hfd⟩ := hout
  unfold stdioWriteAddr
  wp_step
  pc_cases
  · wp_step
    exact k x μ os (fun _ _ => rfl) (Frame.refl _ _) (KeepPerm.refl _) htext ⟨pos, hpos, hp4⟩ rfl rfl
  have hlen : 0 < (x 12).toNat := by
    (try reg_simp at hpc); have : x 12 ≠ 0 := hpc; bv_omega
  wp_step; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  mem_simp hD'
  rw [hpos]; simp only [Option.getD_some]
  wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by
    simp only [μ1]
    exact (keepPerm_store _ _ _ _).trans <| (keepPerm_store _ _ _ _).trans <| (keepPerm_store _ _ _ _).trans <|
      (keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)
  have hF1 : Frame μ μ1 (writeFoot (x 2) (x 10)) := by
    refine Frame.mono (S := InR (x 2 - 48) 48) ?_ fun a h => .inl (by unfold InR at *; bv_omega)
    stack_frame
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun _ => writeFoot_text hsp hf
  iterate 5 wp_step
  refine write_loop n x f μ os hx0 hD hsp hf hp hrd k w32 st hfd (x 12).toNat 0 _ μ1 os (by omega)
    ⟨by clob (fun _ _ => rfl), by reg_simp, by reg_simp, by reg_simp, by reg_simp, by reg_simp; bv_omega,
      hlen, by reg_simp; exact hp4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF1, hK1, ht1, rfl, rfl⟩
  all_goals (try reg_simp); simp only [μ1]; mem_simp hD'
  · exact hpos
  · exact hw

/-! ## Output calls: `fputc`, `fwrite`, `fflush` -/

/-- What a stdio call with `d` bytes of stack writes: its stack and `err`, `pos`, `buf`. -/
theorem clobbers_restore' {x z : Nat → BitVec 64} {A B : List Nat} (hy : Clobbers x z (A ++ B))
    (hB : ∀ j ∈ B, z j = x j) : Clobbers x z A :=
  clobbers_restore hy hB fun _ _ => rfl

def ioFoot (d : Nat) (sp fp a : Addr) : Prop :=
  InR (sp - BitVec.ofNat 64 d) d a ∨ InR (fp + 12#64) 4108 a

/-- The continuation of a stdio output call on stream `fp` using `d` bytes of stack. -/
def IoK (d n : Nat) (x : Nat → BitVec 64) (fp : Addr) (f : Nat → BitVec 64) (μ : Mem) (os : OS) : Prop :=
  ∀ x' μ' os', Clobbers x x' callerSaved → Frame μ μ' (ioFoot d (x 2) fp) →
    KeepPerm μ μ' → textSegment.loaded μ' → PosOk μ' fp →
    os'.fs = os.fs → os'.fds = os.fds → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩

theorem ioFoot_text {d : Nat} {sp fp a : Addr} (hsp : SpOk d sp) (hf : FilePtr fp)
    (h : ioFoot d sp fp a) : &__rx_end ≤ a.toNat := by
  unfold SpOk at hsp; unfold FilePtr at hf
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  unfold ioFoot InR at h; rcases h with h | h <;> bv_omega

theorem FileOut.frame {μ ν : Mem} {os os' : OS} {fp : Addr} {S : Addr → Prop}
    (h : FileOut μ os fp) (hF : Frame μ ν S) (hS : ∀ i < 4, ¬ S (fp + BitVec.ofNat 64 i))
    (hfds : os'.fds = os.fds) : FileOut ν os' fp :=
  let ⟨w, s, hw, hs⟩ := h; ⟨w, s, hF.load hw hS, by rw [hfds]; exact hs⟩

theorem SpOk.mono {d e : Nat} {sp : Addr} (h : SpOk d sp) (he : e ≤ d) : SpOk e sp := by
  unfold SpOk at *; omega

def fputcAddr : Addr := &fputc#64

set_option maxHeartbeats 1000000 in
/-- The common exit of `fputc`: `end_call`'s error check and the epilogue. -/
theorem fputc_tail (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 144 (x 2)) (hf : FilePtr (x 11))
    (k : IoK 144 n x (x 11) f μ os) (y : Nat → BitVec 64) (ν : Mem) (os' : OS)
    (hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9])) (hy2 : y 2 = x 2 + 18446744073709551568#64)
    (hy9 : y 9 = x 11)
    (hra : ν.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1))
    (hs0 : ν.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8))
    (hs1 : ν.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9))
    (hF : Frame μ ν (ioFoot 144 (x 2) (x 11))) (hK : KeepPerm μ ν) (htext : textSegment.loaded ν)
    (hpos : PosOk ν (x 11)) (hfs : os'.fs = os.fs) (hfds : os'.fds = os.fds) :
    Wp n ⟨&fputc+0x34#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD.keep hK
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  wp_step <;> try simp only [hy9]
  rotate_left
  · rw_pre hD'
  wp_step
  have fin : ∀ z : Nat → BitVec 64, Clobbers x z (callerSaved ++ [1, 2, 8, 9]) →
      z 2 = x 2 + 18446744073709551568#64 → Wp n ⟨&fputc+0x40#64, z, f, ν, os'⟩ := by
    intro z hz hz2
    have hz0 : z 0 = 0 := (hz 0 (by decide)).trans hx0
    wps hD'; wps hD'; wps hD'
    rw [hz2]; simp only [hra, hs0, hs1, Option.getD_some]
    wp_step; wp_step
    refine k _ _ _ (clobbers_restore hz ?_ ?_) hF hK htext hpos hfs hfds
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> reg_simp <;> try rfl
      rw [hz2]; bv_omega
    · clobbers
  pc_cases
  · wp_step; wp_step
    exact fin _ (by clob hy) (by reg_eq hy2)
  · wp_step
    exact fin _ (by clob hy) (by reg_eq hy2)


theorem ioFoot_of_write {sp fp a : Addr} (hsp : SpOk 144 sp)
    (h : writeFoot (sp + 18446744073709551568#64) fp a) : ioFoot 144 sp fp a := by
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  unfold writeFoot ioFoot InR at *; rcases h with h | h
  · left; bv_omega
  · right; bv_omega

theorem ioFoot_of_flush {sp fp a : Addr} (hsp : SpOk 144 sp)
    (h : flushFoot (sp + 18446744073709551568#64) fp a) : ioFoot 144 sp fp a := by
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  unfold flushFoot ioFoot InR at *; rcases h with h | h
  · left; bv_omega
  · right; bv_omega

set_option maxHeartbeats 4000000 in
/-- `fputc(c, f)`: appends the byte `c` to `f` and runs `end_call`. -/
theorem fputc_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 144 (x 2)) (hf : FilePtr (x 11)) (hpos : PosOk μ (x 11)) (hout : FileOut μ os (x 11))
    (k : IoK 144 n x (x 11) f μ os) :
    Wp n ⟨fputcAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD
  unfold dataLo dataLen at hD'
  obtain ⟨pos, hpos, hp4⟩ := hpos
  unfold fputcAddr
  wp_step; wps hD'; wp_step; wps hD'; wp_step; wp_step; wp_step; wp_step; wps hD'; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by
    simp only [μ1]
    exact (keepPerm_store _ _ _ _).trans <| (keepPerm_store _ _ _ _).trans <|
      (keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)
  have hF1 : Frame μ μ1 (ioFoot 144 (x 2) (x 11)) := by
    refine Frame.mono (S := InR (x 2 - 48) 48) ?_ fun a h => .inl (by unfold InR at *; bv_omega)
    stack_frame
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun _ => ioFoot_text hsp hf
  have hD1 := hD.keep hK1
  have hD1' := hD1; unfold dataLo dataLen at hD1'
  have l1 : μ1.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have l2 : μ1.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
  have l3 : μ1.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9) := by simp only [μ1]; mem_simp hD'
  have hpos1 : μ1.load (x 11 + 16#64) 8 = some pos := by simp only [μ1]; mem_simp hD'; exact hpos
  have hout1 : FileOut μ1 os (x 11) := hout.frame hF1
    (fun i hi h => by unfold ioFoot InR at h; rcases h with h | h <;> bv_omega) rfl
  wp_step
  refine stdio_write_spec n _ f μ1 os (by reg_eq hx0) hD1 ht1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; exact hf
  · reg_simp; exact ⟨pos, hpos1, hp4⟩
  · reg_simp; exact hout1
  · reg_simp; unfold DataRange; bv_omega
  · reg_simp; exact readable_of_RW (hD1'.sub (by bv_omega) (by bv_omega))
  intro x2 μ2 os2 hc hF2 hK2 ht2 hpos2 hfs2 hfds2
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  reg_simp at hF2 hpos2
  have hF2' : Frame μ1 μ2 (ioFoot 144 (x 2) (x 11)) := hF2.mono fun _ h => ioFoot_of_write hsp h
  have hD2 := hD1'.keep hK2
  have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ1.load a m = some v →
      (∀ i < m, ¬ writeFoot (x 2 + 18446744073709551568#64) (x 11) (a + BitVec.ofNat 64 i)) →
      μ2.load a m = some v := fun h h' => hF2.load h h'
  have m1 := fr l1 fun i hi h => by unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
  have m2 := fr l2 fun i hi h => by unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
  have m3 := fr l3 fun i hi h => by unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
  have hout2 : FileOut μ2 os2 (x 11) := hout1.frame hF2
    (fun i hi h => by unfold writeFoot InR at h; rcases h with h | h <;> bv_omega) hfds2
  have hF12 := hF1.trans hF2'
  have hK12 := hK1.trans hK2
  wp_step
  rotate_left
  · rw_pre hD2
  wp_step
  pc_cases
  · wp_step; wp_step
    obtain ⟨pos2, hp2, hp24⟩ := hpos2
    refine flush_buf_spec n _ f μ2 os2 (by reg_eq hx0) (hD.keep hK12) ht2 ?_ ?_ ?_ ?_
    · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
    · reg_simp; exact hf
    · reg_simp; obtain ⟨w, s, hw, hs⟩ := hout2; exact ⟨pos2, hp2, hp24, fun _ => ⟨w, s, hw, hs⟩⟩
    intro x3 μ3 os3 hc3 hF3 hK3 ht3 hpos3 hfs3 hfds3
    rw [clobbers_eq hc3 (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF3 hpos3
    have hF3' : Frame μ2 μ3 (ioFoot 144 (x 2) (x 11)) := hF3.mono fun _ h => ioFoot_of_flush hsp h
    have fr3 : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ2.load a m = some v →
        (∀ i < m, ¬ flushFoot (x 2 + 18446744073709551568#64) (x 11) (a + BitVec.ofNat 64 i)) →
        μ3.load a m = some v := fun h h' => hF3.load h h'
    wp_step
    exact fputc_tail n x f μ os hx0 hD hsp hf k _ μ3 os3 (by clob (fun _ _ => rfl)) (by reg_simp)
      (by reg_simp) (fr3 m1 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega)
      (fr3 m2 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega)
      (fr3 m3 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega)
      (hF12.trans hF3') (hK12.trans hK3) ht3 ⟨0, hpos3, by decide⟩
      (hfs3.trans (hfs2.trans rfl)) (hfds3.trans hfds2)
  · exact fputc_tail n x f μ os hx0 hD hsp hf k _ μ2 os2 (by clob (fun _ _ => rfl)) (by reg_simp)
      (by reg_simp) m1 m2 m3 hF12 hK12 ht2 hpos2 hfs2 hfds2


def fwriteAddr : Addr := &fwrite#64

set_option maxHeartbeats 1000000 in
/-- The common exit of `fwrite` after `__stdio_write`. -/
theorem fwrite_tail (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 128 (x 2)) (hf : FilePtr (x 13))
    (k : IoK 128 n x (x 13) f μ os) (y : Nat → BitVec 64) (ν : Mem) (os' : OS)
    (hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9])) (hy2 : y 2 = x 2 + 18446744073709551584#64)
    (hy9 : y 9 = x 13)
    (hra : ν.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1))
    (hs0 : ν.load (x 2 + 18446744073709551584#64 + 16#64) 8 = some (x 8))
    (hs1 : ν.load (x 2 + 18446744073709551584#64 + 8#64) 8 = some (x 9))
    (hF : Frame μ ν (ioFoot 128 (x 2) (x 13))) (hK : KeepPerm μ ν) (htext : textSegment.loaded ν)
    (hpos : PosOk ν (x 13)) (hfs : os'.fs = os.fs) (hfds : os'.fds = os.fds) :
    Wp n ⟨&fwrite+0x40#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD.keep hK
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  wp_step <;> try simp only [hy9]
  rotate_left
  · rw_pre hD'
  wp_step
  pc_cases
  · wps hD'; wps hD'; wps hD'; wp_step; wp_step
    rw [hy2]; simp only [hra, hs0, hs1, Option.getD_some]
    wp_step
    refine k _ _ _ ?_ hF hK htext hpos hfs hfds
    refine clobbers_restore' (B := [1, 2, 8, 9]) ?_ ?_
    · clob hy
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> reg_simp <;> first | with_reducible rfl | bv_omega
  · wps hD'; wp_step; wps hD'; wps hD'; wp_step
    rw [hy2]; simp only [hra, hs0, hs1, Option.getD_some]
    wp_step
    refine k _ _ _ ?_ hF hK htext hpos hfs hfds
    refine clobbers_restore' (B := [1, 2, 8, 9]) ?_ ?_
    · clob hy
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> reg_simp <;> first | with_reducible rfl | bv_omega


set_option maxHeartbeats 1000000 in
/-- `fwrite`'s early exit at `&fwrite+0x64` (empty or overflowing request). -/
theorem fwrite_early (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 128 (x 2)) (hf : FilePtr (x 13))
    (hpos : PosOk μ (x 13))
    (k : IoK 128 n x (x 13) f μ os) (y : Nat → BitVec 64) (ν : Mem)
    (hy : Clobbers x y (callerSaved ++ [1, 2, 8])) (hy2 : y 2 = x 2 + 18446744073709551584#64)
    (hra : ν.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1))
    (hs0 : ν.load (x 2 + 18446744073709551584#64 + 16#64) 8 = some (x 8))
    (hF : Frame μ ν (ioFoot 128 (x 2) (x 13))) (hK : KeepPerm μ ν) (htext : textSegment.loaded ν)
    (hpos' : ν.load (x 13 + 16#64) 8 = μ.load (x 13 + 16#64) 8) :
    Wp n ⟨&fwrite+0x64#64, y, f, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD.keep hK
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  wps hD'; wps hD'; wp_step; wp_step
  rw [hy2]; simp only [hra, hs0, Option.getD_some]
  wp_step
  obtain ⟨pos, hp, hp4⟩ := hpos
  refine k _ _ _ ?_ hF hK htext ⟨pos, hpos'.trans hp, hp4⟩ rfl rfl
  refine clobbers_restore' (B := [1, 2, 8]) (by clob hy) ?_
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> reg_simp <;> first | with_reducible rfl | bv_omega

set_option maxHeartbeats 4000000 in
/-- `fwrite(p, size, n, f)`: appends `p[0..size*n)` to `f` and runs `end_call`. -/
theorem fwrite_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 128 (x 2)) (hf : FilePtr (x 13)) (hpos : PosOk μ (x 13)) (hout : FileOut μ os (x 13))
    (hp : DataRange (x 10) ((x 11).toNat * (x 12).toNat))
    (hrd : μ.readable (x 10) ((x 11).toNat * (x 12).toNat))
    (k : IoK 128 n x (x 13) f μ os) :
    Wp n ⟨fwriteAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD
  unfold dataLo dataLen at hD'
  unfold fwriteAddr
  wp_step
  pc_cases
  · wp_step; wp_step
    exact k _ μ os (by clob (fun _ _ => rfl)) (Frame.refl _ _) (KeepPerm.refl _) htext hpos rfl rfl
  wp_step; wps hD'; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by
    simp only [μ1]; exact (keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)
  have hF1 : Frame μ μ1 (ioFoot 128 (x 2) (x 13)) := by
    refine Frame.mono (S := InR (x 2 - 32) 32) ?_ fun a h => .inl (by unfold InR at *; bv_omega)
    stack_frame
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun _ => ioFoot_text hsp hf
  have l1 : μ1.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have l2 : μ1.load (x 2 + 18446744073709551584#64 + 16#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
  have lp : μ1.load (x 13 + 16#64) 8 = μ.load (x 13 + 16#64) 8 := by simp only [μ1]; mem_simp hD'
  wp_step; wp_step
  pc_cases
  · exact fwrite_early n x f μ os hx0 hD hsp hf hpos k _ μ1 (by clob (fun _ _ => rfl)) (by reg_simp)
      l1 l2 hF1 hK1 ht1 lp
  wp_step; wp_step
  pc_cases
  · exact fwrite_early n x f μ os hx0 hD hsp hf hpos k _ μ1 (by clob (fun _ _ => rfl)) (by reg_simp)
      l1 l2 hF1 hK1 ht1 lp
  have hlt := hp.lt
  have hmul : (x 11 * x 12).toNat = (x 11).toNat * (x 12).toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  wp_step; wp_step; wp_step; wps hD'; wp_step
  mem_let μ2
  have hK2 : KeepPerm μ μ2 := hK1.trans (keepPerm_store _ _ _ _)
  have hF2 : Frame μ μ2 (ioFoot 128 (x 2) (x 13)) := hF1.trans (frame_store _ _ _ fun a h => .inl (by
    simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega))
  have ht2 : textSegment.loaded μ2 := Frame.text htext hF2 fun _ => ioFoot_text hsp hf
  have hD2 := hD.keep hK2
  have hD2' := hD2; unfold dataLo dataLen at hD2'
  have m1 : μ2.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1) := by simp only [μ2]; mem_simp hD'
  have m2 : μ2.load (x 2 + 18446744073709551584#64 + 16#64) 8 = some (x 8) := by simp only [μ2]; mem_simp hD'
  have m3 : μ2.load (x 2 + 18446744073709551584#64 + 8#64) 8 = some (x 9) := by simp only [μ2]; mem_simp hD'
  obtain ⟨pos, hpos, hp4⟩ := hpos
  have hpos2 : μ2.load (x 13 + 16#64) 8 = some pos := by simp only [μ2]; mem_simp hD'; exact hpos
  have hout2 : FileOut μ2 os (x 13) := hout.frame hF2
    (fun i hi h => by unfold ioFoot InR at h; rcases h with h | h <;> bv_omega) rfl
  wp_step
  refine stdio_write_spec n _ f μ2 os (by reg_eq hx0) hD2 ht2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; exact hf
  · reg_simp; exact ⟨pos, hpos2, hp4⟩
  · reg_simp; exact hout2
  · reg_simp; rw [hmul]; exact hp
  · reg_simp; rw [hmul]; exact hK2.can hrd
  intro x2 μ3 os3 hc hF3 hK3 ht3 hpos3 hfs3 hfds3
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  reg_simp at hF3 hpos3
  have hF3' : Frame μ2 μ3 (ioFoot 128 (x 2) (x 13)) := hF3.mono fun a h => by
    unfold writeFoot ioFoot InR at *; rcases h with h | h
    · left; bv_omega
    · right; bv_omega
  have hD3 := hD2'.keep hK3
  have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ2.load a m = some v →
      (∀ i < m, ¬ writeFoot (x 2 + 18446744073709551584#64) (x 13) (a + BitVec.ofNat 64 i)) →
      μ3.load a m = some v := fun h h' => hF3.load h h'
  have n1 := fr m1 fun i hi h => by unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
  have n2 := fr m2 fun i hi h => by unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
  have n3 := fr m3 fun i hi h => by unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
  have hout3 : FileOut μ3 os3 (x 13) := hout2.frame hF3
    (fun i hi h => by unfold writeFoot InR at h; rcases h with h | h <;> bv_omega) hfds3
  have hF23 := hF2.trans hF3'
  have hK23 := hK2.trans hK3
  wp_step
  rotate_left
  · rw_pre hD3
  wp_step
  pc_cases
  · wp_step; wp_step
    obtain ⟨pos3, hp3, hp34⟩ := hpos3
    refine flush_buf_spec n _ f μ3 os3 (by reg_eq hx0) (hD.keep hK23) ht3 ?_ ?_ ?_ ?_
    · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
    · reg_simp; exact hf
    · reg_simp; obtain ⟨w, s, hw, hs⟩ := hout3; exact ⟨pos3, hp3, hp34, fun _ => ⟨w, s, hw, hs⟩⟩
    intro x4 μ4 os4 hc4 hF4 hK4 ht4 hpos4 hfs4 hfds4
    rw [clobbers_eq hc4 (by decide)]; simp only [callerSaved, List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    reg_simp at hF4 hpos4
    have hF4' : Frame μ3 μ4 (ioFoot 128 (x 2) (x 13)) := hF4.mono fun a h => by
      unfold flushFoot ioFoot InR at *; rcases h with h | h
      · left; bv_omega
      · right; bv_omega
    have fr4 : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ3.load a m = some v →
        (∀ i < m, ¬ flushFoot (x 2 + 18446744073709551584#64) (x 13) (a + BitVec.ofNat 64 i)) →
        μ4.load a m = some v := fun h h' => hF4.load h h'
    wp_step
    exact fwrite_tail n x f μ os hx0 hD hsp hf k _ μ4 os4 (by clob (fun _ _ => rfl)) (by reg_simp)
      (by reg_simp) (fr4 n1 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega)
      (fr4 n2 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega)
      (fr4 n3 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega)
      (hF23.trans hF4') (hK23.trans hK4) ht4 ⟨0, hpos4, by decide⟩
      (hfs4.trans hfs3) (hfds4.trans hfds3)
  · exact fwrite_tail n x f μ os hx0 hD hsp hf k _ μ3 os3 (by clob (fun _ _ => rfl)) (by reg_simp)
      (by reg_simp) n1 n2 n3 hF23 hK23 ht3 hpos3 hfs3 hfds3


def fflushAddr : Addr := &fflush#64
def stdoutAddr : Addr := &stdout#64
def stderrAddr : Addr := &stderr#64

set_option maxHeartbeats 4000000 in
/-- `fflush(f)` for a stream `f`. -/
theorem fflush_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 64 (x 2)) (hf : FilePtr (x 10)) (hok : FileOk μ os (x 10))
    (k : IoK 64 n x (x 10) f μ os) :
    Wp n ⟨fflushAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD
  unfold dataLo dataLen at hD'
  have hx10 : x 10 ≠ 0 := fun h => by rw [h] at hf'; simp at hf'
  unfold fflushAddr
  wp_step; wps hD'; wp_step
  pc_cases
  · exfalso; (try reg_simp at hpc); exact hx10 hpc
  wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by
    simp only [μ1]; exact (keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)
  have hF1 : Frame μ μ1 (ioFoot 64 (x 2) (x 10)) := by
    refine Frame.mono (S := InR (x 2 - 16) 16) ?_ fun a h => .inl (by unfold InR at *; bv_omega)
    stack_frame
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun _ => ioFoot_text hsp hf
  have l1 : μ1.load (x 2 + 18446744073709551600#64 + 8#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have l2 : μ1.load (x 2 + 18446744073709551600#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
  obtain ⟨pos, hpos, hp4, hpo⟩ := hok
  have hok1 : FileOk μ1 os (x 10) := ⟨pos, by simp only [μ1]; mem_simp hD'; exact hpos, hp4,
    fun h => let ⟨w, s, hw, hs⟩ := hpo h; ⟨w, s, by simp only [μ1]; mem_simp hD'; exact hw, hs⟩⟩
  wp_step; wp_step
  refine flush_buf_spec n _ f μ1 os (by reg_eq hx0) (hD.keep hK1) ht1 ?_ ?_ ?_ ?_
  · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; exact hf
  · reg_simp; exact hok1
  intro x2 μ2 os2 hc hF2 hK2 ht2 hpos2 hfs2 hfds2
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  reg_simp at hF2 hpos2
  have hF2' : Frame μ1 μ2 (ioFoot 64 (x 2) (x 10)) := hF2.mono fun a h => by
    unfold flushFoot ioFoot InR at *; rcases h with h | h
    · left; bv_omega
    · right; bv_omega
  have hD2 := (hD.keep hK1).keep hK2
  unfold dataLo dataLen at hD2
  have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ1.load a m = some v →
      (∀ i < m, ¬ flushFoot (x 2 + 18446744073709551600#64) (x 10) (a + BitVec.ofNat 64 i)) →
      μ2.load a m = some v := fun h h' => hF2.load h h'
  have m1 := fr l1 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  have m2 := fr l2 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  wp_step
  rotate_left
  · rw_pre hD2
  wps hD2; wps hD2
  simp only [m1, m2, Option.getD_some]
  wp_step; wp_step; wp_step; wp_step
  refine k _ _ _ ?_ (hF1.trans hF2') (hK1.trans hK2) ht2 ⟨0, hpos2, by decide⟩ hfs2 hfds2
  refine clobbers_restore' (B := [1, 2, 8]) (by clob (fun _ _ => rfl)) ?_
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> reg_simp <;> first | with_reducible rfl | bv_omega


/-- What `fflush(NULL)` writes: its stack, and `err`/`pos` of `stdout` and `stderr`. -/
def flushAllFoot (sp po pe a : Addr) : Prop :=
  InR (sp - 64) 64 a ∨ InR (po + 12#64) 12 a ∨ InR (pe + 12#64) 12 a

/-- The continuation of `fflush(NULL)`: both standard streams are empty afterwards. -/
def FlushAllK (n : Nat) (x f : Nat → BitVec 64) (po pe : Addr) (μ : Mem) (os : OS) : Prop :=
  ∀ x' μ' os', Clobbers x x' callerSaved → Frame μ μ' (flushAllFoot (x 2) po pe) →
    KeepPerm μ μ' → textSegment.loaded μ' → μ'.load (po + 16#64) 8 = some 0 →
    μ'.load (pe + 16#64) 8 = some 0 →
    os'.fs = os.fs → os'.fds = os.fds → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩

/-- Two `FILE`s do not overlap. -/
def FileSep (p q : Addr) : Prop := p.toNat + 4120 ≤ q.toNat ∨ q.toNat + 4120 ≤ p.toNat

set_option maxHeartbeats 4000000 in
/-- `fflush(NULL)`: flushes `stdout` and `stderr`. -/
theorem fflush_null_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hx10 : x 10 = 0)
    (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : SpOk 64 (x 2))
    (po pe : Addr) (hpo : μ.load stdoutAddr 8 = some po) (hpe : μ.load stderrAddr 8 = some pe)
    (hfo : FilePtr po) (hfe : FilePtr pe) (hsep : FileSep po pe)
    (hoko : FileOk μ os po) (hoke : FileOk μ os pe)
    (k : FlushAllK n x f po pe μ os) :
    Wp n ⟨fflushAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hfo' := hfo; unfold FilePtr at hfo'
  have hfe' := hfe; unfold FilePtr at hfe'
  unfold FileSep at hsep
  have hD' := hD
  unfold dataLo dataLen at hD'
  have hgp' : x 3 = &vm_global_names+0x738#64 := hgp
  unfold fflushAddr
  wp_step; wps hD'; wp_step
  pc_cases
  all_goals try (exfalso; (try reg_simp at hpc); simp at hpc; done)
  mem_let μ1
  unfold stdoutAddr at hpo; unfold stderrAddr at hpe
  wp_step <;> try simp only [hgp']
  rotate_left
  · rw_pre hD'
  rw [show (1073867368#64 : Addr) + 18446744073709549672#64 = &stdout#64 from rfl]
  mem_simp hD'
  rw [hpo]; simp only [Option.getD_some]
  have hK1 : KeepPerm μ μ1 := by simp only [μ1]; exact keepPerm_store _ _ _ _
  have hF1 : Frame μ μ1 (flushAllFoot (x 2) po pe) := by
    refine Frame.mono (S := InR (x 2 - 16) 16) ?_ fun a h => .inl (by unfold InR at *; bv_omega)
    stack_frame
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun a h => by
    unfold flushAllFoot InR at h; rcases h with h | h | h <;> bv_omega
  have l1 : μ1.load (x 2 + 18446744073709551600#64 + 8#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have le1 : μ1.load &stderr#64 8 = some pe := by simp only [μ1]; mem_simp hD'; exact hpe
  have fo1 : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ.load a m = some v →
      (∀ i < m, ¬ InR (x 2 - 16) 16 (a + BitVec.ofNat 64 i)) → μ1.load a m = some v :=
    fun h h' => by
      have : Frame μ μ1 (InR (x 2 - 16) 16) := by stack_frame
      exact this.load h h'
  have hok1 : ∀ p, FilePtr p → FileOk μ os p → FileOk μ1 os p := fun p hp ⟨pos, hpos, hp4, hpo⟩ => by
    unfold FilePtr at hp
    exact ⟨pos, fo1 hpos fun i hi h => by unfold InR at h; bv_omega, hp4,
      fun h => let ⟨w, s, hw, hs⟩ := hpo h; ⟨w, s, fo1 hw fun i hi h => by unfold InR at h; bv_omega, hs⟩⟩
  wp_step
  refine flush_buf_spec n _ f μ1 os (by reg_eq hx0) (hD.keep hK1) ht1 ?_ ?_ ?_ ?_
  · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; exact hfo
  · reg_simp; exact hok1 po hfo hoko
  intro x2 μ2 os2 hc hF2 hK2 ht2 hpos2 hfs2 hfds2
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  reg_simp at hF2 hpos2
  have hD2 := (hD.keep hK1).keep hK2
  unfold dataLo dataLen at hD2
  have fr2 : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ1.load a m = some v →
      (∀ i < m, ¬ flushFoot (x 2 + 18446744073709551600#64) po (a + BitVec.ofNat 64 i)) →
      μ2.load a m = some v := fun h h' => hF2.load h h'
  have m1 := fr2 l1 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  have me2 := fr2 le1 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  have hok2 : FileOk μ2 os2 pe := by
    obtain ⟨pos, hpos, hp4, hpo⟩ := hok1 pe hfe hoke
    exact ⟨pos, fr2 hpos fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega, hp4,
      fun h => let ⟨w, s, hw, hs⟩ := hpo h
        ⟨w, s, fr2 hw fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega,
          by rw [hfds2]; exact hs⟩⟩
  wp_step <;> try simp only [hgp']
  rotate_left
  · rw_pre hD2
  rw [show (1073867368#64 : Addr) + 18446744073709549664#64 = &stderr#64 from rfl, me2]
  simp only [Option.getD_some]
  wp_step
  refine flush_buf_spec n _ f μ2 os2 (by reg_eq hx0) ((hD.keep hK1).keep hK2) ht2 ?_ ?_ ?_ ?_
  · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; exact hfe
  · reg_simp; exact hok2
  intro x3 μ3 os3 hc3 hF3 hK3 ht3 hpos3 hfs3 hfds3
  rw [clobbers_eq hc3 (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  reg_simp at hF3 hpos3
  have hD3 := hD2.keep hK3
  have fr3 : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ2.load a m = some v →
      (∀ i < m, ¬ flushFoot (x 2 + 18446744073709551600#64) pe (a + BitVec.ofNat 64 i)) →
      μ3.load a m = some v := fun h h' => hF3.load h h'
  have n1 := fr3 m1 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  have npo := fr3 hpos2 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  wps hD3
  simp only [n1, Option.getD_some]
  wp_step; wp_step; wp_step
  have hF2' : Frame μ1 μ2 (flushAllFoot (x 2) po pe) := hF2.mono fun a h => by
    unfold flushFoot flushAllFoot InR at *; rcases h with h | h
    · left; bv_omega
    · right; left; bv_omega
  have hF3' : Frame μ2 μ3 (flushAllFoot (x 2) po pe) := hF3.mono fun a h => by
    unfold flushFoot flushAllFoot InR at *; rcases h with h | h
    · left; bv_omega
    · right; right; bv_omega
  refine k _ _ _ ?_ (hF1.trans (hF2'.trans hF3')) (hK1.trans (hK2.trans hK3)) ht3 npo hpos3
    (hfs3.trans hfs2) (hfds3.trans hfds2)
  refine clobbers_restore' (B := [1, 2]) (by clob (fun _ _ => rfl)) ?_
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> reg_simp <;> first | with_reducible rfl | bv_omega

/-! ## `exit` and `abort` -/

/-- `stdout` and `stderr` point to valid, disjoint streams. -/
def StdStreams (μ : Mem) (os : OS) : Prop :=
  ∃ po pe, μ.load stdoutAddr 8 = some po ∧ μ.load stderrAddr 8 = some pe ∧
    FilePtr po ∧ FilePtr pe ∧ FileSep po pe ∧ FileOk μ os po ∧ FileOk μ os pe

/-- Stack stores below `sp` keep `StdStreams`. -/
theorem StdStreams.frame {μ ν : Mem} {os : OS} {sp : Addr} {d : Nat} (h : StdStreams μ os)
    (hsp : SpOk d sp) (hF : Frame μ ν (InR (sp - BitVec.ofNat 64 d) d)) : StdStreams ν os := by
  obtain ⟨po, pe, hpo, hpe, hfo, hfe, hsep, ⟨p1, h1, h1', h1o⟩, ⟨p2, h2, h2', h2o⟩⟩ := h
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  have hfo' := hfo; have hfe' := hfe; unfold FilePtr at hfo' hfe'
  unfold stdoutAddr stderrAddr at *
  have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ.load a m = some v →
      &op_names ≤ a.toNat → a.toNat + m ≤ &stdin → ν.load a m = some v := fun h ha hb =>
    hF.load h fun i hi h' => by unfold InR at h'; bv_omega
  refine ⟨po, pe, fr hpo (by decide) (by decide), fr hpe (by decide) (by decide), hfo, hfe, hsep,
    ⟨p1, fr h1 (by bv_omega) (by bv_omega), h1', fun h => let ⟨w, s, hw, hs⟩ := h1o h
      ⟨w, s, fr hw (by bv_omega) (by bv_omega), hs⟩⟩,
    ⟨p2, fr h2 (by bv_omega) (by bv_omega), h2', fun h => let ⟨w, s, hw, hs⟩ := h2o h
      ⟨w, s, fr hw (by bv_omega) (by bv_omega), hs⟩⟩⟩

def libcExitAddr : Addr := &exit#64
def abortAddr : Addr := &abort#64

set_option maxHeartbeats 1000000 in
/-- `exit(status)`: flushes `stdout` and `stderr` and terminates. -/
theorem libc_exit_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 80 (x 2)) (hs : StdStreams μ os) :
    Wp n ⟨libcExitAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD
  unfold dataLo dataLen at hD'
  unfold libcExitAddr
  wp_step; wps hD'; wp_step; wp_step; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by
    simp only [μ1]; exact (keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)
  have hF1 : Frame μ μ1 (InR (x 2 - BitVec.ofNat 64 80) 80) := by
    refine Frame.mono (S := InR (x 2 - 16) 16) ?_ fun a h => by unfold InR at *; bv_omega
    stack_frame
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun a h => by unfold InR at h; bv_omega
  obtain ⟨po, pe, hpo, hpe, hfo, hfe, hsep, hoko, hoke⟩ := hs.frame hsp hF1
  wp_step
  refine fflush_null_spec n _ f μ1 os (by reg_eq hx0) (by reg_simp; exact hgp) (by reg_simp)
    (hD.keep hK1) ht1 ?_ po pe hpo hpe hfo hfe hsep hoko hoke ?_
  · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  intro x' μ' os' hc _ _ _ _ _ _ _
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step; wp_step
  exact exit_spec n _ f μ' os' (by reg_eq hx0)

set_option maxHeartbeats 1000000 in
/-- `abort()`: flushes `stdout` and `stderr` and terminates. -/
theorem abort_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 80 (x 2)) (hs : StdStreams μ os) :
    Wp n ⟨abortAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD
  unfold dataLo dataLen at hD'
  unfold abortAddr
  wp_step; wp_step; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by simp only [μ1]; exact keepPerm_store _ _ _ _
  have hF1 : Frame μ μ1 (InR (x 2 - BitVec.ofNat 64 80) 80) := by
    refine Frame.mono (S := InR (x 2 - 16) 16) ?_ fun a h => by unfold InR at *; bv_omega
    stack_frame
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun a h => by unfold InR at h; bv_omega
  obtain ⟨po, pe, hpo, hpe, hfo, hfe, hsep, hoko, hoke⟩ := hs.frame hsp hF1
  wp_step
  refine fflush_null_spec n _ f μ1 os (by reg_eq hx0) (by reg_simp; exact hgp) (by reg_simp)
    (hD.keep hK1) ht1 ?_ po pe hpo hpe hfo hfe hsep hoko hoke ?_
  · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  intro x' μ' os' hc _ _ _ _ _ _ _
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step; wp_step
  exact exit_spec n _ f μ' os' (by reg_eq hx0)

/-! ## File streams: ftell, fseek, fclose -/

theorem sysStep_lseek (a : Nat → BitVec 64) (μ : Mem) (os : OS) (o : SysOutcome) :
    sysStep 62#64 a μ os o ↔
      (∃ cs off, os.fds (a 0).toNat = some (.file cs off)) ∧
      ((∃ r, Sys.isErr r ∧ o = .ret r μ os) ∨ ∃ cs off, os.fds (a 0).toNat = some (.file cs off) ∧
        ∃ base : Int,
          ((a 2).toNat = Sys.SEEK_SET ∧ base = 0 ∨ (a 2).toNat = Sys.SEEK_CUR ∧ base = off ∨
           (a 2).toNat = Sys.SEEK_END ∧ base = cs.length) ∧
          0 ≤ base + (a 1).toInt ∧
          o = .ret (BitVec.ofInt 64 (base + (a 1).toInt)) μ
            { os with fds := Sys.updFd os.fds (a 0).toNat (some (.file cs (base + (a 1).toInt).toNat)) }) :=
  Iff.rfl

/-- `lseek` keeps memory and changes only the offset of its (regular file) descriptor. -/
theorem sysStep_lseek_ret {a : Nat → BitVec 64} {μ μ' : Mem} {os os' : OS} {r : BitVec 64}
    (h : sysStep 62#64 a μ os (.ret r μ' os')) :
    μ' = μ ∧ os'.fs = os.fs ∧ (∀ j, j ≠ (a 0).toNat → os'.fds j = os.fds j) ∧
      ∃ cs off, os'.fds (a 0).toNat = some (.file cs off) := by
  obtain ⟨⟨cs, off, hfd⟩, h⟩ := (sysStep_lseek _ _ _ _).1 h
  rcases h with ⟨r', -, he⟩ | ⟨cs', off', -, base, -, -, he⟩
  · cases he; exact ⟨rfl, rfl, fun _ _ => rfl, cs, off, hfd⟩
  · cases he
    exact ⟨rfl, rfl, fun j hj => by simp [Sys.updFd, hj], cs', _, by simp [Sys.updFd]; rfl⟩


/-- What a call on a read stream with `d` bytes of stack writes: its stack, `err`/`pos`
and `errno`. -/
def fileFoot (d : Nat) (sp fp a : Addr) : Prop :=
  InR (sp - BitVec.ofNat 64 d) d a ∨ InR (fp + 12#64) 12 a ∨ InR errnoAddr 4 a

/-- The continuation of a call on the read stream `fp` with descriptor `fd`: only `fd`'s
offset changes, and the stream stays an empty regular-file stream. -/
def FileK (d n : Nat) (x : Nat → BitVec 64) (fp : Addr) (fd : Nat) (f : Nat → BitVec 64)
    (μ : Mem) (os : OS) : Prop :=
  ∀ x' μ' os', Clobbers x x' callerSaved → Frame μ μ' (fileFoot d (x 2) fp) →
    KeepPerm μ μ' → textSegment.loaded μ' → μ'.load (fp + 16#64) 8 = some 0 →
    os'.fs = os.fs → (∀ j, j ≠ fd → os'.fds j = os.fds j) →
    (∃ cs off, os'.fds fd = some (.file cs off)) → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩

theorem fileFoot_text {d : Nat} {sp fp a : Addr} (hsp : SpOk d sp) (hf : FilePtr fp)
    (h : fileFoot d sp fp a) : &__rx_end ≤ a.toNat := by
  unfold SpOk at hsp; unfold FilePtr at hf
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  unfold fileFoot InR errnoAddr at h; rcases h with h | h | h <;> bv_omega

theorem errno_RW {μ : Mem} (hD : RW μ dataLo dataLen) : RW μ errnoAddr 4 :=
  hD.sub (by decide) (by decide)

/-- `sysRetMem` only writes `errno`. -/
theorem sysRetMem_frame (μ : Mem) (r : BitVec 64) (hD : RW μ dataLo dataLen) :
    Frame μ (sysRetMem μ r) (InR errnoAddr 4) ∧ KeepPerm μ (sysRetMem μ r) := by
  unfold sysRetMem
  split
  · exact ⟨frame_store _ _ _ fun a h => inRange_InR (by decide) h,
      keepPerm_store _ _ _ _⟩
  · exact ⟨Frame.refl _ _, KeepPerm.refl _⟩

def ftellAddr : Addr := &ftell#64

set_option maxHeartbeats 4000000 in
/-- `ftell(f)` on a regular-file stream. -/
theorem ftell_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 16 (x 2)) (hf : FilePtr (x 10)) (w : BitVec 32) (hw : μ.load (x 10) 4 = some w)
    (cs : List Byte) (off : Nat) (hfd : os.fds (w.signExtend 64).toNat = some (.file cs off))
    (hpos : μ.load (x 10 + 16#64) 8 = some 0)
    (k : FileK 16 n x (x 10) (w.signExtend 64).toNat f μ os) :
    Wp n ⟨ftellAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD
  unfold dataLo dataLen at hD'
  unfold ftellAddr
  wps hD'
  rw [hw]; simp only [Option.getD_some]
  wp_step; wps hD'; iterate 7 wp_step
  wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by
    simp only [μ1]; exact (keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)
  have hF1 : Frame μ μ1 (fileFoot 16 (x 2) (x 10)) := by
    refine Frame.mono (S := InR (x 2 - 16) 16) ?_ fun a h => .inl (by unfold InR at *; bv_omega)
    stack_frame
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun _ => fileFoot_text hsp hf
  have hD1 := hD.keep hK1
  have l1 : μ1.load (x 2 + 18446744073709551600#64 + 8#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have l2 : μ1.load (x 2 + 18446744073709551600#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
  have lp : μ1.load (x 10 + 16#64) 8 = some 0 := by simp only [μ1]; mem_simp hD'; exact hpos
  wp_step
  refine syscall_spec _ _ _ _ _ ?_ ?_ <;> reg_simp
  · exact ⟨_, (sysStep_lseek _ _ _ _).2 ⟨⟨cs, off, by simpa [args6] using hfd⟩,
      .inl ⟨-1, ⟨1, by decide, by decide, rfl⟩, rfl⟩⟩⟩
  intro r μ' os2 h
  obtain ⟨rfl, hfs2, hfds2, hfd2⟩ := sysStep_lseek_ret h
  simp only [args6] at hfds2 hfd2
  refine ⟨ht1, fun x' hc hx => ?_⟩
  rw [clobbers_eq hc (by decide)]; simp only [List.foldl]
  simp only [BitVec.reduceAnd, BitVec.reduceNot, hx]
  wp_step
  refine syscall_ret_spec n _ f μ1 os2 (by reg_eq hx0) (by reg_simp; exact hgp) (errno_RW hD1) ?_
  intro x2 hc2 hx2
  rw [clobbers_eq hc2 (by decide)]; simp only [List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  obtain ⟨hF2, hK2⟩ := sysRetMem_frame μ1 r hD1
  mem_let μ2
  have hF2' : Frame μ1 μ2 (fileFoot 16 (x 2) (x 10)) := hF2.mono fun _ h => .inr (.inr h)
  have ht2 : textSegment.loaded μ2 := Frame.text ht1 hF2' fun _ => fileFoot_text hsp hf
  have hD2 := hD1.keep hK2
  unfold dataLo dataLen at hD2
  have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ1.load a m = some v →
      (∀ i < m, ¬ InR errnoAddr 4 (a + BitVec.ofNat 64 i)) → μ2.load a m = some v :=
    fun h h' => hF2.load h h'
  have m1 := fr l1 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have m2 := fr l2 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have mp := fr lp fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have fin : ∀ z : Nat → BitVec 64, Clobbers x z (callerSaved ++ [1, 2, 8]) →
      z 2 = x 2 + 18446744073709551600#64 → Wp n ⟨&ftell+0x40#64, z, f, μ2, os2⟩ := by
    intro z hz hz2
    have hz0 : z 0 = 0 := (hz 0 (by decide)).trans hx0
    wps hD2; wps hD2
    rw [hz2]; simp only [m1, m2, Option.getD_some]
    wp_step; wp_step
    refine k _ _ _ ?_ (hF1.trans hF2') (hK1.trans hK2) ht2 mp hfs2 hfds2 hfd2
    refine clobbers_restore' (B := [1, 2, 8]) (by clob hz) ?_
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> reg_simp <;> first | with_reducible rfl | bv_omega
  wp_step
  pc_cases
  · wp_step; wp_step
    exact fin _ (by clob (fun _ _ => rfl)) (by reg_simp)
  · wp_step <;> try reg_simp
    rotate_left
    · rw_pre hD2
    wp_step
    exact fin _ (by clob (fun _ _ => rfl)) (by reg_simp)


def fseekAddr : Addr := &fseek#64

set_option maxHeartbeats 4000000 in
/-- `fseek(f, off, whence)` on a regular-file stream. -/
theorem fseek_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 80 (x 2)) (hf : FilePtr (x 10)) (w : BitVec 32) (hw : μ.load (x 10) 4 = some w)
    (cs : List Byte) (off : Nat) (hfd : os.fds (w.signExtend 64).toNat = some (.file cs off))
    (hpos : μ.load (x 10 + 16#64) 8 = some 0)
    (k : FileK 80 n x (x 10) (w.signExtend 64).toNat f μ os) :
    Wp n ⟨fseekAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD
  unfold dataLo dataLen at hD'
  unfold fseekAddr
  wp_step; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (fileFoot 80 (x 2) (x 10)) := by
    refine Frame.mono (S := InR (x 2 - 32) 32) ?_ fun a h => .inl (by unfold InR at *; bv_omega)
    stack_frame
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun _ => fileFoot_text hsp hf
  have l1 : μ1.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have l2 : μ1.load (x 2 + 18446744073709551584#64 + 16#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
  have l3 : μ1.load (x 2 + 18446744073709551584#64 + 8#64) 8 = some (x 9) := by simp only [μ1]; mem_simp hD'
  have l4 : μ1.load (x 2 + 18446744073709551584#64) 8 = some (x 18) := by simp only [μ1]; mem_simp hD'
  have hw1 : μ1.load (x 10) 4 = some w := by simp only [μ1]; mem_simp hD'; exact hw
  have hpos1 : μ1.load (x 10 + 16#64) 8 = some 0 := by simp only [μ1]; mem_simp hD'; exact hpos
  wp_step; wp_step; wp_step; wp_step
  refine flush_buf_spec n _ f μ1 os (by reg_eq hx0) (hD.keep hK1) ht1 ?_ ?_ ?_ ?_
  · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; exact hf
  · reg_simp; exact ⟨0, hpos1, by decide, fun h => absurd rfl h⟩
  intro x2 μ2 os2 hc hF2 hK2 ht2 hpos2 hfs2 hfds2
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  reg_simp at hF2 hpos2
  have hF2' : Frame μ1 μ2 (fileFoot 80 (x 2) (x 10)) := hF2.mono fun a h => by
    unfold flushFoot fileFoot InR at *; rcases h with h | h
    · left; bv_omega
    · right; left; bv_omega
  have hK12 := hK1.trans hK2
  have hD2 := hD.keep hK12
  have hD2' := hD2
  unfold dataLo dataLen at hD2'
  have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ1.load a m = some v →
      (∀ i < m, ¬ flushFoot (x 2 + 18446744073709551584#64) (x 10) (a + BitVec.ofNat 64 i)) →
      μ2.load a m = some v := fun h h' => hF2.load h h'
  have m1 := fr l1 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  have m2 := fr l2 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  have m3 := fr l3 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  have m4 := fr l4 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  have mw := fr hw1 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  rw [← hfds2] at hfd
  wps hD2'
  rw [mw]; simp only [Option.getD_some]
  iterate 7 wp_step
  refine syscall_spec _ _ _ _ _ ?_ ?_ <;> reg_simp
  · exact ⟨_, (sysStep_lseek _ _ _ _).2 ⟨⟨cs, off, by simpa [args6] using hfd⟩,
      .inl ⟨-1, ⟨1, by decide, by decide, rfl⟩, rfl⟩⟩⟩
  intro r μ' os3 h
  obtain ⟨hμ, hfs3, hfds3, hfd3⟩ := sysStep_lseek_ret h
  subst μ'
  simp only [args6] at hfds3 hfd3
  refine ⟨ht2, fun x' hc hx => ?_⟩
  rw [clobbers_eq hc (by decide)]; simp only [List.foldl]
  simp only [BitVec.reduceAnd, BitVec.reduceNot, hx]
  wp_step
  refine syscall_ret_spec n _ f μ2 os3 (by reg_eq hx0) (by reg_simp; exact hgp) (errno_RW hD2) ?_
  intro x3 hc3 hx3
  rw [clobbers_eq hc3 (by decide)]; simp only [List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  obtain ⟨hF3, hK3⟩ := sysRetMem_frame μ2 r hD2
  mem_let μ3
  have hF3' : Frame μ2 μ3 (fileFoot 80 (x 2) (x 10)) := hF3.mono fun _ h => .inr (.inr h)
  have ht3 : textSegment.loaded μ3 := Frame.text ht2 hF3' fun _ => fileFoot_text hsp hf
  have hD3 := hD2.keep hK3
  unfold dataLo dataLen at hD3
  have fr3 : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ2.load a m = some v →
      (∀ i < m, ¬ InR errnoAddr 4 (a + BitVec.ofNat 64 i)) → μ3.load a m = some v :=
    fun h h' => hF3.load h h'
  have n1 := fr3 m1 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have n2 := fr3 m2 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have n3 := fr3 m3 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have n4 := fr3 m4 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have np := fr3 hpos2 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  wps hD3; wps hD3; wp_step; wps hD3; wps hD3
  simp only [μ3] at n1 n2 n3 n4 np ht3 hF3'
  simp only [n1, n2, n3, n4, Option.getD_some]
  wp_step; wp_step; wp_step
  have hF := (hF1.trans hF2').trans hF3'
  have hK := hK12.trans hK3
  have hfs := hfs3.trans hfs2
  have hfds : ∀ j, j ≠ (w.signExtend 64).toNat → os3.fds j = os.fds j := fun j hj => (hfds3 j hj).trans (by rw [hfds2])
  refine k _ _ _ ?_ hF hK ht3 np hfs hfds hfd3
  refine clobbers_restore' (B := [1, 2, 8, 9, 18]) (by clob (fun _ _ => rfl)) ?_
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> reg_simp <;> first | with_reducible rfl | bv_omega


theorem sysStep_close_ret {a : Nat → BitVec 64} {μ μ' : Mem} {os os' : OS} {r : BitVec 64}
    (h : sysStep 57#64 a μ os (.ret r μ' os')) :
    μ' = μ ∧ os'.fs = os.fs ∧ (∀ j, j ≠ (a 0).toNat → os'.fds j = os.fds j) := by
  change (∃ r', Sys.isErr r' ∧ _ = SysOutcome.ret r' μ os) ∨ _ = SysOutcome.ret 0 μ _ at h
  rcases h with ⟨r', -, he⟩ | he
  · cases he; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · cases he; exact ⟨rfl, rfl, fun j hj => by simp [Sys.updFd, hj]⟩

/-- What `fclose` writes: its stack, the stream's `used`, `err`, `pos`, and `errno`. -/
def closeFoot (d : Nat) (sp fp a : Addr) : Prop :=
  InR (sp - BitVec.ofNat 64 d) d a ∨ InR (fp + 4#64) 20 a ∨ InR errnoAddr 4 a

theorem closeFoot_text {d : Nat} {sp fp a : Addr} (hsp : SpOk d sp) (hf : FilePtr fp)
    (h : closeFoot d sp fp a) : &__rx_end ≤ a.toNat := by
  unfold SpOk at hsp; unfold FilePtr at hf
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  unfold closeFoot InR errnoAddr at h; rcases h with h | h | h <;> bv_omega

def fcloseAddr : Addr := &fclose#64

set_option maxHeartbeats 4000000 in
/-- `fclose(f)`: flushes, closes the descriptor (only it may change), and frees the slot. -/
theorem fclose_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 64 (x 2)) (hf : FilePtr (x 10)) (hok : FileOk μ os (x 10))
    (w : BitVec 32) (hw : μ.load (x 10) 4 = some w)
    (k : ∀ x' μ' os', Clobbers x x' callerSaved → Frame μ μ' (closeFoot 64 (x 2) (x 10)) →
      KeepPerm μ μ' → textSegment.loaded μ' → μ'.load (x 10 + 16#64) 8 = some 0 →
      os'.fs = os.fs → (∀ j, j ≠ (w.signExtend 64).toNat → os'.fds j = os.fds j) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩) :
    Wp n ⟨fcloseAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD
  unfold dataLo dataLen at hD'
  unfold fcloseAddr
  wp_step; wps hD'; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (closeFoot 64 (x 2) (x 10)) := by
    refine Frame.mono (S := InR (x 2 - 16) 16) ?_ fun a h => .inl (by unfold InR at *; bv_omega)
    stack_frame
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun _ => closeFoot_text hsp hf
  have l1 : μ1.load (x 2 + 18446744073709551600#64 + 8#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have l2 : μ1.load (x 2 + 18446744073709551600#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
  have hw1 : μ1.load (x 10) 4 = some w := by simp only [μ1]; mem_simp hD'; exact hw
  obtain ⟨pos, hpos, hp4, hpo⟩ := hok
  have hok1 : FileOk μ1 os (x 10) := ⟨pos, by simp only [μ1]; mem_simp hD'; exact hpos, hp4,
    fun h => let ⟨w, s, hw, hs⟩ := hpo h; ⟨w, s, by simp only [μ1]; mem_simp hD'; exact hw, hs⟩⟩
  wp_step; wp_step
  refine flush_buf_spec n _ f μ1 os (by reg_eq hx0) (hD.keep hK1) ht1 ?_ ?_ ?_ ?_
  · reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; exact hf
  · reg_simp; exact hok1
  intro x2 μ2 os2 hc hF2 hK2 ht2 hpos2 hfs2 hfds2
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  reg_simp at hF2 hpos2
  have hF2' : Frame μ1 μ2 (closeFoot 64 (x 2) (x 10)) := hF2.mono fun a h => by
    unfold flushFoot closeFoot InR at *; rcases h with h | h
    · left; bv_omega
    · right; left; bv_omega
  have hK12 := hK1.trans hK2
  have hD2 := hD.keep hK12
  have hD2' := hD2
  unfold dataLo dataLen at hD2'
  have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ1.load a m = some v →
      (∀ i < m, ¬ flushFoot (x 2 + 18446744073709551600#64) (x 10) (a + BitVec.ofNat 64 i)) →
      μ2.load a m = some v := fun h h' => hF2.load h h'
  have m1 := fr l1 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  have m2 := fr l2 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  have mw := fr hw1 fun i hi h => by unfold flushFoot InR at h; rcases h with h | h <;> bv_omega
  wps hD2'
  rw [mw]; simp only [Option.getD_some]
  iterate 7 wp_step
  refine syscall_spec _ _ _ _ _ ⟨_, .inl ⟨-1, ⟨1, by decide, by decide, rfl⟩, rfl⟩⟩ ?_ <;> reg_simp
  intro r μ' os3 h
  obtain ⟨hμ, hfs3, hfds3⟩ := sysStep_close_ret h
  subst μ'
  simp only [args6] at hfds3
  refine ⟨ht2, fun x' hc hx => ?_⟩
  rw [clobbers_eq hc (by decide)]; simp only [List.foldl]
  simp only [BitVec.reduceAnd, BitVec.reduceNot, hx]
  wp_step
  refine syscall_ret_spec n _ f μ2 os3 (by reg_eq hx0) (by reg_simp; exact hgp) (errno_RW hD2) ?_
  intro x3 hc3 hx3
  rw [clobbers_eq hc3 (by decide)]; simp only [List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  obtain ⟨hF3, hK3⟩ := sysRetMem_frame μ2 r hD2
  mem_let μ3
  have hF3' : Frame μ2 μ3 (closeFoot 64 (x 2) (x 10)) := hF3.mono fun _ h => .inr (.inr h)
  have ht3 : textSegment.loaded μ3 := Frame.text ht2 hF3' fun _ => closeFoot_text hsp hf
  have hD3 := hD2.keep hK3
  have hD3' := hD3
  unfold dataLo dataLen at hD3'
  have fr3 : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ2.load a m = some v →
      (∀ i < m, ¬ InR errnoAddr 4 (a + BitVec.ofNat 64 i)) → μ3.load a m = some v :=
    fun h h' => hF3.load h h'
  have n1 := fr3 m1 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have n2 := fr3 m2 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have np := fr3 hpos2 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  simp only [μ3] at n1 n2 np ht3 hF3' hD3'
  have hF13 := (hF1.trans hF2').trans hF3'
  have hK13 := hK12.trans hK3
  have hfs := hfs3.trans hfs2
  have hfds : ∀ j, j ≠ (w.signExtend 64).toNat → os3.fds j = os.fds j :=
    fun j hj => (hfds3 j hj).trans (by rw [hfds2])
  -- the epilogue, from either side of the `used` store
  have fin : ∀ (z : Nat → BitVec 64) (ν : Mem), Clobbers x z (callerSaved ++ [1, 2, 8]) →
      z 2 = x 2 + 18446744073709551600#64 → Frame μ ν (closeFoot 64 (x 2) (x 10)) → KeepPerm μ ν →
      textSegment.loaded ν → ν.load (x 2 + 18446744073709551600#64 + 8#64) 8 = some (x 1) →
      ν.load (x 2 + 18446744073709551600#64) 8 = some (x 8) → ν.load (x 10 + 16#64) 8 = some 0 →
      Wp n ⟨&fclose+0x5c#64, z, f, ν, os3⟩ := by
    intro z ν hz hz2 hF hK ht h1 h2 hp
    have hν := hD.keep hK
    unfold dataLo dataLen at hν
    wps hν; wps hν
    rw [hz2]; simp only [h1, h2, Option.getD_some]
    wp_step; wp_step
    refine k _ _ _ ?_ hF hK ht hp hfs hfds
    refine clobbers_restore' (B := [1, 2, 8]) (by clob hz) ?_
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> reg_simp <;> first | with_reducible rfl | bv_omega
  have tail : ∀ (z : Nat → BitVec 64) (ν : Mem), Clobbers x z (callerSaved ++ [1, 2, 8]) →
      z 2 = x 2 + 18446744073709551600#64 → z 8 = x 10 → Frame μ ν (closeFoot 64 (x 2) (x 10)) →
      KeepPerm μ ν → textSegment.loaded ν → ν.load (x 2 + 18446744073709551600#64 + 8#64) 8 = some (x 1) →
      ν.load (x 2 + 18446744073709551600#64) 8 = some (x 8) → ν.load (x 10 + 16#64) 8 = some 0 →
      Wp n ⟨&fclose+0x4c#64, z, f, ν, os3⟩ := by
    intro z ν hz hz2 hz8 hF hK ht h1 h2 hp
    have hν := hD.keep hK
    unfold dataLo dataLen at hν
    have hz0 : z 0 = 0 := (hz 0 (by decide)).trans hx0
    wp_step
    pc_cases
    · wp_step; wp_step
      exact fin _ _ (by clob hz) (by reg_simp; exact hz2) hF hK ht h1 h2 hp
    · wp_step <;> try simp only [hz8]
      rotate_left
      · rw_pre hν
      wp_step; wp_step
      exact fin _ _ (by clob hz) (by reg_simp; exact hz2) hF hK ht h1 h2 hp
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact tail _ _ (by clob (fun _ _ => rfl)) (by reg_simp) (by reg_simp) hF13 hK13 ht3 n1 n2 np
  · wps hD3'
    mem_let μ4
    have hK4 : KeepPerm μ μ4 := hK13.trans (keepPerm_store _ _ _ _)
    have hF4 : Frame μ μ4 (closeFoot 64 (x 2) (x 10)) := hF13.trans
      (frame_store _ _ _ fun a h => by
        have := inRange_InR (by bv_omega) h; unfold closeFoot InR at *; right; left; bv_omega)
    exact tail _ _ (by clob (fun _ _ => rfl)) (by reg_simp) (by reg_simp) hF4 hK4
      (Frame.text htext hF4 fun _ => closeFoot_text hsp hf)
      (by mem_simp hD3'; exact n1) (by mem_simp hD3'; exact n2)
      (by mem_simp hD3'; exact np)

/-! ## fread -/

theorem mulhu_eq_zero {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    BitVec.extractLsb' 64 64 (BitVec.setWidth 128 a * BitVec.setWidth 128 b) = 0 := by
  have ha := a.isLt; have hb := b.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide : 2^64 < 2^128)),
    Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide : 2^64 < 2^128)),
    Nat.mod_eq_of_lt (Nat.lt_trans h (by decide : 2^64 < 2^128)), Nat.shiftRight_eq_div_pow,
    ]
  rw [Nat.div_eq_of_lt h]; rfl

theorem sysStep_read (a : Nat → BitVec 64) (μ : Mem) (os : OS) (o : SysOutcome) :
    sysStep 63#64 a μ os o ↔
      (∃ f, os.fds (a 0).toNat = some f ∧ f ≠ .out 1 ∧ f ≠ .out 2) ∧ μ.writable (a 1) (a 2).toNat ∧
      ((∃ r, Sys.isErr r ∧ o = .ret r μ os) ∨
        (os.fds (a 0).toNat = some .input ∧ ∃ bs : List Byte, bs.length ≤ (a 2).toNat ∧
          o = .ret (BitVec.ofNat 64 bs.length) (μ.storeList (a 1) bs) os) ∨
        (∃ cs off, os.fds (a 0).toNat = some (.file cs off) ∧
          ∃ k, k ≤ (a 2).toNat ∧ k ≤ cs.length - off ∧ (0 < k ∨ (a 2).toNat = 0 ∨ cs.length ≤ off) ∧
            o = .ret (BitVec.ofNat 64 k) (μ.storeList (a 1) ((cs.drop off).take k))
              { os with fds := Sys.updFd os.fds (a 0).toNat (some (.file cs (off + k))) })) :=
  Iff.rfl

/-- A `read` from a regular file fails without effect or stores `bs`, at most `len` bytes,
and moves only that descriptor's offset. -/
theorem sysStep_read_file {a : Nat → BitVec 64} {μ μ' : Mem} {os os' : OS} {r : BitVec 64}
    {cs : List Byte} {off : Nat} (hfd : os.fds (a 0).toNat = some (.file cs off))
    (h : sysStep 63#64 a μ os (.ret r μ' os')) :
    (sysFailed r ∧ μ' = μ ∧ os' = os) ∨
      ∃ bs : List Byte, bs.length ≤ (a 2).toNat ∧ r = BitVec.ofNat 64 bs.length ∧
        μ' = μ.storeList (a 1) bs ∧ os'.fs = os.fs ∧
        (∀ j, j ≠ (a 0).toNat → os'.fds j = os.fds j) ∧
        ∃ cs off, os'.fds (a 0).toNat = some (.file cs off) := by
  rcases ((sysStep_read _ _ _ _).1 h).2.2 with ⟨r', hr, he⟩ | ⟨hin, -⟩ | ⟨cs', off', hfd', k, hk, hk2, -, he⟩
  · cases he; exact .inl ⟨(sysFailed_iff _).2 hr, rfl, rfl⟩
  · rw [hfd] at hin; cases hin
  · cases he
    refine .inr ⟨_, ?_, ?_, rfl, rfl, fun j hj => by simp [Sys.updFd, hj], cs', off' + k, by simp [Sys.updFd]⟩
    · simp only [List.length_take, List.length_drop]; omega
    · congr 1; simp only [List.length_take, List.length_drop]; omega

/-- What `fread` writes: its frame, the buffer, `err` and `errno`. -/
def readFoot (sp fp p : Addr) (len : Nat) (a : Addr) : Prop :=
  InR (sp - 64#64) 64 a ∨ InR p len a ∨ InR (fp + 12#64) 4 a ∨ InR errnoAddr 4 a

/-- The continuation of `fread(p, size, n, f)`. -/
def ReadK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (fd : Nat) : Prop :=
  ∀ x' μ' os', Clobbers x x' callerSaved →
    Frame μ μ' (readFoot (x 2) (x 13) (x 10) ((x 11).toNat * (x 12).toNat)) →
    KeepPerm μ μ' → textSegment.loaded μ' → os'.fs = os.fs → (∀ j, j ≠ fd → os'.fds j = os.fds j) →
    (∃ cs off, os'.fds fd = some (.file cs off)) → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩

/-- `fread`'s state at `&fread+0xa0`, the loop's exit, and (with `got < want`) at its head
`&fread+0x60`. -/
structure ReadInv (x : Nat → BitVec 64) (μ : Mem) (os : OS) (w32 : BitVec 32)
    (y : Nat → BitVec 64) (ν : Mem) (os' : OS) : Prop where
  hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9, 18, 19, 20, 21, 22])
  y2 : y 2 = x 2 + 18446744073709551552#64
  y18 : y 18 = x 13
  y19 : y 19 = x 10
  y20 : y 20 = x 11
  y21 : y 21 = 18446744073709551612#64
  y22 : y 22 = 1073741824#64
  ra : ν.load (x 2 + 18446744073709551552#64 + 56#64) 8 = some (x 1)
  s0 : ν.load (x 2 + 18446744073709551552#64 + 48#64) 8 = some (x 8)
  s1 : ν.load (x 2 + 18446744073709551552#64 + 40#64) 8 = some (x 9)
  s2 : ν.load (x 2 + 18446744073709551552#64 + 32#64) 8 = some (x 18)
  s3 : ν.load (x 2 + 18446744073709551552#64 + 24#64) 8 = some (x 19)
  s4 : ν.load (x 2 + 18446744073709551552#64 + 16#64) 8 = some (x 20)
  s5 : ν.load (x 2 + 18446744073709551552#64 + 8#64) 8 = some (x 21)
  s6 : ν.load (x 2 + 18446744073709551552#64) 8 = some (x 22)
  fd : ν.load (x 13) 4 = some w32
  F : Frame μ ν (readFoot (x 2) (x 13) (x 10) ((x 11).toNat * (x 12).toNat))
  K : KeepPerm μ ν
  text : textSegment.loaded ν
  fs : os'.fs = os.fs
  fds : ∀ j, j ≠ (w32.signExtend 64).toNat → os'.fds j = os.fds j
  file : ∃ cs off, os'.fds (w32.signExtend 64).toNat = some (.file cs off)

theorem fread_exit (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 64 (x 2)) (w32 : BitVec 32)
    (k : ReadK n x f μ os (w32.signExtend 64).toNat)
    (m : Nat) (hm : m ≤ n) (y : Nat → BitVec 64) (ν : Mem) (os' : OS) (I : ReadInv x μ os w32 y ν os') :
    Wp m ⟨&fread+0xa0#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD.keep I.K
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  have hy2 := I.y2
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wp_step; wps hD'
  rw [hy2]; simp only [I.ra, I.s0, I.s1, I.s2, I.s3, I.s4, I.s5, I.s6, Option.getD_some]
  wp_step; wp_step
  refine (k _ _ _ ?_ I.F I.K I.text I.fs I.fds I.file).mono hm
  refine clobbers_restore' (B := [1, 2, 8, 9, 18, 19, 20, 21, 22]) (by clob I.hy) ?_
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reg_simp <;>
    first | with_reducible rfl | (rw [I.y2]; bv_omega)


theorem readFoot_text {sp fp p a : Addr} {len : Nat} (hsp : SpOk 64 sp) (hf : FilePtr fp)
    (hp : &__rx_end ≤ p.toNat) (h : readFoot sp fp p len a) : &__rx_end ≤ a.toNat := by
  unfold SpOk at hsp; unfold FilePtr at hf
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  unfold readFoot InR errnoAddr at h; rcases h with h | h | h | h <;> bv_omega

theorem ReadInv.upd {x : Nat → BitVec 64} {μ : Mem} {os : OS} {w32 : BitVec 32}
    {y z : Nat → BitVec 64} {ν : Mem} {os' : OS} (I : ReadInv x μ os w32 y ν os')
    (hz : Clobbers y z (callerSaved ++ [1, 8, 9])) : ReadInv x μ os w32 z ν os' := by
  have e : ∀ j, j ∉ callerSaved ++ [1, 8, 9] → z j = y j := hz
  refine { I with hy := fun j hj => (e j fun h => hj ?_).trans (I.hy j hj),
                  y2 := (e 2 (by decide)).trans I.y2, y18 := (e 18 (by decide)).trans I.y18,
                  y19 := (e 19 (by decide)).trans I.y19, y20 := (e 20 (by decide)).trans I.y20,
                  y21 := (e 21 (by decide)).trans I.y21, y22 := (e 22 (by decide)).trans I.y22 }
  simp only [callerSaved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  omega

/-- Storing to `err` or `errno` keeps the invariant. -/
theorem ReadInv.store {x : Nat → BitVec 64} {μ : Mem} {os : OS} {w32 : BitVec 32}
    {y : Nat → BitVec 64} {ν : Mem} {os' : OS} (I : ReadInv x μ os w32 y ν os')
    (hsp : SpOk 64 (x 2)) (hf : FilePtr (x 13)) (a : Addr) (m : Nat) (v : BitVec (8 * m))
    (ha : ∀ b, inRange a m b = true → InR (x 13 + 12#64) 4 b ∨ InR errnoAddr 4 b) :
    ReadInv x μ os w32 y (ν.store a m v) os' := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hF : Frame ν (ν.store a m v) (fun b => InR (x 13 + 12#64) 4 b ∨ InR errnoAddr 4 b) :=
    frame_store _ _ _ ha
  have fr : ∀ {b : Addr} {n : Nat} {u : BitVec (8 * n)}, ν.load b n = some u →
      (∀ i < n, ¬ (InR (x 13 + 12#64) 4 (b + BitVec.ofNat 64 i) ∨ InR errnoAddr 4 (b + BitVec.ofNat 64 i))) →
      (ν.store a m v).load b n = some u := fun h h' => hF.load h h'
  exact { I with
    ra := fr I.ra fun i hi h => by unfold InR errnoAddr at h; rcases h with h | h <;> bv_omega
    s0 := fr I.s0 fun i hi h => by unfold InR errnoAddr at h; rcases h with h | h <;> bv_omega
    s1 := fr I.s1 fun i hi h => by unfold InR errnoAddr at h; rcases h with h | h <;> bv_omega
    s2 := fr I.s2 fun i hi h => by unfold InR errnoAddr at h; rcases h with h | h <;> bv_omega
    s3 := fr I.s3 fun i hi h => by unfold InR errnoAddr at h; rcases h with h | h <;> bv_omega
    s4 := fr I.s4 fun i hi h => by unfold InR errnoAddr at h; rcases h with h | h <;> bv_omega
    s5 := fr I.s5 fun i hi h => by unfold InR errnoAddr at h; rcases h with h | h <;> bv_omega
    s6 := fr I.s6 fun i hi h => by unfold InR errnoAddr at h; rcases h with h | h <;> bv_omega
    fd := fr I.fd fun i hi h => by unfold InR errnoAddr at h; rcases h with h | h <;> bv_omega
    F := I.F.trans (hF.mono fun b h => by
      rcases h with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h)))
    K := I.K.trans (keepPerm_store _ _ _ _)
    text := Frame.text I.text hF fun b h => by
      unfold InR errnoAddr at h; rcases h with h | h <;> bv_omega }

set_option maxHeartbeats 8000000 in
theorem fread_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (hsp : SpOk 64 (x 2))
    (hf : FilePtr (x 13)) (W : BitVec 64) (hW : W.toNat = (x 11).toNat * (x 12).toNat)
    (hB : RW μ (x 10) W.toNat) (htb : &__rx_end ≤ (x 10).toNat)
    (hds : (x 10).toNat + W.toNat ≤ (x 2).toNat - 64 ∨ (x 2).toNat ≤ (x 10).toNat)
    (hdf : (x 10).toNat + W.toNat ≤ (x 13).toNat ∨ (x 13).toNat + 16 ≤ (x 10).toNat)
    (w32 : BitVec 32) (k : ReadK n x f μ os (w32.signExtend 64).toNat) :
    ∀ m, m ≤ n → ∀ y ν os', ReadInv x μ os w32 y ν os' → y 9 = W → (y 8).toNat < W.toNat →
      Wp m ⟨&fread+0x60#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hBl := hB.1.lt
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro hm y ν os' I hy9 hy8
  cases m with
  | zero => exact Wp.zero _
  | succ m =>
  have hD' := hD.keep I.K
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  have hy18 := I.y18; have hy19 := I.y19; have hy22 := I.y22
  obtain ⟨cs, off, hfd⟩ := I.file
  have bye : ∀ z ν' os'', ReadInv x μ os w32 z ν' os'' → Wp m ⟨&fread+0x9c#64, z, f, ν', os''⟩ := by
    intro z ν' os'' J
    wp_step
    exact fread_exit n x f μ os hx0 hD hsp w32 k m (by omega) _ ν' os'' (J.upd (by clob (fun _ _ => rfl)))
  have back : ∀ z ν' os'', ReadInv x μ os w32 z ν' os'' → z 9 = W → (z 8).toNat ≤ W.toNat →
      Wp m ⟨&fread+0x98#64, z, f, ν', os''⟩ := by
    intro z ν' os'' J hz9 hz8
    wp_step
    pc_cases
    · exact ih m (by omega) (by omega) z ν' os'' J hz9 (by rw [hz9] at hpc; bv_omega)
    · exact bye z ν' os'' J
  wp_step_later
  iterate 5 wp_step
  -- the chunk
  have fetch : ∀ (c : BitVec 64) (z : Nat → BitVec 64), c.toNat ≤ 1073741824 →
      c.toNat ≤ W.toNat - (y 8).toNat → 0 < c.toNat → Clobbers y z [10, 12, 13, 14, 15, 16] →
      z 13 = c → z 12 = y 19 + y 8 → z 10 = 63#64 → z 14 = 0 → z 15 = 0 → z 16 = 0 →
      Wp m ⟨&fread+0x80#64, z, f, ν, os'⟩ := by
    intro c z hc1 hc2 hc0 hz hz13 hz12 hz10 hz14 hz15 hz16
    have hz0 : z 0 = 0 := (hz 0 (by decide)).trans hy0
    have hz18 : z 18 = x 13 := (hz 18 (by decide)).trans hy18
    wp_step <;> try simp only [hz18]
    rotate_left
    · rw_pre hD'
    rw [I.fd]; simp only [Option.getD_some]
    wp_step
    refine syscall_spec _ _ _ _ _ ?_ ?_ <;> reg_simp <;> simp only [hz10]
    · refine ⟨_, (sysStep_read _ _ _ _).2 ⟨⟨_, by simpa [args6] using hfd, by simp, by simp⟩, ?_,
        .inl ⟨-1, ⟨1, by decide, by decide, rfl⟩, rfl⟩⟩⟩
      simp only [args6, hz12, hz13, hy19]
      exact ((hB.keep I.K).sub (by bv_omega) (by bv_omega)).2.2
    intro r μ' os2 h
    have hfd' : os'.fds ((args6 (BitVec.signExtend 64 w32) (z 12) (z 13) (z 14) (z 15) (z 16)) 0).toNat =
        some (.file cs off) := by simpa [args6] using hfd
    have hz9 : z 9 = W := (hz 9 (by decide)).trans hy9
    have hz8 : z 8 = y 8 := hz 8 (by decide)
    have hz21 : z 21 = 18446744073709551612#64 := (hz 21 (by decide)).trans I.y21
    have hz20 : z 20 = x 11 := (hz 20 (by decide)).trans I.y20
    rcases sysStep_read_file hfd' h with ⟨hfl, hμ, hos⟩ | ⟨bs, hbs, hr, hμ, hfs2, hfds2, hfile2⟩
    · subst μ' os2
      refine ⟨I.text, fun x' hc hx => ?_⟩
      rw [clobbers_eq hc (by decide)]; simp only [List.foldl]
      simp only [BitVec.reduceAnd, BitVec.reduceNot, hx]
      have J : ReadInv x μ os w32 (updX (updX (updX (updX (updX (updX (updX (updX (updX z 11
          (BitVec.signExtend 64 w32)) 1 1073795016#64) 10 r) 11 (x' 11)) 12 (x' 12)) 13 (x' 13))
          14 (x' 14)) 15 (x' 15)) 17 (x' 17)) ν os' := I.upd (by clob (hz.mono (by decide)))
      wp_step
      pc_cases
      · exact back _ _ _ J (by reg_simp; exact hz9) (by reg_simp; (try rw [hz8]); (try rw [hz9]); omega)
      wp_step
      pc_cases
      · have hz3 : z 3 = &vm_global_names+0x738#64 := (hz 3 (by decide)).trans ((I.hy 3 (by decide)).trans hgp)
        have hz18 : z 18 = x 13 := (hz 18 (by decide)).trans hy18
        wp_step
        wp_step <;> try simp only [hz3]
        rotate_left
        · rw [show (1073867368#64 : Addr) + 18446744073709549752#64 = errnoAddr from rfl]
          exact (errno_RW (hD.keep I.K)).dataAddr (by decide) (by decide) (by decide)
        rw [show (1073867368#64 : Addr) + 18446744073709549752#64 = errnoAddr from rfl]
        have J1 := J.store hsp hf errnoAddr 4 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (0#32 - BitVec.extractLsb' 0 32 r)))
          fun b h => .inr (inRange_InR (by decide) h)
        have hD1 := hD.keep J1.K
        unfold dataLo dataLen at hD1
        wp_step; wp_step
        wp_step <;> try simp only [hz18]
        rotate_left
        · rw_pre hD1
        have J2 := J1.store hsp hf (x 13 + 12#64) 4 (BitVec.extractLsb' 0 32 1#64)
          fun b h => .inl (inRange_InR (by bv_omega) h)
        wp_step
        exact fread_exit n x f μ os hx0 hD hsp w32 k m (by omega) _ _ os' (J2.upd (by clob (fun _ _ => rfl)))
      · exfalso; (try reg_simp at hpc); unfold sysFailed at hfl; bv_decide
    · subst μ' r
      simp only [args6, hz12, hz13, hy19] at hbs hfds2 hfile2 ⊢
      have hbs' : (y 8).toNat + bs.length ≤ W.toNat := by omega
      have hF3 : Frame ν (ν.storeList (x 10 + y 8) bs) (InR (x 10) W.toNat) :=
        frame_storeList _ bs fun a h => by unfold InR; bv_omega
      have fr : ∀ {b : Addr} {n : Nat} {u : BitVec (8 * n)}, ν.load b n = some u →
          (∀ i < n, ¬ InR (x 10) W.toNat (b + BitVec.ofNat 64 i)) →
          (ν.storeList (x 10 + y 8) bs).load b n = some u := fun h h' => hF3.load h h'
      have J0 : ReadInv x μ os w32 z (ν.storeList (x 10 + y 8) bs) os2 := by
        have hJ := I.upd (z := z) (hz.mono (by decide))
        exact { hJ with
          ra := fr I.ra fun i hi h => by unfold InR at h; bv_omega
          s0 := fr I.s0 fun i hi h => by unfold InR at h; bv_omega
          s1 := fr I.s1 fun i hi h => by unfold InR at h; bv_omega
          s2 := fr I.s2 fun i hi h => by unfold InR at h; bv_omega
          s3 := fr I.s3 fun i hi h => by unfold InR at h; bv_omega
          s4 := fr I.s4 fun i hi h => by unfold InR at h; bv_omega
          s5 := fr I.s5 fun i hi h => by unfold InR at h; bv_omega
          s6 := fr I.s6 fun i hi h => by unfold InR at h; bv_omega
          fd := fr I.fd fun i hi h => by unfold InR at h; bv_omega
          F := I.F.trans (hF3.mono fun b h => .inr (.inl (by rw [← hW]; exact h)))
          K := I.K.trans (keepPerm_storeList _ _ _)
          text := Frame.text I.text hF3 fun b h => by unfold InR at h; bv_omega
          fs := hfs2.trans I.fs
          fds := fun j hj => (hfds2 j hj).trans (I.fds j hj)
          file := hfile2 }
      refine ⟨J0.text, fun x' hc hx => ?_⟩
      rw [clobbers_eq hc (by decide)]; simp only [List.foldl]
      simp only [BitVec.reduceAnd, BitVec.reduceNot, hx]
      have J : ReadInv x μ os w32 (updX (updX (updX (updX (updX (updX (updX (updX (updX z 11
          (BitVec.signExtend 64 w32)) 1 1073795016#64) 10 (BitVec.ofNat 64 bs.length)) 11 (x' 11))
          12 (x' 12)) 13 (x' 13)) 14 (x' 14)) 15 (x' 15)) 17 (x' 17)) (ν.storeList (x 10 + y 8) bs) os2 :=
        J0.upd (by clob (fun _ _ => rfl))
      have hl : bs.length < 2 ^ 64 := by omega
      have hv : BitVec.ofNat 64 bs.length ≤ 1073741824#64 := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]; simp; omega
      wp_step
      pc_cases
      · exfalso; (try reg_simp at hpc); (try rw [hz21] at hpc)
        generalize BitVec.ofNat 64 bs.length = v at hpc hv; bv_decide
      wp_step
      pc_cases
      · exfalso; (try reg_simp at hpc)
        generalize BitVec.ofNat 64 bs.length = v at hpc hv; bv_decide
      wp_step
      pc_cases
      · exact bye _ _ _ J
      wp_step
      exact back _ _ _ (J.upd (by clob (fun _ _ => rfl))) (by reg_simp; exact hz9)
        (by reg_simp; rw [hz8]; bv_omega)
  wp_step
  pc_cases
  · exact fetch (y 9 - y 8) _ (by bv_omega) (by bv_omega) (by bv_omega) (by clobbers) (by reg_simp) (by reg_simp)
      (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp)
  · wp_step
    exact fetch 1073741824#64 _ (by bv_omega) (by bv_omega) (by bv_omega) (by clobbers) (by reg_simp) (by reg_simp)
      (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp)


def freadAddr : Addr := &fread#64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- `fread(p, size, n, f)` on a regular-file stream, into a writable buffer of
`size * n` bytes that is disjoint from the stack frame and from `f`. -/
theorem fread_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 64 (x 2)) (hf : FilePtr (x 13))
    (hB : RW μ (x 10) ((x 11).toNat * (x 12).toNat)) (htb : &__rx_end ≤ (x 10).toNat)
    (hds : (x 10).toNat + (x 11).toNat * (x 12).toNat ≤ (x 2).toNat - 64 ∨ (x 2).toNat ≤ (x 10).toNat)
    (hdf : (x 10).toNat + (x 11).toNat * (x 12).toNat ≤ (x 13).toNat ∨ (x 13).toNat + 16 ≤ (x 10).toNat)
    (w32 : BitVec 32) (hw : μ.load (x 13) 4 = some w32) (cs : List Byte) (off : Nat)
    (hfd : os.fds (w32.signExtend 64).toNat = some (.file cs off))
    (k : ReadK n x f μ os (w32.signExtend 64).toNat) :
    Wp n ⟨freadAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hBl := hB.1.lt
  have hD' := hD
  unfold dataLo dataLen at hD'
  have stk : ∀ a, InR (x 2 - 64#64) 64 a → readFoot (x 2) (x 13) (x 10) ((x 11).toNat * (x 12).toNat) a :=
    fun a h => .inl h
  -- the early return at `&fread+0xb8`, with only `ra` and `s1` saved
  have early : ∀ (z : Nat → BitVec 64) (ν : Mem), Clobbers x z (callerSaved ++ [1, 2, 9]) →
      z 2 = x 2 + 18446744073709551552#64 → Frame μ ν (InR (x 2 - 64#64) 64) → KeepPerm μ ν →
      ν.load (x 2 + 18446744073709551552#64 + 56#64) 8 = some (x 1) →
      ν.load (x 2 + 18446744073709551552#64 + 40#64) 8 = some (x 9) →
      Wp n ⟨&fread+0xb8#64, z, f, ν, os⟩ := by
    intro z ν hz hz2 hF hK h1 h2
    have hν := hD.keep hK
    unfold dataLo dataLen at hν
    have hz0 : z 0 = 0 := (hz 0 (by decide)).trans hx0
    wps hν; wp_step; wps hν
    rw [hz2]; simp only [h1, h2, Option.getD_some]
    wp_step; wp_step
    refine k _ _ _ ?_ (hF.mono stk) hK (Frame.text htext hF fun a h => by unfold InR at h; bv_omega)
      rfl (fun _ _ => rfl) ⟨cs, off, hfd⟩
    refine clobbers_restore' (B := [1, 2, 9]) (by clob hz) ?_
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> reg_simp <;> first | with_reducible rfl | (rw [hz2]; bv_omega)
  unfold freadAddr
  wp_step; wps hD'; wps hD'; wp_step
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 64#64) 64) := by
    refine Frame.mono (S := InR (x 2 - 64) 64) ?_ fun a h => h
    stack_frame
  have l1 : μ1.load (x 2 + 18446744073709551552#64 + 56#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have l2 : μ1.load (x 2 + 18446744073709551552#64 + 40#64) 8 = some (x 9) := by simp only [μ1]; mem_simp hD'
  wp_step
  pc_cases
  · exact early _ _ (by clob (fun _ _ => rfl)) (by reg_simp) hF1 hK1 l1 l2
  wp_step
  pc_cases
  · exact early _ _ (by clob (fun _ _ => rfl)) (by reg_simp) hF1 hK1 l1 l2
  wp_step; wps hD'; wps hD'; wps hD'; wp_step; wp_step; wp_step; wp_step
  pc_cases
  rotate_left
  · exfalso; (try reg_simp at hpc); exact hpc (mulhu_eq_zero (by omega))
  mem_let μ2
  have hK2 : KeepPerm μ μ2 := by
    simp only [μ2]
    exact ((((keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)).trans (keepPerm_store _ _ _ _)).trans
      (keepPerm_store _ _ _ _)).trans (keepPerm_store _ _ _ _)
  have hF2 : Frame μ μ2 (InR (x 2 - 64#64) 64) := by
    simp only [μ2]
    refine ((((frame_store _ _ _ ?_).trans (frame_store _ _ _ ?_)).trans (frame_store _ _ _ ?_)).trans
      (frame_store _ _ _ ?_)).trans (frame_store _ _ _ ?_) <;>
    (intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega)
  have hD2 := hD.keep hK2
  unfold dataLo dataLen at hD2
  have hW : (x 12 * x 11).toNat = (x 11).toNat * (x 12).toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; omega), Nat.mul_comm]
  have m1 : μ2.load (x 2 + 18446744073709551552#64 + 56#64) 8 = some (x 1) := by simp only [μ2]; mem_simp hD'
  have m9 : μ2.load (x 2 + 18446744073709551552#64 + 40#64) 8 = some (x 9) := by simp only [μ2]; mem_simp hD'
  have m18 : μ2.load (x 2 + 18446744073709551552#64 + 32#64) 8 = some (x 18) := by simp only [μ2]; mem_simp hD'
  have m19 : μ2.load (x 2 + 18446744073709551552#64 + 24#64) 8 = some (x 19) := by simp only [μ2]; mem_simp hD'
  have m20 : μ2.load (x 2 + 18446744073709551552#64 + 16#64) 8 = some (x 20) := by simp only [μ2]; mem_simp hD'
  have hfd2 : μ2.load (x 13) 4 = some w32 := by simp only [μ2]; mem_simp hD'; exact hw
  wp_step; wp_step
  pc_cases
  · wps hD2; wps hD2; wps hD2
    simp only [μ2] at m18 m19 m20
    simp only [m18, m19, m20, Option.getD_some]
    wp_step
    refine early _ μ2 ?_ ?_ hF2 hK2 m1 m9
    · refine clobbers_restore' (B := [18, 19, 20]) (by clob (fun _ _ => rfl)) ?_
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> reg_simp
    · reg_simp
  wps hD'; wps hD'; wps hD'
  mem_let μ3
  have hK3 : KeepPerm μ μ3 := by
    simp only [μ3]
    repeat (first | refine KeepPerm.trans ?_ (keepPerm_store _ _ _ _) | exact KeepPerm.refl _)
  have hF3 : Frame μ μ3 (InR (x 2 - 64#64) 64) := by
    simp only [μ3]
    repeat (first | refine Frame.trans ?_ (frame_store _ _ _ ?_) | exact Frame.refl _ _)
    all_goals (intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega)
  wp_step; wp_step; wp_step
  have hWl : (x 12 * x 11).toNat ≠ 0 := by (try reg_simp at hpc); intro h; apply hpc; bv_omega
  refine fread_loop n x f μ os hx0 hgp hD hsp hf (x 12 * x 11) hW (by rw [hW]; exact hB) htb
    (by rw [hW]; exact hds) (by rw [hW]; exact hdf) w32 k n (Nat.le_refl _) _ μ3 os ?_ (by reg_simp)
    (by reg_simp; exact Nat.pos_of_ne_zero hWl)
  exact {
    hy := by clob (fun _ _ => rfl)
    y2 := by reg_simp
    y18 := by reg_simp
    y19 := by reg_simp
    y20 := by reg_simp
    y21 := by reg_simp; rfl
    y22 := by reg_simp
    ra := by simp only [μ3]; mem_simp hD'
    s0 := by simp only [μ3]; mem_simp hD'
    s1 := by simp only [μ3]; mem_simp hD'
    s2 := by simp only [μ3]; mem_simp hD'
    s3 := by simp only [μ3]; mem_simp hD'
    s4 := by simp only [μ3]; mem_simp hD'
    s5 := by simp only [μ3]; mem_simp hD'
    s6 := by simp only [μ3]; mem_simp hD'
    fd := by simp only [μ3]; mem_simp hD'; exact hw
    F := hF3.mono stk
    K := hK3
    text := Frame.text htext hF3 fun a h => by unfold InR at h; bv_omega
    fs := rfl
    fds := fun _ _ => rfl
    file := ⟨cs, off, hfd⟩ }

/-! ### `fopen`

`fopen` accepts the modes `"r"` and `"rb"` (string literals in `.rodata`), scans
`files[3..10]` for an unused slot and opens the path with `openat`, retrying on
`EINTR`. On success the slot holds the new descriptor and an empty buffer. -/


/-- A byte of `.rodata` (after the text words, at `&_etext`) in a memory where the
image is loaded. -/
theorem rodata_byte {μ : Mem} (hs : textSegment.loaded μ) (j : Nat) (hj : j < 18560) :
    μ (&_etext#64 + BitVec.ofNat 64 j) = some ⟨⟨true, false, true⟩, postText.getD j 0⟩ := by
  have hb := hs (57460 + j) (by show _ < 0x128f4; omega)
  have ha : (&__ehdr_start : Addr) + BitVec.ofNat 64 (57460 + j) = &_etext#64 + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    simp only [vaddr0_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hd : (preText ++ text.flatMap (fun t => wordBytes t.encode) ++ postText).getD (57460 + j) 0 =
      postText.getD j 0 := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by
      rw [List.length_append, preText_length, preTextLen_eq, length_flatMap_wordBytes, text_length,
        textLen_eq]; omega)]
    rw [List.length_append, preText_length, preTextLen_eq, length_flatMap_wordBytes, text_length,
        textLen_eq, show 57460 + j - (380 + 4 * 14270) = j by omega]
  rw [← ha, ← hd]; exact hb

/-- A C string in `.rodata`. -/
theorem rodata_cstring {μ : Mem} (hs : textSegment.loaded μ) (j : Nat) (s : List Byte)
    (hj : j + s.length + 1 ≤ 18560)
    (hd : ∀ i < s.length + 1, (s ++ [0])[i]? = some (postText.getD (j + i) 0)) (h0 : 0 ∉ s) :
    μ.cstring (&_etext#64 + BitVec.ofNat 64 j) s := by
  have hb : ∀ i < s.length + 1, μ (&_etext#64 + BitVec.ofNat 64 j + BitVec.ofNat 64 i) =
      some ⟨⟨true, false, true⟩, postText.getD (j + i) 0⟩ := by
    intro i hi
    rw [← rodata_byte hs (j + i) (by omega)]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨⟨by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
    fun i hi => ⟨_, hb i hi, rfl⟩⟩, loadList_of_bytes (by simp) fun i hi => ⟨_, hb i hi, hd i hi⟩, h0⟩

theorem cstring_r {μ : Mem} (hs : textSegment.loaded μ) : μ.cstring &"r"#64 [0x72] :=
  rodata_cstring hs 5036 _ (by decide) (by decide +kernel) (by decide)

theorem cstring_rb {μ : Mem} (hs : textSegment.loaded μ) : μ.cstring &"rb"#64 [0x72, 0x62] :=
  rodata_cstring hs 2740 _ (by decide) (by decide +kernel) (by decide)


theorem sysStep_openat (a : Nat → BitVec 64) (μ : Mem) (os : OS) (o : SysOutcome) :
    sysStep 56#64 a μ os o ↔
      a 0 = Sys.AT_FDCWD ∧ (a 2).toNat = Sys.O_RDONLY ∧ (∃ p, μ.cstring (a 1) p) ∧
      ((∃ r, Sys.isErr r ∧ o = .ret r μ os) ∨ ∃ p cs fd, μ.cstring (a 1) p ∧ os.fs p = some cs ∧
        os.fds fd = none ∧ fd < 2 ^ 31 ∧
        o = .ret (BitVec.ofNat 64 fd) μ { os with fds := Sys.updFd os.fds fd (some (.file cs 0)) }) :=
  Iff.rfl

/-- `openat` keeps memory and either fails or opens a fresh small descriptor. -/
theorem sysStep_openat_ret {a : Nat → BitVec 64} {μ μ' : Mem} {os os' : OS} {r : BitVec 64}
    (h : sysStep 56#64 a μ os (.ret r μ' os')) :
    μ' = μ ∧ ((os' = os ∧ Sys.isErr r) ∨ ∃ cs fd, os.fds fd = none ∧ fd < 2 ^ 31 ∧
      r = BitVec.ofNat 64 fd ∧ os' = { os with fds := Sys.updFd os.fds fd (some (.file cs 0)) }) := by
  obtain ⟨-, -, -, h⟩ := (sysStep_openat _ _ _ _).1 h
  rcases h with ⟨r', hr, he⟩ | ⟨p, cs, fd, -, -, hn, hlt, he⟩
  · cases he; exact ⟨rfl, .inl ⟨rfl, hr⟩⟩
  · cases he; exact ⟨rfl, .inr ⟨cs, fd, hn, hlt, rfl, rfl⟩⟩

theorem addiw_small : ∀ j < 8, BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.ofNat 64 (3 + j) + 1#64)) = BitVec.ofNat 64 (3 + (j + 1)) := by decide +kernel

/-- `fopen`'s search for a free slot among `files[3..10]`. -/
theorem fopen_scan (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (hD : RW μ dataLo dataLen)
    (y : Nat → BitVec 64) (hy0 : y 0 = 0) (hy12 : y 12 = 11#64) (hy13 : y 13 = 4120#64)
    (Kf : ∀ z i, Clobbers y z [9, 14, 15] → 3 ≤ i → i < 11 → z 9 = BitVec.ofNat 64 i →
      Wp n ⟨&fopen+0x78#64, z, f, μ, os⟩)
    (Kn : ∀ z, Clobbers y z [9, 14, 15] → Wp n ⟨&fopen+0x60#64, z, f, μ, os⟩) :
    ∀ k j, j + k = 7 → ∀ z, Clobbers y z [9, 14, 15] → z 9 = BitVec.ofNat 64 (3 + j) →
      (z 15).toNat = &files+0x304c + 4120 * j → Wp n ⟨&fopen+0x4c#64, z, f, μ, os⟩ := by
  have hD' := hD; unfold dataLo dataLen at hD'
  intro k
  induction k with
  | zero =>
    intro j hj z hz hz9 hz15
    have hz0 : z 0 = 0 := (hz 0 (by decide)).trans hy0
    have hz12 : z 12 = 11#64 := (hz 12 (by decide)).trans hy12
    have hz13 : z 13 = 4120#64 := (hz 13 (by decide)).trans hy13
    wps hD'
    wp_step; wp_step
    pc_cases
    · exact Kf _ (3 + j) (by clob hz) (by omega) (by omega) (by reg_simp; exact hz9)
    wp_step; wp_step
    pc_cases
    · exfalso; (try reg_simp at hpc); rw [hz9] at hpc; (try rw [hz12] at hpc); rw [addiw_small j (by omega)] at hpc
      subst hj; revert hpc; decide
    exact Kn _ (by clob hz)
  | succ k ih =>
    intro j hj z hz hz9 hz15
    have hz0 : z 0 = 0 := (hz 0 (by decide)).trans hy0
    have hz12 : z 12 = 11#64 := (hz 12 (by decide)).trans hy12
    have hz13 : z 13 = 4120#64 := (hz 13 (by decide)).trans hy13
    wps hD'
    wp_step; wp_step
    pc_cases
    · exact Kf _ (3 + j) (by clob hz) (by omega) (by omega) (by reg_simp; exact hz9)
    wp_step; wp_step
    pc_cases
    · refine ih (j + 1) (by omega) _ (by clob hz) ?_ ?_
      · reg_simp; rw [hz9]; exact addiw_small j (by omega)
      · reg_simp; (try rw [hz13]); simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hz15]; omega
    · exfalso; (try reg_simp at hpc); rw [hz9] at hpc; (try rw [hz12] at hpc); rw [addiw_small j (by omega)] at hpc; apply hpc
      intro h; have := congrArg BitVec.toNat h; simp at this; omega


/-- What `fopen` writes: its frame, `errno`, and the slots `files[3..10]`. -/
def openFoot (sp a : Addr) : Prop :=
  InR (sp - 48#64) 48 a ∨ InR errnoAddr 4 a ∨ InR &files+0x3048#64 32960 a

theorem openFoot_text {sp a : Addr} (hsp : SpOk 48 sp) (h : openFoot sp a) : &__rx_end ≤ a.toNat := by
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  unfold openFoot InR errnoAddr at h; rcases h with h | h | h <;> bv_omega

/-- `fopen`'s result `r`: `NULL` with no change, or a fresh slot among `files[3..10]` holding a
newly opened descriptor at offset 0, with nothing pending. -/
def OpenOk (μ : Mem) (os os' : OS) (r : Addr) : Prop :=
  (r = 0 ∧ os' = os) ∨
  (FilePtr r ∧ &files+0x3048 ≤ r.toNat ∧ ∃ (w : BitVec 32) (cs : List Byte), μ.load r 4 = some w ∧
    μ.load (r + 16#64) 8 = some 0 ∧ os.fds (w.signExtend 64).toNat = none ∧
    os' = { os with fds := Sys.updFd os.fds (w.signExtend 64).toNat (some (.file cs 0)) })

theorem signExtend_small (fd : Nat) (h : fd < 2 ^ 31) :
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 fd))).toNat = fd := by
  have hb : (BitVec.ofNat 64 fd).toNat = fd := by simp; omega
  generalize BitVec.ofNat 64 fd = b at hb
  subst hb
  have : b < 2147483648#64 := by bv_omega
  have e : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 b) = b := by bv_decide
  rw [e]

theorem slot_addr (i : Nat) (hi : i < 11) :
    (BitVec.ofNat 64 i * 4120#64 + 1073820000#64).toNat = 1073820000 + 4120 * i := by
  bv_omega

theorem slot_off {A : Addr} (hA2 : A.toNat + 4120 ≤ 1073865320) (off : Nat) (h : off ≤ 24) :
    (A + BitVec.ofNat 64 off).toNat = A.toNat + off := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem slot_access {μ : Mem} {A b : Addr} (h : RW μ &op_names#64 0x401dec0)
    (hA1 : 1073832360 ≤ A.toNat) (hA2 : A.toNat + 4120 ≤ 1073865320) (hA3 : A.toNat % 8 = 0)
    (off m : Nat) (hb : b = A + BitVec.ofNat 64 off) (hm : (m = 4 ∨ m = 8) ∧ off + m ≤ 24 ∧ off % m = 0) :
    DataAddr b m ∧ μ.readable b m ∧ μ.writable b m := by
  subst hb
  have hb : (A + BitVec.ofNat 64 off).toNat = A.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine RW.access h ?_ ?_ ⟨by omega, by omega⟩ ?_
  · rw [hb]; simp; omega
  · rw [hb]; simp; omega
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_umod, hb, BitVec.toNat_ofNat]
    rcases hm with ⟨rfl | rfl, -, h3⟩ <;> simp <;> omega

theorem slot_store_InR {A a b : Addr} {n : Nat} (hA1 : 1073832360 ≤ A.toNat)
    (hA2 : A.toNat + 4120 ≤ 1073865320) (hb : A.toNat ≤ b.toNat ∧ b.toNat + n ≤ A.toNat + 24) (h : inRange b n a) :
    InR &files+0x3048#64 32960 a := by
  have h' := inRange_InR (by omega) h; unfold InR at *
  simp only [BitVec.toNat_ofNat] at *; omega

def fopenAddr : Addr := &fopen#64

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem fopen_fail (n : Nat) (x f : Nat → BitVec 64) (μ μ2 : Mem) (os : OS) (i : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 48 (x 2)) (hi3 : 3 ≤ i) (hi11 : i < 11)
    (hK2 : KeepPerm μ μ2) (hF2 : Frame μ μ2 (openFoot (x 2))) (ht2 : textSegment.loaded μ2)
    (sp : List Byte) (hp2 : μ2.cstring (x 10) sp)
    (m1 : μ2.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1))
    (m2 : μ2.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8))
    (m3 : μ2.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18))
    (m4 : μ2.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9))
    (m5 : μ2.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19))
    (fin : ∀ (z : Nat → BitVec 64) (ν : Mem) (os' : OS), Clobbers x z (callerSaved ++ [1, 2, 8, 18]) →
      z 2 = x 2 + 18446744073709551568#64 → Frame μ ν (openFoot (x 2)) → KeepPerm μ ν →
      textSegment.loaded ν → ν.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1) →
      ν.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8) →
      ν.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18) →
      OpenOk ν os os' (z 10) → Wp n ⟨&fopen+0xe0#64, z, f, ν, os'⟩)
    (m : Nat) (hm : m ≤ n) (w : Nat → BitVec 64) (hw : Clobbers x w (callerSaved ++ [1, 2, 8, 18, 9, 19]))
    (hw2 : w 2 = x 2 + 18446744073709551568#64) (hw9 : w 9 = BitVec.ofNat 64 i)
    (r : BitVec 64) (hw10 : w 10 = r) (hf : sysFailed r) :
    Wp m ⟨&fopen+0xa4#64, w, f, μ2, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD
  unfold dataLo dataLen at hD'
  have hD2 := hD.keep hK2
  have hD2' := hD2; unfold dataLo dataLen at hD2'

  have hw0 : w 0 = 0 := (hw 0 (by decide)).trans hx0
  have hw3 : w 3 = gpAddr := (hw 3 (by decide)).trans hgp
  wp_step
  refine syscall_ret_spec m _ f μ2 os (by reg_eq hw0) (by reg_simp; exact hw3) (errno_RW hD2) ?_
  intro x3 hc3 hx3
  rw [clobbers_eq hc3 (by decide)]; simp only [List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot, hw10]
  (try reg_simp at hx3); simp only [hw10] at hx3; simp only [sysRetVal, if_pos hf] at hx3
  obtain ⟨hF3, hK3⟩ := sysRetMem_frame μ2 r hD2
  mem_let μ3
  have hK := hK2.trans hK3
  have hF := hF2.trans (hF3.mono fun _ h => .inr (.inl h))
  have ht3 : textSegment.loaded μ3 := Frame.text htext hF fun _ => openFoot_text hsp
  have hD3 := hD.keep hK
  unfold dataLo dataLen at hD3
  have fr : ∀ {a : Addr} {v : BitVec 64}, μ2.load a 8 = some v →
      (∀ i < 8, ¬ InR errnoAddr 4 (a + BitVec.ofNat 64 i)) → μ3.load a 8 = some v :=
    fun h h' => hF3.load h h'
  have n1 := fr m1 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have n2 := fr m2 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have n3 := fr m3 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have n4 := fr m4 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  have n5 := fr m5 fun i hi h => by unfold InR errnoAddr at h; bv_omega
  wp_step
  pc_cases
  · simp only [μ3] at n1 n2 n3 n4 n5 ht3 hF hK
    wps hD3; wps hD3
    rw [hw2]; simp only [n4, n5, Option.getD_some]
    wp_step; wp_step
    refine Wp.mono (by omega) (fin _ μ3 os ?_ (by reg_simp; exact hw2) hF hK ht3 n1 n2 n3
      (.inl ⟨by reg_simp, rfl⟩))
    refine clobbers_restore' (B := [9, 19]) (by clob hw) ?_
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> reg_simp
  · exfalso; apply hpc; (try reg_simp); rw [hx3]; decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem fopen_succ (n : Nat) (x f : Nat → BitVec 64) (μ μ2 : Mem) (os : OS) (i : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 48 (x 2)) (hi3 : 3 ≤ i) (hi11 : i < 11)
    (hK2 : KeepPerm μ μ2) (hF2 : Frame μ μ2 (openFoot (x 2))) (ht2 : textSegment.loaded μ2)
    (sp : List Byte) (hp2 : μ2.cstring (x 10) sp)
    (m1 : μ2.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1))
    (m2 : μ2.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8))
    (m3 : μ2.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18))
    (m4 : μ2.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9))
    (m5 : μ2.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19))
    (fin : ∀ (z : Nat → BitVec 64) (ν : Mem) (os' : OS), Clobbers x z (callerSaved ++ [1, 2, 8, 18]) →
      z 2 = x 2 + 18446744073709551568#64 → Frame μ ν (openFoot (x 2)) → KeepPerm μ ν →
      textSegment.loaded ν → ν.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1) →
      ν.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8) →
      ν.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18) →
      OpenOk ν os os' (z 10) → Wp n ⟨&fopen+0xe0#64, z, f, ν, os'⟩)
    (m : Nat) (hm : m ≤ n) (w : Nat → BitVec 64) (hw : Clobbers x w (callerSaved ++ [1, 2, 8, 18, 9, 19]))
    (hw2 : w 2 = x 2 + 18446744073709551568#64) (hw9 : w 9 = BitVec.ofNat 64 i)
    (cs : List Byte) (fd : Nat) (hn : os.fds fd = none) (hlt : fd < 2 ^ 31)
    (hw10 : w 10 = BitVec.ofNat 64 fd) (hw8 : w 8 = BitVec.ofNat 64 fd) :
    Wp m ⟨&fopen+0xa4#64, w, f, μ2, { os with fds := Sys.updFd os.fds fd (some (.file cs 0)) }⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD
  unfold dataLo dataLen at hD'
  have hD2 := hD.keep hK2
  have hD2' := hD2; unfold dataLo dataLen at hD2'

  have hfd : (BitVec.ofNat 64 fd).toNat = fd := by simp; omega
  have hnf : ¬ sysFailed (BitVec.ofNat 64 fd) := by unfold sysFailed; bv_omega
  have hw0 : w 0 = 0 := (hw 0 (by decide)).trans hx0
  have hw3 : w 3 = gpAddr := (hw 3 (by decide)).trans hgp
  wp_step
  refine syscall_ret_spec m _ f μ2 _ (by reg_eq hw0) (by reg_simp; exact hw3) (errno_RW hD2) ?_
  intro x3 hc3 hx3
  rw [clobbers_eq hc3 (by decide)]; simp only [List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot, hw10]
  (try reg_simp at hx3); simp only [hw10] at hx3; simp only [sysRetVal, if_neg hnf] at hx3
  simp only [sysRetMem, if_neg hnf]
  wp_step
  pc_cases
  · exfalso; rw [hx3] at hpc
    generalize BitVec.ofNat 64 fd = b at hpc hfd
    have : b < 2147483648#64 := by bv_omega
    bv_decide
  · wp_step; wp_step; wp_step; wp_step; wp_step
    wps hD2'; wps hD2'
    rw [hw2]; simp only [m4, m5, Option.getD_some]
    wp_step; wp_step
    simp only [hw9]
    have hA := slot_addr i hi11
    generalize BitVec.ofNat 64 i * 4120#64 + 1073820000#64 = A at hA ⊢
    have hA1 : 1073832360 ≤ A.toNat := by omega
    have hA2 : A.toNat + 4120 ≤ 1073865320 := by omega
    have hA3 : A.toNat % 8 = 0 := by omega
    clear hA hw9
    wp_step; rotate_left; exact slot_access (b := A) hD2' hA1 hA2 hA3 0 4 (by simp) (by decide)
    wp_step; rotate_left; exact slot_access (hD2'.keep (keepPerm_store _ _ _ _)) hA1 hA2 hA3 4 4 rfl (by decide)
    wp_step; rotate_left; exact slot_access (hD2'.keep ((keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _))) hA1 hA2 hA3 8 8 rfl (by decide)
    wp_step; rotate_left; exact slot_access (hD2'.keep (((keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)).trans (keepPerm_store _ _ _ _))) hA1 hA2 hA3 16 8 rfl (by decide)
    simp only [hw8]
    mem_let μ4
    have hK4 : KeepPerm μ μ4 := hK2.trans ((((keepPerm_store _ _ _ _).trans
      (keepPerm_store _ _ _ _)).trans (keepPerm_store _ _ _ _)).trans (keepPerm_store _ _ _ _))
    have hS4 : Frame μ2 μ4 (InR &files+0x3048#64 32960) := by
      refine (((frame_store _ _ _ ?_).trans (frame_store _ _ _ ?_)).trans
        (frame_store _ _ _ ?_)).trans (frame_store _ _ _ ?_) <;>
      · intro a h
        exact slot_store_InR hA1 hA2 (by first | exact ⟨Nat.le_refl _, by omega⟩ | (rw [slot_off hA2 _ (by decide)]; omega)) h
    have hF4 : Frame μ μ4 (openFoot (x 2)) := hF2.trans (hS4.mono fun _ h => .inr (.inr h))
    have ht4 : textSegment.loaded μ4 := Frame.text htext hF4 fun _ => openFoot_text hsp
    have fr : ∀ {a : Addr} {v : BitVec 64}, μ2.load a 8 = some v →
        (∀ i < 8, ¬ InR &files+0x3048#64 32960 (a + BitVec.ofNat 64 i)) → μ4.load a 8 = some v :=
      fun h h' => hS4.load h h'
    have e4 := slot_off hA2 4 (by decide)
    have e8 := slot_off hA2 8 (by decide)
    have e16 := slot_off hA2 16 (by decide)
    have hw4 : μ4.load A 4 = some (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 fd)) := by
      simp only [μ4]
      rw [Mem.load_store_disjoint _ (by omega) (by rw [e16]; omega) (by rw [e16]; omega),
        Mem.load_store_disjoint _ (by omega) (by rw [e8]; omega) (by rw [e8]; omega),
        Mem.load_store_disjoint _ (by omega) (by rw [e4]; omega) (by rw [e4]; omega)]
      exact load_store_eq _ rfl (slot_access (b := A) hD2' hA1 hA2 hA3 0 4 (by simp) (by decide)).2.1
    have hp4 : μ4.load (A + 16#64) 8 = some 0 := by
      simp only [μ4]
      exact load_store_eq _ rfl (slot_access (hD2'.keep (((keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)).trans (keepPerm_store _ _ _ _))) hA1 hA2 hA3 16 8 rfl (by decide)).2.1
    refine Wp.mono (by omega) (fin _ μ4 _ ?_ (by reg_simp; exact hw2) hF4 hK4 ht4
      (fr m1 fun i hi h => by unfold InR at h; bv_omega)
      (fr m2 fun i hi h => by unfold InR at h; bv_omega)
      (fr m3 fun i hi h => by unfold InR at h; bv_omega) ?_)
    · refine clobbers_restore' (B := [9, 19]) (by clob hw) ?_
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> reg_simp
    · reg_simp
      refine .inr ⟨⟨by omega, by omega, by omega⟩, by omega, _, cs, hw4, hp4, ?_, ?_⟩
      · rw [signExtend_small fd hlt]; exact hn
      · rw [signExtend_small fd hlt]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem fopen_loop (n : Nat) (x f : Nat → BitVec 64) (μ μ2 : Mem) (os : OS) (i : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 48 (x 2)) (hi3 : 3 ≤ i) (hi11 : i < 11)
    (hK2 : KeepPerm μ μ2) (hF2 : Frame μ μ2 (openFoot (x 2))) (ht2 : textSegment.loaded μ2)
    (sp : List Byte) (hp2 : μ2.cstring (x 10) sp)
    (m1 : μ2.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1))
    (m2 : μ2.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8))
    (m3 : μ2.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18))
    (m4 : μ2.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9))
    (m5 : μ2.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19))
    (fin : ∀ (z : Nat → BitVec 64) (ν : Mem) (os' : OS), Clobbers x z (callerSaved ++ [1, 2, 8, 18]) →
      z 2 = x 2 + 18446744073709551568#64 → Frame μ ν (openFoot (x 2)) → KeepPerm μ ν →
      textSegment.loaded ν → ν.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1) →
      ν.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8) →
      ν.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18) →
      OpenOk ν os os' (z 10) → Wp n ⟨&fopen+0xe0#64, z, f, ν, os'⟩) :
    ∀ m, m ≤ n → ∀ w : Nat → BitVec 64, Clobbers x w (callerSaved ++ [1, 2, 8, 18, 9, 19]) →
      w 2 = x 2 + 18446744073709551568#64 → w 18 = x 10 → w 19 = 18446744073709551612#64 →
      w 9 = BitVec.ofNat 64 i → Wp m ⟨&fopen+0x7c#64, w, f, μ2, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD
  unfold dataLo dataLen at hD'
  have hD2 := hD.keep hK2
  have hD2' := hD2; unfold dataLo dataLen at hD2'

  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro hm w hw hw2 hw18 hw19 hw9
  cases m with
  | zero => exact Wp.zero _
  | succ m =>
  have hw0 : w 0 = 0 := (hw 0 (by decide)).trans hx0
  have hw3 : w 3 = gpAddr := (hw 3 (by decide)).trans hgp
  wp_step_later
  iterate 7 wp_step
  refine syscall_spec _ _ _ _ _ ?_ ?_ <;> reg_simp
  · exact ⟨_, (sysStep_openat _ _ _ _).2 ⟨rfl, rfl, ⟨sp, by simpa [args6, hw18] using hp2⟩,
      .inl ⟨-1, ⟨1, by decide, by decide, rfl⟩, rfl⟩⟩⟩
  intro r μ' os2 h
  obtain ⟨hμ, hcase⟩ := sysStep_openat_ret h
  subst μ'
  refine ⟨ht2, fun x' hc hx => ?_⟩
  rw [clobbers_eq hc (by decide)]; simp only [List.foldl]
  simp only [BitVec.reduceAnd, BitVec.reduceNot, hx]
  wp_step; wp_step
  rcases hcase with ⟨hos, herr⟩ | ⟨cs, fd, hn, hlt, rfl, hos⟩
  · subst os2
    pc_cases
    · exact ih m (by omega) (by omega) _ (by clob hw) (by reg_simp; exact hw2)
        (by reg_simp; exact hw18) (by reg_simp; exact hw19) (by reg_simp; exact hw9)
    · exact fopen_fail n x f μ μ2 os i hx0 hgp hD htext hsp hi3 hi11 hK2 hF2 ht2 sp hp2 m1 m2 m3 m4 m5 fin m (by omega) _ (by clob hw)
        (by reg_simp; exact hw2) (by reg_simp; exact hw9) r (by reg_simp <;> (try simp only [hx])) ((sysFailed_iff r).2 herr)
  · subst os2
    pc_cases
    · exfalso; have hfd : (BitVec.ofNat 64 fd).toNat = fd := by simp; omega
      have := congrArg BitVec.toNat hpc; rw [hfd] at this; simp at this; omega
    · exact fopen_succ n x f μ μ2 os i hx0 hgp hD htext hsp hi3 hi11 hK2 hF2 ht2 sp hp2 m1 m2 m3 m4 m5 fin m (by omega) _ (by clob hw)
        (by reg_simp; exact hw2) (by reg_simp; exact hw9) cs fd hn hlt (by reg_simp <;> (try simp only [hx]))
        (by reg_simp <;> (try simp only [hx]))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
/-- `fopen(path, mode)`. -/
theorem fopen_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 48 (x 2))
    (sm : List Byte) (hm : μ.cstring (x 11) sm) (hrm : DataRange (x 11) (sm.length + 1))
    (hms : ∀ i < sm.length + 1, ¬ InR (x 2 - 48#64) 48 (x 11 + BitVec.ofNat 64 i))
    (sp : List Byte) (hp : μ.cstring (x 10) sp)
    (hps : ∀ i < sp.length + 1, ¬ InR (x 2 - 48#64) 48 (x 10 + BitVec.ofNat 64 i))
    (k : ∀ x' μ' os', Clobbers x x' callerSaved → Frame μ μ' (openFoot (x 2)) → KeepPerm μ μ' →
      textSegment.loaded μ' → OpenOk μ' os os' (x' 10) → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩) :
    Wp n ⟨fopenAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD
  unfold dataLo dataLen at hD'
  unfold fopenAddr
  wp_step; wps hD'; wp_step; wp_step; wps hD'; wp_step; wp_step; wp_step; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hS1 : Frame μ μ1 (InR (x 2 - 48#64) 48) := by stack_frame
  have hF1 : Frame μ μ1 (openFoot (x 2)) := hS1.mono fun _ h => .inl h
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun _ => openFoot_text hsp
  have hD1 := hD.keep hK1
  have l1 : μ1.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have l2 : μ1.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
  have l3 : μ1.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18) := by simp only [μ1]; mem_simp hD'
  have hm1 := hS1.cstring hm hms
  have hp1 := hS1.cstring hp hps
  have fin : ∀ (z : Nat → BitVec 64) (ν : Mem) (os' : OS), Clobbers x z (callerSaved ++ [1, 2, 8, 18]) →
      z 2 = x 2 + 18446744073709551568#64 → Frame μ ν (openFoot (x 2)) → KeepPerm μ ν →
      textSegment.loaded ν → ν.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1) →
      ν.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8) →
      ν.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18) →
      OpenOk ν os os' (z 10) → Wp n ⟨&fopen+0xe0#64, z, f, ν, os'⟩ := by
    intro z ν os' hz hz2 hF hK ht h1 h2 h3 hok
    have hν := hD.keep hK
    unfold dataLo dataLen at hν
    have hz0 : z 0 = 0 := (hz 0 (by decide)).trans hx0
    wps hν; wps hν; wps hν
    rw [hz2]; simp only [h1, h2, h3, Option.getD_some]
    wp_step; wp_step
    refine k _ _ _ ?_ hF hK ht (by reg_simp; exact hok)
    refine clobbers_restore' (B := [1, 2, 8, 18]) (by clob hz) ?_
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> reg_simp <;> first | with_reducible rfl | bv_omega
  have main : ∀ z, Clobbers x z (callerSaved ++ [1, 2, 8, 18]) → z 2 = x 2 + 18446744073709551568#64 →
      z 18 = x 10 → Wp n ⟨&fopen+0x2c#64, z, f, μ1, os⟩ := by
    intro z hz hz2 hz18
    have hz0 : z 0 = 0 := (hz 0 (by decide)).trans hx0
    have hD1' := hD1; unfold dataLo dataLen at hD1'
    wp_step; wp_step; wps hD'; wps hD'
    mem_let μ2
    have hK2 : KeepPerm μ μ2 := hK1.trans ((keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _))
    have hS2 : Frame μ μ2 (InR (x 2 - 48#64) 48) := hS1.trans ((frame_store _ _ _ ?_).trans (frame_store _ _ _ ?_))
    rotate_left
    · intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
    · intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
    have hF2 : Frame μ μ2 (openFoot (x 2)) := hS2.mono fun _ h => .inl h
    have ht2 : textSegment.loaded μ2 := Frame.text htext hF2 fun _ => openFoot_text hsp
    have hD2 := hD.keep hK2
    have hD2' := hD2; unfold dataLo dataLen at hD2'
    have m1 : μ2.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1) := by
      simp only [μ2]; rw [hz2]; mem_simp hD'; exact l1
    have m2 : μ2.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8) := by
      simp only [μ2]; rw [hz2]; mem_simp hD'; exact l2
    have m3 : μ2.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18) := by
      simp only [μ2]; rw [hz2]; mem_simp hD'; exact l3
    have m4 : μ2.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9) := by
      simp only [μ2]; rw [hz2]; mem_simp hD'; rw [hz 9 (by decide)]
    have m5 : μ2.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19) := by
      simp only [μ2]; rw [hz2]; mem_simp hD'; rw [hz 19 (by decide)]
    have hp2 := hS2.cstring hp hps
    wp_step; wp_step; wp_step; wp_step
    refine fopen_scan n f μ2 os hD2 _ (by reg_eq hz0) (by reg_simp <;> simp [hz0]) (by reg_simp <;> simp [hz0]) ?_ ?_ 7 0 rfl _
      (fun _ _ => rfl) (by reg_simp <;> simp [hz0]) (by reg_simp <;> simp [hz0])
    · intro z' i hz' hi3 hi11 hz'9
      have hyz : Clobbers x z' (callerSaved ++ [1, 2, 8, 18, 9, 19]) :=
        Clobbers.trans (by clob (hz.mono (by decide))) (hz'.mono (by decide))
      have hz'2 : z' 2 = x 2 + 18446744073709551568#64 := (hz' 2 (by decide)).trans (by reg_simp; exact hz2)
      have hz'18 : z' 18 = x 10 := (hz' 18 (by decide)).trans (by reg_simp; exact hz18)
      have hz'0 : z' 0 = 0 := (hyz 0 (by decide)).trans hx0
      wp_step
      have loop := fopen_loop n x f μ μ2 os i hx0 hgp hD htext hsp hi3 hi11 hK2 hF2 ht2 sp hp2 m1 m2 m3 m4 m5 fin
      exact loop n (Nat.le_refl _) _ (by clob hyz) (by reg_simp; exact hz'2) (by reg_simp; exact hz'18)
        (by reg_simp <;> simp [hz'0]) (by reg_simp; exact hz'9)
    · intro z' hz'
      have hyz : Clobbers x z' (callerSaved ++ [1, 2, 8, 18, 9, 19]) :=
        Clobbers.trans (by clob (hz.mono (by decide))) (hz'.mono (by decide))
      have hz'0 : z' 0 = 0 := (hyz 0 (by decide)).trans hx0
      have hz'2 : z' 2 = x 2 + 18446744073709551568#64 := (hz' 2 (by decide)).trans (by reg_simp; exact hz2)
      have hz'3 : z' 3 = &vm_global_names+0x738#64 := (hyz 3 (by decide)).trans hgp
      wp_step; wps hD2'; wps hD2'
      rw [hz'2]; simp only [m4, m5, Option.getD_some]
      wp_step <;> try simp only [hz'3]
      rotate_left
      · rw [show (1073867368#64 : Addr) + 18446744073709549752#64 = errnoAddr from rfl]
        exact (errno_RW hD2).dataAddr (by decide) (by decide) (by decide)
      mem_let μ3
      have hF3 : Frame μ μ3 (openFoot (x 2)) :=
        hF2.trans (frame_store _ _ _ fun a h => .inr (.inl (inRange_InR (by decide) h)))
      have hK3 : KeepPerm μ μ3 := hK2.trans (keepPerm_store _ _ _ _)
      have fr : ∀ {a : Addr} {v : BitVec 64}, μ2.load a 8 = some v →
          (∀ i < 8, ¬ InR errnoAddr 4 (a + BitVec.ofNat 64 i)) → μ3.load a 8 = some v :=
        fun h h' => (frame_store (S := InR errnoAddr 4) _ _ _ fun a h => inRange_InR (by decide) h).load h h'
      wp_step; wp_step
      refine fin _ μ3 os ?_ (by reg_simp; exact hz'2) hF3 hK3 (Frame.text htext hF3 fun _ => openFoot_text hsp)
        (fr m1 fun i hi h => by unfold InR errnoAddr at h; bv_omega)
        (fr m2 fun i hi h => by unfold InR errnoAddr at h; bv_omega)
        (fr m3 fun i hi h => by unfold InR errnoAddr at h; bv_omega) (.inl ⟨by reg_simp, rfl⟩)
      refine clobbers_restore' (B := [9, 19]) (by clob hyz) ?_
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> reg_simp
  wp_step
  refine strcmp_spec n _ f μ1 os (by reg_eq hx0) sm [0x72] (by reg_simp; exact hm1) (by reg_simp; exact hrm)
    (by reg_simp; exact cstring_r ht1) (by reg_simp; exact .inr ⟨by decide, by decide⟩) ?_
  intro x' hc
  rw [clobbers_eq hc (by decide)]; simp only [List.foldl]
  reg_simp
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step
  pc_cases
  · wp_step; wp_step; wp_step; wp_step
    refine strcmp_spec n _ f μ1 os (by reg_eq hx0) sm [0x72, 0x62] (by reg_simp; exact hm1) (by reg_simp; exact hrm)
      (by reg_simp; exact cstring_rb ht1) (by reg_simp; exact .inr ⟨by decide, by decide⟩) ?_
    intro x'' hc'
    rw [clobbers_eq hc' (by decide)]; simp only [List.foldl]
    reg_simp
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    wp_step
    pc_cases
    · exact main _ (by clob (fun _ _ => rfl)) (by reg_simp) (by reg_simp)
    · have hD1' := hD1; unfold dataLo dataLen at hD1'
      wp_step; wp_step <;> try simp only [hgp]
      rotate_left
      · rw [show gpAddr + 18446744073709549752#64 = errnoAddr from rfl]
        exact (errno_RW hD1).dataAddr (by decide) (by decide) (by decide)
      mem_let μ3
      have hF3 : Frame μ μ3 (openFoot (x 2)) :=
        hF1.trans (frame_store _ _ _ fun a h => .inr (.inl (inRange_InR (by decide) h)))
      have hK3 : KeepPerm μ μ3 := hK1.trans (keepPerm_store _ _ _ _)
      have fr : ∀ {a : Addr} {v : BitVec 64}, μ1.load a 8 = some v →
          (∀ i < 8, ¬ InR errnoAddr 4 (a + BitVec.ofNat 64 i)) → μ3.load a 8 = some v :=
        fun h h' => (frame_store (S := InR errnoAddr 4) _ _ _ fun a h => inRange_InR (by decide) h).load h h'
      wp_step; wp_step
      exact fin _ μ3 os (by clob (fun _ _ => rfl)) (by reg_simp) hF3 hK3
        (Frame.text htext hF3 fun _ => openFoot_text hsp)
        (fr l1 fun i hi h => by unfold InR errnoAddr at h; bv_omega)
        (fr l2 fun i hi h => by unfold InR errnoAddr at h; bv_omega)
        (fr l3 fun i hi h => by unfold InR errnoAddr at h; bv_omega) (.inl ⟨by reg_simp, rfl⟩)
  · exact main _ (by clob (fun _ _ => rfl)) (by reg_simp) (by reg_simp)


end JuicySteak.Image
