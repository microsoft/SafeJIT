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
def filesAddr : Addr := 0x40013160#64

/-- `f` points to one of the `FILE`s. -/
def FilePtr (fp : Addr) : Prop :=
  0x40013160 ≤ fp.toNat ∧ fp.toNat + 4120 ≤ 0x4001e268 ∧ fp.toNat % 8 = 0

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

def flushBufAddr : Addr := 0x4000c9ec#64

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
    (hS : ∀ a, S a → 0x40012bcc ≤ a.toNat) : textSegment.loaded μ' := by
  intro i hi
  have hv : textSegment.vaddr = 0x40000000#64 := rfl
  have hm : textSegment.memsz = 0x12bcc := rfl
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
    Wp m ⟨0x4000ca80#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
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
    Wp m ⟨0x4000ca70#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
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

/-- The loop state of `flush_buf` at `0x4000ca34`. -/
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
    ∀ m, m ≤ n → ∀ y ν os', FlushInv x μ os pos w w32 y ν os' → Wp m ⟨0x4000ca34#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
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
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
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
    0x40012bcc ≤ a.toNat := by
  unfold SpOk at hsp; unfold FilePtr at hf
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp
  unfold writeFoot InR at h; rcases h with h | h <;> bv_omega

def stdioWriteAddr : Addr := 0x4000ca94#64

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
    Wp n ⟨0x4000cb14#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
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

/-- The loop state of `__stdio_write` at `0x4000cae4`, with `i` bytes copied. -/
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
      Wp n ⟨0x4000cae4#64, y, f, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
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
    · reg_simp; rw [I.y2]; unfold SpOk; rw [show stackLo.toNat = 0x40030ec0 from rfl,
        show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega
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
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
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

end JuicySteak.Image
