/-
The engine's runtime (`src/runtime.c`), proven safe on the binary.

`World μ os c e` collects the libc state every engine function relies on and
preserves: the data segment is read-write, the text segment is intact, the
allocator's arena is `[c, e)`, and `stdout`/`stderr` are valid output streams.
-/
import JuicySteak.Prog.Perror
import JuicySteak.Prog.Math

namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-- `stdout` and `stderr` point to disjoint, valid output streams. -/
def StdOk (μ : Mem) (os : OS) : Prop :=
  ∃ po pe, μ.load stdoutAddr 8 = some po ∧ μ.load stderrAddr 8 = some pe ∧
    FilePtr po ∧ FilePtr pe ∧ FileSep po pe ∧ PosOk μ po ∧ PosOk μ pe ∧
    FileOut μ os po ∧ FileOut μ os pe

theorem StdOk.streams {μ : Mem} {os : OS} (h : StdOk μ os) : StdStreams μ os := by
  obtain ⟨po, pe, h1, h2, h3, h4, h5, ⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩, ho, he⟩ := h
  exact ⟨po, pe, h1, h2, h3, h4, h5, ⟨p, hp, hp', fun _ => ho⟩, ⟨q, hq, hq', fun _ => he⟩⟩

/-- The libc state the engine relies on. -/
structure World (μ : Mem) (os : OS) (c e : Addr) : Prop where
  data : RW μ dataLo dataLen
  text : textSegment.loaded μ
  alloc : AllocInv μ c e
  std : StdOk μ os

/-- Addresses the engine may write without disturbing `World`: its own globals,
the stack, and memory outside the image and the allocator's free space. -/
def EngineSafe (c e : Addr) (a : Addr) : Prop :=
  InR &op_names#64 0x160 a ∨ InR &cur_line#64 0x30 a ∨ InR &errno#64 0x12ba0 a ∨
    InR stackLo 0x4000000 a ∨
    ((a.toNat < &__ehdr_start ∨ stackTop.toNat ≤ a.toNat) ∧ ¬ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat))

theorem Frame.text' {μ μ' : Mem} {S : Addr → Prop} (h : textSegment.loaded μ) (hF : Frame μ μ' S)
    (hS : ∀ a, S a → a.toNat < &__ehdr_start ∨ &__rx_end ≤ a.toNat) : textSegment.loaded μ' := by
  intro i hi
  have hv : textSegment.vaddr = &__ehdr_start#64 := rfl
  have hm : textSegment.memsz = 0x128f4 := rfl
  refine hF _ _ (h i hi) fun hs => ?_
  have := hS _ hs
  rw [hv] at this; rw [hm] at hi
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

theorem StdOk.frame {μ μ' : Mem} {os os' : OS} {S : Addr → Prop} (h : StdOk μ os)
    (hF : Frame μ μ' S) (hS : ∀ a, S a → a.toNat < &files ∨ &cur_line ≤ a.toNat)
    (hfds : os'.fds = os.fds) : StdOk μ' os' := by
  obtain ⟨po, pe, h1, h2, h3, h4, h5, ⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩, ho, he⟩ := h
  have h3' := h3; have h4' := h4; unfold FilePtr at h3' h4'
  have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ.load a m = some v →
      &files ≤ a.toNat → a.toNat + m ≤ &cur_line → μ'.load a m = some v := fun h ha hb =>
    hF.load h fun i hi h' => by have := hS _ h'; bv_omega
  refine ⟨po, pe, fr h1 (by decide) (by decide), fr h2 (by decide) (by decide), h3, h4, h5,
    ⟨p, fr hp (by bv_omega) (by bv_omega), hp'⟩, ⟨q, fr hq (by bv_omega) (by bv_omega), hq'⟩,
    ho.frame hF (fun i hi h' => by have := hS _ h'; bv_omega) hfds,
    he.frame hF (fun i hi h' => by have := hS _ h'; bv_omega) hfds⟩

theorem World.frame {μ μ' : Mem} {os os' : OS} {c e : Addr} {S : Addr → Prop} (h : World μ os c e)
    (hF : Frame μ μ' S) (hK : KeepPerm μ μ') (hS : ∀ a, S a → EngineSafe c e a)
    (hfds : os'.fds = os.fds) : World μ' os' c e where
  data := h.data.keep hK
  text := Frame.text' h.text hF fun a ha => by
    have := hS a ha; unfold EngineSafe InR stackLo stackTop at this; bv_omega
  alloc := h.alloc.frame hF fun a ha _ => by
    have h1 := hS a ha; have h2 := h.alloc.le; have h3 := h.alloc.out
    unfold EngineSafe InR stackLo stackTop at h1; rw [show stackTop.toNat = &__libc_stack_top from rfl] at h3
    unfold InR
    constructor <;> bv_omega
  std := h.std.frame hF (fun a ha => by have := hS a ha; unfold EngineSafe InR stackLo stackTop at this; bv_omega) hfds

/-- What a stdio call on `fp` may write: stack below `sp`, the `FILE`'s state, `fmt_e`'s statics. -/
def StdioFoot (d : Nat) (sp fp : Addr) (a : Addr) : Prop :=
  InR (sp - BitVec.ofNat 64 d) d a ∨ InR (fp + 12#64) 4108 a ∨ InR eStatic 1300 a

/-- Output to `stdout` or `stderr` keeps `StdOk`. -/
theorem StdOk.io {μ μ' : Mem} {os os' : OS} {d : Nat} {sp fp : Addr} {S : Addr → Prop} (h : StdOk μ os)
    (hfp : μ.load stdoutAddr 8 = some fp ∨ μ.load stderrAddr 8 = some fp) (hsp : SpOk d sp)
    (hF : Frame μ μ' S) (hS : ∀ a, S a → StdioFoot d sp fp a) (hpos : PosOk μ' fp)
    (hfds : os'.fds = os.fds) : StdOk μ' os' := by
  obtain ⟨po, pe, h1, h2, h3, h4, h5, ⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩, ho, he⟩ := h
  have h3' := h3; have h4' := h4; unfold FilePtr at h3' h4'
  unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  have hfp' : fp = po ∨ fp = pe := by
    rcases hfp with hfp | hfp
    · exact .inl (Option.some.inj (hfp.symm.trans h1))
    · exact .inr (Option.some.inj (hfp.symm.trans h2))
  have hff : &files ≤ fp.toNat ∧ fp.toNat + 4120 ≤ &__SDATA_BEGIN__ := by
    rcases hfp' with rfl | rfl <;> omega
  have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ.load a m = some v →
      (∀ i < m, ¬ StdioFoot d sp fp (a + BitVec.ofNat 64 i)) → μ'.load a m = some v := fun h hs =>
    hF.load h fun i hi h' => hs i hi (hS _ h')
  have h5' := h5; unfold FileSep at h5'
  have ho' : FileOut μ' os' po := ho.frame hF (fun i hi h'' => by
    have := hS _ h''; unfold StdioFoot InR eStatic at this; rcases hfp' with rfl | rfl <;> bv_omega) hfds
  have he' : FileOut μ' os' pe := he.frame hF (fun i hi h'' => by
    have := hS _ h''; unfold StdioFoot InR eStatic at this; rcases hfp' with rfl | rfl <;> bv_omega) hfds
  refine ⟨po, pe, fr h1 ?_, fr h2 ?_, h3, h4, h5, ?_, ?_, ho', he'⟩
  · intro i hi h'; unfold StdioFoot InR stdoutAddr eStatic at h'; bv_omega
  · intro i hi h'; unfold StdioFoot InR stderrAddr eStatic at h'; bv_omega
  · rcases hfp' with rfl | rfl
    · exact hpos
    · exact ⟨p, fr hp fun i hi h' => by unfold StdioFoot InR eStatic at h'; bv_omega, hp'⟩
  · rcases hfp' with rfl | rfl
    · exact ⟨q, fr hq fun i hi h' => by unfold StdioFoot InR eStatic at h'; bv_omega, hq'⟩
    · exact hpos

theorem ioFoot_std {d : Nat} {sp fp a : Addr} (h : ioFoot d sp fp a) : StdioFoot d sp fp a := by
  unfold ioFoot at h; unfold StdioFoot; rcases h with h | h; exact .inl h; exact .inr (.inl h)

/-- A stdio call on `stdout` or `stderr` keeps `World`. -/
theorem World.io {μ μ' : Mem} {os os' : OS} {c e : Addr} {d : Nat} {sp fp : Addr} {S : Addr → Prop}
    (h : World μ os c e) (hfp : μ.load stdoutAddr 8 = some fp ∨ μ.load stderrAddr 8 = some fp)
    (hsp : SpOk d sp) (hF : Frame μ μ' S) (hS : ∀ a, S a → StdioFoot d sp fp a) (hK : KeepPerm μ μ')
    (ht : textSegment.loaded μ') (hpos : PosOk μ' fp) (hfds : os'.fds = os.fds) : World μ' os' c e := by
  refine ⟨h.data.keep hK, ht, ?_, h.std.io hfp hsp hF hS hpos hfds⟩
  have hfp' : FilePtr fp := by
    obtain ⟨po, pe, h1, h2, h3, h4, -⟩ := h.std
    rcases hfp with hfp | hfp
    · rw [Option.some.inj (hfp.symm.trans h1)]; exact h3
    · rw [Option.some.inj (hfp.symm.trans h2)]; exact h4
  refine h.alloc.frame hF fun a ha _ => ?_
  have ha' := hS a ha
  have hout := h.alloc.out; have hle := h.alloc.le
  unfold FilePtr at hfp'; unfold SpOk at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
  unfold StdioFoot InR eStatic at ha'; unfold InR endAddr; constructor <;> bv_omega

theorem StdOk.fp {μ : Mem} {os : OS} {fp : Addr} (h : StdOk μ os)
    (hfp : μ.load stdoutAddr 8 = some fp ∨ μ.load stderrAddr 8 = some fp) :
    FilePtr fp ∧ PosOk μ fp ∧ FileOut μ os fp := by
  obtain ⟨po, pe, h1, h2, h3, h4, h5, hpo, hpe, ho, he⟩ := h
  rcases hfp with h | h
  · rw [← Option.some.inj (h.symm.trans h1)] at h3 hpo ho; exact ⟨h3, hpo, ho⟩
  · rw [← Option.some.inj (h.symm.trans h2)] at h4 hpe he; exact ⟨h4, hpe, he⟩

/-! ## `xmalloc` -/

/-- What an allocating engine function may write: its stack (`d` bytes below `sp`), the
allocator's globals and `errno`, and the allocator's free space. -/
def AFoot (sp : Addr) (d : Nat) (c e : Addr) (a : Addr) : Prop :=
  InR (sp - BitVec.ofNat 64 d) d a ∨ InR endAddr 20 a ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat)

/-- The result of an allocation of `n` bytes at `p`. -/
structure APost (μ μ' : Mem) (sp : Addr) (d : Nat) (c e c' e' : Addr) (n : Nat) (p : Addr) : Prop where
  frame : Frame μ μ' (AFoot sp d c e)
  shrink : ∀ i < e'.toNat - c'.toNat, μ (c' + BitVec.ofNat 64 i) = none ∨
    (c.toNat ≤ (c' + BitVec.ofNat 64 i).toNat ∧ (c' + BitVec.ofNat 64 i).toNat < e.toNat)
  block : Block μ μ' c e c' e' p n

theorem store_none {μ : Mem} {b a : Addr} {m : Nat} {w : BitVec (8 * m)} (h : μ.store b m w a = none) :
    μ a = none := by
  unfold store at h; split at h
  · exact Option.map_eq_none_iff.1 h
  · exact h

/-- Allocation after stack stores `μ → μ1`. -/
theorem APost.of_malloc {μ μ1 μ' : Mem} {sp sp1 : Addr} {d : Nat} {c e c' e' p : Addr} {n : Nat}
    (hsp : SpOk d sp) (hd : 48 ≤ d) (hsp1 : sp - BitVec.ofNat 64 d + 48 = sp1)
    (hF : Frame μ μ1 (InR (sp - BitVec.ofNat 64 d) d)) (hN : ∀ a, μ1 a = none → μ a = none)
    (hA : AllocInv μ c e) (hM : MallocPost μ1 μ' sp1 c e c' e' n p) (hp : p ≠ 0) :
    APost μ μ' sp d c e c' e' n p := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hout := hA.out; have hle := hA.le
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
  have hB := hM.block.resolve_left hp
  refine ⟨(hF.mono fun a h => .inl h).trans (hM.frame.mono fun a h => ?_), ?_, ?_⟩
  · unfold mallocFoot at h; unfold AFoot
    rcases h with h | h | h
    · left; unfold InR at *; bv_omega
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · intro i hi
    rcases hM.shrink i hi with h | h
    · exact .inl (hN _ h)
    · exact .inr h
  · exact { hB with fresh := fun i hi => (hB.fresh i hi).imp_left (hN _) }

def xmallocAddr : Addr := &xmalloc#64

/-- `World` after stack stores. -/
theorem World.stack {μ μ' : Mem} {os : OS} {c e sp : Addr} {d : Nat} (h : World μ os c e)
    (hsp : SpOk d sp) (hF : Frame μ μ' (InR (sp - BitVec.ofNat 64 d) d)) (hK : KeepPerm μ μ') :
    World μ' os c e :=
  h.frame hF hK (fun a ha => by
    unfold SpOk at hsp; unfold EngineSafe; right; right; right; left; unfold InR at *
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
    rw [show stackLo = &__libc_stack#64 from rfl]; bv_omega) rfl

/-- `World` after `malloc`. -/
theorem World.malloc {μ μ' : Mem} {os : OS} {c e c' e' sp p : Addr} {n : Nat} (h : World μ os c e)
    (hsp : MallocSp sp) (hM : MallocPost μ μ' sp c e c' e' n p) : World μ' os c' e' where
  data := hM.data
  text := hM.text
  alloc := hM.inv
  std := h.std.frame hM.frame (fun a ha => by
    have hout := h.alloc.out; have hle := h.alloc.le
    unfold MallocSp at hsp
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
    rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
    unfold mallocFoot InR endAddr at ha; bv_omega) rfl

/-- `fwrite` to `stdout` or `stderr` keeps `World`. -/
theorem fwrite_std (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hsp : SpOk 128 (x 2))
    (h13 : μ.load stdoutAddr 8 = some (x 13) ∨ μ.load stderrAddr 8 = some (x 13)) (m : Nat) (hm : (x 11).toNat * (x 12).toNat = m)
    (hp : DataRange (x 10) m) (hrd : μ.readable (x 10) m)
    (hk : ∀ x' μ' os', Clobbers x x' callerSaved → World μ' os' c e → Frame μ μ' (ioFoot 128 (x 2) (x 13)) →
      KeepPerm μ μ' → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩) :
    Wp n ⟨fwriteAddr, x, f, μ, os⟩ := by
  have hfp := hW.std.fp h13
  subst hm
  refine fwrite_spec n x f μ os hx0 hW.data hW.text hsp hfp.1 hfp.2.1 hfp.2.2 hp hrd ?_
  intro x' μ' os' hc hF hK ht hpos hfs hfds
  exact hk x' μ' os' hc (hW.io h13 hsp hF (fun _ => ioFoot_std) hK ht hpos hfds) hF hK

/-- `fflush` of `stdout` or `stderr` keeps `World`. -/
theorem fflush_std (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hW : World μ os c e) (hsp : SpOk 64 (x 2))
    (h10 : μ.load stdoutAddr 8 = some (x 10) ∨ μ.load stderrAddr 8 = some (x 10))
    (hk : ∀ x' μ' os', Clobbers x x' callerSaved → World μ' os' c e → Frame μ μ' (ioFoot 64 (x 2) (x 10)) →
      KeepPerm μ μ' → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩) :
    Wp n ⟨fflushAddr, x, f, μ, os⟩ := by
  have hfp := hW.std.fp h10
  obtain ⟨pos, hp, hp4⟩ := hfp.2.1
  refine fflush_spec n x f μ os hx0 hW.data hW.text hsp hfp.1 ⟨pos, hp, hp4, fun _ => hfp.2.2⟩ ?_
  intro x' μ' os' hc hF hK ht hpos hfs hfds
  exact hk x' μ' os' hc (hW.io h10 hsp hF (fun _ => ioFoot_std) hK ht hpos hfds) hF hK

/-- `fputc` to `stdout` or `stderr` keeps `World`. -/
theorem fputc_std (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hW : World μ os c e) (hsp : SpOk 144 (x 2))
    (h11 : μ.load stdoutAddr 8 = some (x 11) ∨ μ.load stderrAddr 8 = some (x 11))
    (hk : ∀ x' μ' os', Clobbers x x' callerSaved → World μ' os' c e → Frame μ μ' (ioFoot 144 (x 2) (x 11)) →
      KeepPerm μ μ' → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩) :
    Wp n ⟨fputcAddr, x, f, μ, os⟩ := by
  have hfp := hW.std.fp h11
  refine fputc_spec n x f μ os hx0 hW.data hW.text hsp hfp.1 hfp.2.1 hfp.2.2 ?_
  intro x' μ' os' hc hF hK ht hpos hfs hfds
  exact hk x' μ' os' hc (hW.io h11 hsp hF (fun _ => ioFoot_std) hK ht hpos hfds) hF hK

/-- The common out-of-memory exit: `fwrite("out of memory\n", 1, 14, stderr); exit(1)`,
entered at the `ld a3, stderr` with the 14-byte message address in `a0` after `pc + 4`. -/
theorem oom_exit (n : Nat) (pc : Addr) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hsp : SpOk 128 (x 2))
    (hpc : pc = &xmalloc+0x24#64 ∨ pc = &str_new+0x80#64 ∨ pc = &str_value+0x88#64 ∨ pc = &array_new+0xa8#64 ∨
      pc = &install_natives+0xa4#64) :
    Wp n ⟨pc, x, f, μ, os⟩ := by
  rcases hpc with rfl | rfl | rfl | rfl | rfl <;>
  (have hD' := hW.data
   unfold dataLo dataLen at hD'
   obtain ⟨po, pe, h1, h2, -⟩ := hW.std
   wp_step
   rotate_left
   · rw [hgp]; rw_pre hD'
   rw [hgp, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, h2, Option.getD_some]
   iterate 5 wp_step
   obtain ⟨bs, hbl, hB⟩ := rodata_bytes hW.text &"out of memory\n"#64 14 (by decide) (by decide)
   have hB1 := hB.1; have hB2 := hB.2.1; rw [hbl] at hB1 hB2
   refine fwrite_std n _ f μ os c e (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW
     (by reg_simp; exact hsp) (by reg_simp; exact .inr h2) 14 (by reg_simp; rfl)
     (by reg_simp; exact hB1) (by reg_simp; exact hB2) ?_
   intro x' μ' os' hc hW' _ _
   reg_simp; simp only [BitVec.reduceNot, BitVec.reduceAnd]
   wp_step; wp_step
   exact libc_exit_spec n _ f μ' os' (by simp [updX]; rw [hc 0 (by decide)]; simp [updX, hx0])
     (by simp [updX]; rw [hc 3 (by decide)]; simp [updX, hgp]) hW'.data hW'.text
     (by simp [updX]; rw [hc 2 (by decide)]; simp [updX]; exact hsp.mono (by omega)) hW'.std.streams)

theorem xmalloc_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hsp : SpOk 144 (x 2))
    (k : ∀ x' μ' c' e', Clobbers x x' callerSaved → World μ' os c' e' →
      APost μ μ' (x 2) 64 c e c' e' (if x 10 = 0 then 1 else (x 10).toNat) (x' 10) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨xmallocAddr, x, f, μ, os⟩ := by
  simp only [BitVec.reduceNot] at k
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  unfold xmallocAddr
  wp_step; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 16) 16) := by stack_frame
  have hW1 : World μ1 os c e := hW.stack (d := 16) (hsp.mono (by omega)) hF1 hK1
  have hl1 : μ1.load (x 2 + 18446744073709551600#64 + 8#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have main : ∀ y : Nat → BitVec 64, y 0 = 0 → y 3 = gpAddr → y 2 = x 2 - 16 →
      (∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → y j = x j) →
      (y 10).toNat = (if x 10 = 0 then 1 else (x 10).toNat) →
      Wp n ⟨&xmalloc+0x10#64, y, f, μ1, os⟩ := by
    intro y hy0 hy3 hy2 hy hy10
    wp_step
    apply malloc_spec n _ f μ1 os (by simp [hy0]) (by simpa) hW1.data hW1.text
      (by unfold MallocSp; reg_simp; rw [hy2]; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) c e hW1.alloc
    intro x' μ' c' e' hc hM
    rw [show updX y 1 (1073775356#64) 2 = x 2 - 16 by simp [updX, hy2],
      show updX y 1 (1073775356#64) 10 = y 10 by simp [updX], hy10] at hM
    have hW' := hW1.malloc (by unfold MallocSp; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) hM
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    pc_simp
    wp_step
    have hD2 := hW'.data
    unfold dataLo dataLen at hD2
    by_cases hq : x' 10 = 0
    · rw [if_pos hq]
      exact oom_exit n _ _ f μ' os c' e' (by reg_simp; exact hy0) (by reg_simp; exact hy3) hW'
        (by unfold SpOk; reg_simp; rw [hy2]; rw [show stackLo.toNat = &__libc_stack from rfl,
          show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) (.inl rfl)
    rw [if_neg hq]
    have hl2 : μ'.load (x 2 - 16 + 8#64) 8 = some (x 1) := by
      refine hM.frame.load (by rw [show x 2 - 16 + 8#64 = x 2 + 18446744073709551600#64 + 8#64 by bv_omega]; exact hl1) ?_
      intro i hi h
      have hout := hW1.alloc.out; have hle := hW1.alloc.le
      rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
      unfold mallocFoot InR endAddr at h; bv_omega
    wp_step
    rotate_left
    · rw [hy2]; rw_pre hD2
    rw [hy2, hl2, Option.getD_some]
    wp_step; wp_step
    refine k _ μ' c' e' ?_ hW' ?_
    · intro j hj
      by_cases a1 : j = 1
      · subst a1; simp [updX]
      by_cases a2 : j = 2
      · subst a2; simp [updX, hy2]; bv_omega
      have := hy j hj a1 a2
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp [updX, a1, a2, hj, this]
    · reg_simp
      exact APost.of_malloc (hsp.mono (by omega)) (by omega) (by bv_omega)
        (hF1.mono fun a h => by unfold InR at *; bv_omega) (fun a h => store_none h) hW.alloc hM hq
  wp_step
  by_cases h0 : x 10 = 0
  · rw [if_neg (by simpa using h0)]
    wp_step
    exact main _ (by reg_simp; exact hx0) (by reg_simp; exact hgp) (by reg_simp; bv_omega)
      (fun j hj h1 h2 => by simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; simp [updX, *])
      (by reg_simp; simp [h0])
  · rw [if_pos (by simpa using h0)]
    exact main _ (by reg_simp; exact hx0) (by reg_simp; exact hgp) (by reg_simp; bv_omega)
      (fun j hj h1 h2 => by simp [updX, *])
      (by reg_simp; rw [if_neg h0])

/-! ## `xrealloc` -/

def xreallocAddr : Addr := &xrealloc#64

/-- The result of growing or shrinking `[p, p+m)` to `n` bytes at `r`. -/
structure RPost (μ μ' : Mem) (sp : Addr) (d : Nat) (c e c' e' p : Addr) (m n : Nat) (r : Addr) : Prop where
  frame : Frame μ μ' (AFoot sp d c e)
  shrink : ∀ i < e'.toNat - c'.toNat, μ (c' + BitVec.ofNat 64 i) = none ∨
    (c.toNat ≤ (c' + BitVec.ofNat 64 i).toNat ∧ (c' + BitVec.ofNat 64 i).toNat < e.toNat)
  res : (r = p ∧ p ≠ 0 ∧ n ≤ m ∧ c' = c ∧ e' = e) ∨ NewBlock μ μ' c e c' e' p m n r

/-- `World` after `realloc`. -/
theorem World.realloc {μ μ' : Mem} {os : OS} {c e c' e' sp p r : Addr} {m n : Nat} (h : World μ os c e)
    (hsp : ReallocSp sp) (hM : ReallocPost μ μ' sp c e c' e' p m n r) : World μ' os c' e' where
  data := hM.data
  text := hM.text
  alloc := hM.inv
  std := h.std.frame hM.frame (fun a ha => by
    have hout := h.alloc.out; have hle := h.alloc.le
    unfold ReallocSp at hsp
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
    rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
    unfold reallocFoot InR endAddr at ha; bv_omega) rfl

/-- A live block survives writes to the stack. -/
theorem OldBlock.frame {μ μ' : Mem} {c e p : Addr} {m : Nat} {S : Addr → Prop} (h : OldBlock μ c e p m)
    (hF : Frame μ μ' S) (hK : KeepPerm μ μ')
    (hS : ∀ a, S a → stackLo.toNat ≤ a.toNat ∧ a.toNat < stackTop.toNat) : OldBlock μ' c e p m := by
  have hout := h.out; have hlo := h.lo
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
  refine { h with hdr := hF.load h.hdr fun i hi hs => ?_, rw := h.rw.keep hK }
  have := hS _ hs
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at this
  bv_omega

/-- The out-of-memory exit `xrealloc.part.0`. -/
theorem oom_part (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hsp : SpOk 144 (x 2)) :
    Wp n ⟨&xrealloc_part_0#64, x, f, μ, os⟩ := by
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  obtain ⟨po, pe, h1, h2, -⟩ := hW.std
  wp_step
  rotate_left
  · rw [hgp]; rw_pre hD'
  rw [hgp, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, h2, Option.getD_some]
  iterate 5 wp_step
  wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 16) 16) := by stack_frame
  have hW1 : World μ1 os c e := hW.stack (d := 16) (hsp.mono (by omega)) hF1 hK1
  have h2' : μ1.load stderrAddr 8 = some pe :=
    hF1.load h2 fun i hi hs => by unfold InR stderrAddr at *; bv_omega
  wp_step
  obtain ⟨bs, hbl, hB⟩ := rodata_bytes hW1.text &"out of memory\n"#64 14 (by decide) (by decide)
  have hB1 := hB.1; have hB2 := hB.2.1; rw [hbl] at hB1 hB2
  refine fwrite_std n _ f μ1 os c e (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW1
    (by reg_simp; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) (by reg_simp; exact .inr h2') 14 (by reg_simp; rfl)
    (by reg_simp; exact hB1) (by reg_simp; exact hB2) ?_
  intro x' μ' os' hc hW' _ _
  reg_simp; simp only [BitVec.reduceNot, BitVec.reduceAnd]
  wp_step; wp_step
  exact libc_exit_spec n _ f μ' os' (by simp [updX]; rw [hc 0 (by decide)]; simp [updX, hx0])
    (by simp [updX]; rw [hc 3 (by decide)]; simp [updX, hgp]) hW'.data hW'.text
    (by simp [updX]; rw [hc 2 (by decide)]; simp [updX]; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) hW'.std.streams

/-- A live block's bytes survive writes to the stack. -/
theorem OldBlock.loadList_eq {μ μ' : Mem} {c e p : Addr} {m : Nat} {S : Addr → Prop} (h : OldBlock μ c e p m)
    (hF : Frame μ μ' S) (hS : ∀ a, S a → stackLo.toNat ≤ a.toNat ∧ a.toNat < stackTop.toNat) :
    μ'.loadList p m = μ.loadList p m := by
  have hout := h.out; have hlo := h.lo; have hlt := h.rw.1.lt
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
  symm; refine loadList_congr fun i hi => ?_
  obtain ⟨cc, hc, -⟩ := h.rw.2.1.2 (i + 16) (by omega)
  rw [show p - 16 + BitVec.ofNat 64 (i + 16) = p + BitVec.ofNat 64 i by bv_omega] at hc
  rw [hc, hF _ _ hc fun hs => ?_]
  have := hS _ hs
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at this
  bv_omega

theorem xrealloc_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hsp : SpOk 160 (x 2)) (m : Nat)
    (hold : x 10 = 0 ∧ m = 0 ∨ x 10 ≠ 0 ∧ OldBlock μ c e (x 10) m)
    (k : ∀ x' μ' c' e', Clobbers x x' callerSaved → World μ' os c' e' →
      RPost μ μ' (x 2) 96 c e c' e' (x 10) m (if x 11 = 0 then 1 else (x 11).toNat) (x' 10) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨xreallocAddr, x, f, μ, os⟩ := by
  simp only [BitVec.reduceNot] at k
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  unfold xreallocAddr
  wp_step; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 16) 16) := by stack_frame
  have hW1 : World μ1 os c e := hW.stack (d := 16) (hsp.mono (by omega)) hF1 hK1
  have hl1 : μ1.load (x 2 + 18446744073709551600#64 + 8#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
  have hSt : ∀ a, InR (x 2 - 16) 16 a → stackLo.toNat ≤ a.toNat ∧ a.toNat < stackTop.toNat := fun a ha => by
    unfold InR at ha; rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]
    bv_omega
  have hold1 : x 10 = 0 ∧ m = 0 ∨ x 10 ≠ 0 ∧ OldBlock μ1 c e (x 10) m :=
    hold.imp_right fun h => ⟨h.1, h.2.frame hF1 hK1 hSt⟩
  have hcopy : μ1.loadList (x 10) m = μ.loadList (x 10) m := by
    rcases hold with h | h
    · rw [h.2]; simp only [loadList]
    · exact h.2.loadList_eq hF1 hSt
  have main : ∀ y : Nat → BitVec 64, y 0 = 0 → y 3 = gpAddr → y 2 = x 2 - 16 →
      (∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → y j = x j) → y 10 = x 10 →
      (y 11).toNat = (if x 11 = 0 then 1 else (x 11).toNat) →
      Wp n ⟨&xrealloc+0x10#64, y, f, μ1, os⟩ := by
    intro y hy0 hy3 hy2 hy hy10 hy11
    wp_step
    apply realloc_spec n _ f μ1 os (by simp [hy0]) (by simpa) hW1.data hW1.text
      (by unfold ReallocSp; reg_simp; rw [hy2]; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) c e hW1.alloc m (by reg_simp; rw [hy10]; exact hold1)
    intro x' μ' c' e' hc hM
    rw [show updX y 1 (1073775424#64) 2 = x 2 - 16 by simp [updX, hy2],
      show updX y 1 (1073775424#64) 10 = x 10 by simp [updX, hy10],
      show updX y 1 (1073775424#64) 11 = y 11 by simp [updX], hy11] at hM
    have hW' := hW1.realloc (by unfold ReallocSp; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) hM
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    pc_simp
    wp_step
    have hD2 := hW'.data
    unfold dataLo dataLen at hD2
    by_cases hq : x' 10 = 0
    · rw [if_pos hq]
      wp_step
      exact oom_part n _ f μ' os c' e' (by reg_simp; exact hy0) (by reg_simp; exact hy3) hW'
        (by unfold SpOk; reg_simp; rw [hy2]; rw [show stackLo.toNat = &__libc_stack from rfl,
          show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
    rw [if_neg hq]
    have hl2 : μ'.load (x 2 - 16 + 8#64) 8 = some (x 1) := by
      refine hM.frame.load (by rw [show x 2 - 16 + 8#64 = x 2 + 18446744073709551600#64 + 8#64 by bv_omega]; exact hl1) ?_
      intro i hi h
      have hout := hW1.alloc.out; have hle := hW1.alloc.le
      rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
      unfold reallocFoot InR endAddr at h; bv_omega
    wp_step
    rotate_left
    · rw [hy2]; rw_pre hD2
    rw [hy2, hl2, Option.getD_some]
    wp_step; wp_step
    refine k _ μ' c' e' ?_ hW' ?_
    · intro j hj
      by_cases a1 : j = 1
      · subst a1; simp [updX]
      by_cases a2 : j = 2
      · subst a2; simp [updX, hy2]; bv_omega
      have := hy j hj a1 a2
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp [updX, a1, a2, hj, this]
    · reg_simp
      have hout := hW.alloc.out; have hle := hW.alloc.le
      rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
      refine ⟨(hF1.mono fun a h => ?_).trans (hM.frame.mono fun a h => ?_), fun i hi => ?_, ?_⟩
      · unfold AFoot; left; unfold InR at *; bv_omega
      · unfold reallocFoot at h; unfold AFoot
        rcases h with h | h | h
        · left; unfold InR at *; bv_omega
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · rcases hM.shrink i hi with h | h
        · exact .inl (store_none h)
        · exact .inr h
      · rcases hM.res with h | h | h
        · exact .inl h
        · exact absurd h hq
        · exact .inr { h with copy := h.copy.trans hcopy, fresh := fun i hi => (h.fresh i hi).imp_left store_none }
  wp_step
  by_cases h0 : x 11 = 0
  · rw [if_neg (by simpa using h0)]
    wp_step
    exact main _ (by reg_simp; exact hx0) (by reg_simp; exact hgp) (by reg_simp; bv_omega)
      (fun j hj h1 h2 => by simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; simp [updX, *])
      (by reg_simp) (by reg_simp; simp [h0])
  · rw [if_pos (by simpa using h0)]
    exact main _ (by reg_simp; exact hx0) (by reg_simp; exact hgp) (by reg_simp; bv_omega)
      (fun j hj h1 h2 => by simp [updX, *])
      (by reg_simp) (by reg_simp; rw [if_neg h0])

/-! ## `js_error` -/

def jsErrorAddr : Addr := &js_error#64

/-- The sink callers of `js_error` state format facts against: reads must avoid the stack
below `sp` and libc's `FILE` table (which the preceding `fflush` and `fwrite` modify). -/
def errSink (sp : Addr) : Sink := ⟨sp - 32#64, 0, &files#64, 0, 0xb108⟩

/-- The stack below `sp` and libc's `FILE` table. -/
def ErrFoot (sp a : Addr) : Prop :=
  (&__libc_stack ≤ a.toNat ∧ a.toNat < sp.toNat) ∨ (&files ≤ a.toNat ∧ a.toNat < &__SDATA_BEGIN__)

theorem errSink.byte {μ : Mem} {sp a : Addr} {n : Nat} (h : (errSink sp).Rd μ a n sp) :
    ∀ i < n, ¬ ErrFoot sp (a + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨hd, -, ⟨hA, -, -, hT⟩, -⟩ := h
  have hT' := hT rfl; have hl := hd.lt
  simp only [errSink, Disj] at hT'; unfold AboveSp at hA; unfold ErrFoot
  bv_omega

theorem rdTo_err {μ ν : Mem} {S : Addr → Prop} {sp sp' fp o' : Addr} (hF : Frame μ ν S) (hK : KeepPerm μ ν)
    (hS : ∀ a, S a → ErrFoot sp a) (hsp : sp'.toNat ≤ sp.toNat) (hfp : FilePtr fp)
    (ho : &__libc_stack ≤ o'.toNat) (ho' : o'.toNat + 32 ≤ sp.toNat) :
    RdTo (errSink sp) μ sp (fileSink fp o') ν sp' := by
  intro a n h
  have hb := errSink.byte h
  obtain ⟨hd, hr, ⟨hA, -, -, hT⟩, hE⟩ := h
  have hT' := hT rfl
  unfold FilePtr at hfp
  refine ⟨⟨hd, hK.can hr, ⟨hA.mono hsp, ?_, fun _ => ?_, fun h0 => ?_⟩, hE⟩, fun j k hjk => ?_⟩
  · show Disj a n o' 32; unfold Disj; unfold AboveSp at hA; omega
  · show Disj a n fp 4120; simp only [errSink, Disj] at hT' ⊢; bv_omega
  · exfalso; simp only [fileSink] at h0; subst h0; simp at hfp
  · apply load_congr; intro i hi
    rw [ofNat_add_ofNat]
    obtain ⟨c, hc, -⟩ := hr.2 (j + i) (by omega)
    rw [hc]; exact hF _ _ hc fun h' => hb (j + i) (by omega) (hS _ h')

theorem ioFoot_err {d : Nat} {sp fp a : Addr} (hsp : SpOk d sp) (hf : FilePtr fp) (h : ioFoot d sp fp a) :
    ErrFoot sp a := by
  unfold SpOk at hsp; unfold FilePtr at hf; unfold ioFoot InR at h; unfold ErrFoot
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  bv_omega

set_option maxHeartbeats 8000000 in
/-- `js_error(fmt, …)`: prints `Uncaught <message>` to `stderr` and exits; never returns. -/
theorem js_error_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hsp : SpOk 1360 (x 2))
    (fs : List Byte) (m : Nat) (hB : Bytes μ (x 10) (fs ++ [0]))
    (hR : (errSink (x 2)).Rd μ (x 10) (fs.length + 1) (x 2)) (hnz : ∀ c ∈ fs, c ≠ 0)
    (hV : FmtA (errSink (x 2)) μ (x 2) fs [x 11, x 12, x 13, x 14, x 15, x 16, x 17] m) :
    Wp n ⟨jsErrorAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  obtain ⟨po, pe, h1, h2, -⟩ := hW.std
  unfold jsErrorAddr
  wp_step; wps hD'; wp_step
  wp_step
  rotate_left
  · rw [hgp]; rw_pre hD'
  have l1 : (μ.store (x 2 + 18446744073709551504#64 + 24#64) 8 (x 9)).load stdoutAddr 8 = some po := by
    rw [← h1]; unfold stdoutAddr; mem_simp hD'
  rw [hgp, show gpAddr + 18446744073709549672#64 = stdoutAddr from rfl, l1, Option.getD_some]
  wps hD'; wp_step
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 112) 112) := by stack_frame
  have hW1 : World μ1 os c e := hW.stack (d := 112) (hsp.mono (by omega)) hF1 hK1
  have h1' : μ1.load stdoutAddr 8 = some po := hF1.load h1 fun i hi h => by unfold InR stdoutAddr at *; bv_omega
  have hs1 : SpOk 1248 (x 2 + 18446744073709551504#64) := by
    unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  wp_step
  refine fflush_std n _ f μ1 os c e (by simp [updX, hx0]) hW1 (by simp only [updX]; exact hs1.mono (by omega))
    (by simp only [updX]; exact .inl h1') ?_
  intro x2 μ2 os2 hc2 hW2 hF2 hK2
  reg_simp; simp only [BitVec.reduceNot, BitVec.reduceAnd]
  reg_simp at hF2
  have e0 : x2 0 = 0 := by rw [hc2 0 (by decide)]; simp [updX, hx0]
  have e2 : x2 2 = x 2 + 18446744073709551504#64 := by rw [hc2 2 (by decide)]; simp [updX]
  have e3 : x2 3 = gpAddr := by rw [hc2 3 (by decide)]; simp [updX, hgp]
  have e9 : x2 9 = x 10 := by rw [hc2 9 (by decide)]; simp [updX]
  obtain ⟨po2, pe2, -, h22, -⟩ := hW2.std
  have hD2' := hW2.data; unfold dataLo dataLen at hD2'
  wp_step
  rotate_left
  · rw [e3]; rw_pre hD2'
  rw [e3, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, h22, Option.getD_some]
  iterate 5 wp_step
  obtain ⟨bs, hbl, hBu⟩ := rodata_bytes hW2.text &"Uncaught "#64 9 (by decide) (by decide)
  have hB1 := hBu.1; have hB2 := hBu.2.1; rw [hbl] at hB1 hB2
  refine fwrite_std n _ f μ2 os2 c e (by reg_simp; exact e0) (by reg_simp; exact e3) hW2
    (by reg_simp; rw [e2]; exact hs1.mono (by omega)) (by reg_simp; exact .inr h22) 9 (by reg_simp; rfl)
    (by reg_simp; exact hB1) (by reg_simp; exact hB2) ?_
  intro x3 μ3 os3 hc3 hW3 hF3 hK3
  reg_simp; simp only [BitVec.reduceNot, BitVec.reduceAnd]
  reg_simp at hF3
  rw [e2] at hF3
  have f0 : x3 0 = 0 := by rw [hc3 0 (by decide)]; simp [updX, e0]
  have f2 : x3 2 = x 2 + 18446744073709551504#64 := by rw [hc3 2 (by decide)]; simp [updX, e2]
  have f3 : x3 3 = gpAddr := by rw [hc3 3 (by decide)]; simp [updX, e3]
  have f9 : x3 9 = x 10 := by rw [hc3 9 (by decide)]; simp [updX, e9]
  have hfo := (hW.std.fp (.inl h1)).1
  have hfe2 := (hW2.std.fp (.inr h22)).1
  have hF13 : Frame μ1 μ3 (ErrFoot (x 2 + 18446744073709551504#64)) :=
    (hF2.mono fun a h => ioFoot_err (hs1.mono (by omega)) hfo h).trans
      (hF3.mono fun a h => ioFoot_err (hs1.mono (by omega)) hfe2 h)
  have hF03 : Frame μ μ3 (ErrFoot (x 2)) :=
    (hF1.mono fun a h => by unfold InR at h; unfold ErrFoot; bv_omega).trans
      (hF13.mono fun a h => by unfold ErrFoot at *; bv_omega)
  have hK03 : KeepPerm μ μ3 := hK1.trans (hK2.trans hK3)
  have hD3' := hW3.data; unfold dataLo dataLen at hD3'
  have st : ∀ {j : Nat} {v : BitVec 64}, j + 8 ≤ 112 → μ1.load (x 2 + 18446744073709551504#64 + BitVec.ofNat 64 j) 8 = some v →
      μ3.load (x 2 + 18446744073709551504#64 + BitVec.ofNat 64 j) 8 = some v := fun {j} {_} hj h =>
    hF13.load h fun i hi h' => by unfold ErrFoot at h'; bv_omega
  have l8 : μ3.load (x 2 + 18446744073709551504#64 + 8#64) 8 = some (x 2 + 18446744073709551504#64 + 56#64) :=
    st (j := 8) (by omega) (by simp only [μ1]; mem_simp hD')
  wp_step
  rotate_left
  · rw [f2]; rw_pre hD3'
  rw [f2, l8, Option.getD_some]
  obtain ⟨po3, pe3, -, h33, -⟩ := hW3.std
  wp_step
  rotate_left
  · rw [f3]; rw_pre hD3'
  rw [f3, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, h33, Option.getD_some]
  wp_step; wp_step
  obtain ⟨hfe3, hpos3, hout3⟩ := hW3.std.fp (.inr h33)
  have hfe3' := hfe3; unfold FilePtr at hfe3'
  have hT := rdTo_err (fp := pe3) (o' := x 2 + 18446744073709551504#64 + 18446744073709551568#64)
    (sp' := x 2 + 18446744073709551504#64) hF03 hK03 (fun _ h => h) (by bv_omega) hfe3 (by bv_omega) (by bv_omega)
  have hB3 : Bytes μ3 (x 10) (fs ++ [0]) :=
    hB.frame hF03 hK03 fun i hi h => errSink.byte hR i (by simpa using hi) h
  have hV3 : FmtV (fileSink pe3 (x 2 + 18446744073709551504#64 + 18446744073709551568#64)) μ3
      (x 2 + 18446744073709551504#64) fs (x 2 + 18446744073709551504#64 + 56#64) m := by
    refine hV.toV hT ⟨by bv_omega, fun j l hjl => ?_, fun i hi => ?_⟩
    · simp at hjl
      have ha : (x 2 + 18446744073709551504#64 + 56#64 + BitVec.ofNat 64 j).toNat = (x 2).toNat - 56 + j := by bv_omega
      have hW := hD3'.sub (b := x 2 + 18446744073709551504#64 + 56#64 + BitVec.ofNat 64 j) (m := l)
        (by rw [ha]; bv_omega) (by rw [ha]; bv_omega)
      refine ⟨hW.1, hW.2.1, ⟨?_, ?_, fun _ => ?_, fun h0 => absurd h0 (by simp only [fileSink]; bv_omega)⟩, ?_⟩ <;>
        simp only [AboveSp, Disj, eStatic, fileSink] <;> rw [ha] <;> bv_omega
    · simp at hi
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      · rw [show x 2 + 18446744073709551504#64 + 56#64 + BitVec.ofNat 64 (8 * 0) = x 2 + 18446744073709551504#64 + BitVec.ofNat 64 56 by bv_omega]
        exact st (by omega) (by simp only [μ1]; mem_simp hD'; rfl)
      · rw [show x 2 + 18446744073709551504#64 + 56#64 + BitVec.ofNat 64 (8 * 1) = x 2 + 18446744073709551504#64 + BitVec.ofNat 64 64 by bv_omega]
        exact st (by omega) (by simp only [μ1]; mem_simp hD'; rfl)
      · rw [show x 2 + 18446744073709551504#64 + 56#64 + BitVec.ofNat 64 (8 * 2) = x 2 + 18446744073709551504#64 + BitVec.ofNat 64 72 by bv_omega]
        exact st (by omega) (by simp only [μ1]; mem_simp hD'; rfl)
      · rw [show x 2 + 18446744073709551504#64 + 56#64 + BitVec.ofNat 64 (8 * 3) = x 2 + 18446744073709551504#64 + BitVec.ofNat 64 80 by bv_omega]
        exact st (by omega) (by simp only [μ1]; mem_simp hD'; rfl)
      · rw [show x 2 + 18446744073709551504#64 + 56#64 + BitVec.ofNat 64 (8 * 4) = x 2 + 18446744073709551504#64 + BitVec.ofNat 64 88 by bv_omega]
        exact st (by omega) (by simp only [μ1]; mem_simp hD'; rfl)
      · rw [show x 2 + 18446744073709551504#64 + 56#64 + BitVec.ofNat 64 (8 * 5) = x 2 + 18446744073709551504#64 + BitVec.ofNat 64 96 by bv_omega]
        exact st (by omega) (by simp only [μ1]; mem_simp hD'; rfl)
      · rw [show x 2 + 18446744073709551504#64 + 56#64 + BitVec.ofNat 64 (8 * 6) = x 2 + 18446744073709551504#64 + BitVec.ofNat 64 104 by bv_omega]
        exact st (by omega) (by simp only [μ1]; mem_simp hD'; rfl)
  refine vfprintf_spec n _ f μ3 os3 fs m (by reg_simp; exact f0) hW3.data hW3.text (by reg_simp; rw [f2]; exact hs1)
    (by reg_simp; exact hfe3) (by reg_simp; exact hpos3) (by reg_simp; exact hout3) (by reg_simp; rw [f9]; exact hB3)
    (by simp only [vsp]; reg_simp; rw [f2, f9]; exact (hT _ _ hR).1) hnz (by simp only [vsp]; reg_simp; rw [f2]; exact hV3) ?_
  intro x4 f4 μ4 os4 hf4 hc4 hF4 hK4 ht4 hpos4 hfs4 hfds4
  reg_simp; simp only [BitVec.reduceNot, BitVec.reduceAnd]
  reg_simp at hF4 hpos4
  rw [f2] at hF4
  have g0 : x4 0 = 0 := by rw [hc4 0 (by decide)]; simp [updX, f0]
  have g2 : x4 2 = x 2 + 18446744073709551504#64 := by rw [hc4 2 (by decide)]; simp [updX, f2]
  have g3 : x4 3 = gpAddr := by rw [hc4 3 (by decide)]; simp [updX, f3]
  have hW4 : World μ4 os4 c e := hW3.io (.inr h33) hs1 hF4 (fun a h => h) hK4 ht4 hpos4 hfds4
  obtain ⟨po4, pe4, -, h44, -⟩ := hW4.std
  have hD4' := hW4.data; unfold dataLo dataLen at hD4'
  wp_step
  rotate_left
  · rw [g3]; rw_pre hD4'
  rw [g3, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, h44, Option.getD_some]
  wp_step; wp_step
  refine fputc_std n _ f4 μ4 os4 c e (by reg_simp; exact g0) hW4 (by reg_simp; rw [g2]; exact hs1.mono (by omega))
    (by reg_simp; exact .inr h44) ?_
  intro x5 μ5 os5 hc5 hW5 _ _
  reg_simp; simp only [BitVec.reduceNot, BitVec.reduceAnd]
  wp_step; wp_step
  exact libc_exit_spec n _ f4 μ5 os5 (by simp [updX]; rw [hc5 0 (by decide)]; simp [updX, g0])
    (by simp [updX]; rw [hc5 3 (by decide)]; simp [updX, g3]) hW5.data hW5.text
    (by simp [updX]; rw [hc5 2 (by decide)]; simp [updX, g2]; exact hs1.mono (by omega)) hW5.std.streams

/-! ## Values and `mk_number` -/

/-- A number value: a double (tag below `0xFFF9`) or a boxed int32. -/
def IsNum (v : BitVec 64) : Prop := v < 0xFFF9000000000000#64 ∨ v >>> 48 = 0xFFF9#64

/-- The callee-saved FP registers `fs0..fs11` are preserved. -/
def FKeep (f f' : Nat → BitVec 64) : Prop := ∀ r, (r = 8 ∨ r = 9 ∨ (18 ≤ r ∧ r ≤ 27)) → f' r = f r

def mkNumberAddr : Addr := &mk_number#64

/-- Tail of `mk_number` at `&mk_number+0x40`: return `a5` unless it collides with the tag space. -/
theorem mkn_394 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (ra : BitVec 64) (hx0 : x 0 = 0)
    (hra : x 1 = ra) (k : ∀ x', Clobbers x x' callerSaved → IsNum (x' 10) →
      Wp n ⟨ra &&& 18446744073709551614#64, x', f, μ, os⟩) :
    Wp n ⟨&mk_number+0x40#64, x, f, μ, os⟩ := by
  subst hra
  wp_step; wp_step; wp_step; wp_step
  by_cases hc : x 15 < 18446744073709551609#64 <<< 48#6
  · simp only [hc, not_true_eq_false, if_false]
    wp_step
    refine k _ ?_ (Or.inl ?_)
    · unfold callerSaved; clobbers
    · simpa [updX] using hc
  · simp only [hc, not_false_eq_true, if_true]
    wp_step; wp_step; wp_step
    refine k _ ?_ (Or.inl ?_)
    · unfold callerSaved; clobbers
    · simp [updX]

/-- Tail of `mk_number` at `&mk_number+0x74`: box the int32 in `a0`. -/
theorem mkn_3c8 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (ra : BitVec 64) (hx0 : x 0 = 0)
    (hra : x 1 = ra) (k : ∀ x', Clobbers x x' callerSaved → IsNum (x' 10) →
      Wp n ⟨ra &&& 18446744073709551614#64, x', f, μ, os⟩) :
    Wp n ⟨&mk_number+0x74#64, x, f, μ, os⟩ := by
  subst hra
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  refine k _ ?_ (Or.inr ?_)
  · unfold callerSaved; clobbers
  · simp only [updX]
    simp
    bv_decide

theorem mk_number_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hD : RW μ dataLo dataLen)
    (k : ∀ x' f', Clobbers x x' callerSaved → FKeep f f' → IsNum (x' 10) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f', μ, os⟩) :
    Wp n ⟨mkNumberAddr, x, f, μ, os⟩ := by
  simp only [BitVec.reduceNot] at k
  have hD' := hD
  unfold dataLo dataLen at hD'
  have fkU : ∀ g v, FKeep f g → FKeep f (updF g 15 v) := by
    intro g v h r hr; simp only [updF]; rw [if_neg (by omega)]; exact h r hr
  have fkR : FKeep f f := fun _ _ => rfl
  unfold mkNumberAddr
  wp_step; wp_step
  rotate_left
  · rw_pre hD'
  wp_step; wp_step
  generalize (riscv_f64Le _ _).snd = b1
  cases b1 <;> simp only [Bool.false_eq_true, if_true, if_false] <;> wp_step
  · rw [if_pos (by decide)]
    -- not (lo ≤ v): NaN or below range
    wp_step; wp_step; wp_step; wp_step
    generalize (riscv_f64Eq _ _).snd = b2
    cases b2 <;> simp only [Bool.false_eq_true, if_true, if_false]
    · rw [if_neg (by decide)]
      wp_step
      refine k _ _ ?_ (by (repeat apply fkU) <;> exact fkR) (Or.inl ?_)
      · unfold callerSaved; clobbers
      · simp [updX]
    · rw [if_pos (by decide)]
      refine mkn_394 n _ _ μ os (x 1) (by simp [updX, hx0]) (by simp [updX])
        (fun x' hc hv => k x' _ (Clobbers.trans ?_ hc) (by (repeat apply fkU) <;> exact fkR) hv)
      unfold callerSaved; clobbers
  · rw [if_neg (by decide)]
    wp_step; wp_step
    rotate_left
    · rw_pre hD'
    wp_step; wp_step
    generalize (riscv_f64Le _ _).snd = b3
    cases b3 <;> simp only [Bool.false_eq_true, if_true, if_false]
    · rw [if_pos (by decide)]
      refine mkn_394 n _ _ μ os (x 1) (by simp [updX, hx0]) (by simp [updX])
        (fun x' hc hv => k x' _ (Clobbers.trans ?_ hc) (by (repeat apply fkU) <;> exact fkR) hv)
      unfold callerSaved; clobbers
    · rw [if_neg (by decide)]
      wp_step; wp_step; wp_step; wp_step; wp_step
      generalize (riscv_f64Eq _ _).snd = b4
      cases b4 <;> simp only [Bool.false_eq_true, if_true, if_false]
      · rw [if_pos (by decide)]
        refine mkn_394 n _ _ μ os (x 1) (by simp [updX, hx0]) (by simp [updX])
          (fun x' hc hv => k x' _ (Clobbers.trans ?_ hc) (by (repeat apply fkU) <;> exact fkR) hv)
        unfold callerSaved; clobbers
      · rw [if_neg (by decide)]
        wp_step
        split
        · refine mkn_3c8 n _ _ μ os (x 1) (by simp [updX, hx0]) (by simp [updX])
            (fun x' hc hv => k x' _ (Clobbers.trans ?_ hc) (by (repeat apply fkU) <;> exact fkR) hv)
          unfold callerSaved; clobbers
        · wp_step
          split
          · refine mkn_3c8 n _ _ μ os (x 1) (by simp [updX, hx0]) (by simp [updX])
              (fun x' hc hv => k x' _ (Clobbers.trans ?_ hc) (by (repeat apply fkU) <;> exact fkR) hv)
            unfold callerSaved; clobbers
          · refine mkn_394 n _ _ μ os (x 1) (by simp [updX, hx0]) (by simp [updX])
              (fun x' hc hv => k x' _ (Clobbers.trans ?_ hc) (by (repeat apply fkU) <;> exact fkR) hv)
            unfold callerSaved; clobbers

/-! ## `js_error` with a literal format -/

theorem FmtA.lits {s : Sink} {μ : Mem} {sp : Addr} (args : List (BitVec 64)) :
    ∀ l : List Byte, (∀ c ∈ l, c ≠ 37) → FmtA s μ sp l args l.length
  | [], _ => .nil args
  | c :: t, h => .lit c t args _ (h c (by simp)) (FmtA.lits args t fun d hd => h d (by simp [hd]))

/-- `js_error(fmt)` with a `%`-free format at `.rodata` offset `j`. -/
theorem js_error_lit (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hsp : SpOk 1360 (x 2))
    (j : Nat) (fs : List Byte) (hj : j + fs.length + 1 ≤ 18560)
    (hd : ∀ i < fs.length + 1, (fs ++ [0])[i]? = some (postText.getD (j + i) 0))
    (h0 : 0 ∉ fs) (hp : 37 ∉ fs) (ha : x 10 = &_etext#64 + BitVec.ofNat 64 j) :
    Wp n ⟨jsErrorAddr, x, f, μ, os⟩ := by
  have hst := rodata_cstring hW.text j fs hj hd h0
  have hr : DataRange (&_etext#64 + BitVec.ofNat 64 j) (fs.length + 1) := by
    unfold DataRange; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  rw [← ha] at hst hr
  have hb := hr; unfold DataRange at hb
  have hlo : &_etext ≤ (x 10).toNat ∧ (x 10).toNat + fs.length + 1 ≤ &_etext + 18560 := by
    rw [ha]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine js_error_spec n x f μ os c e hx0 hgp hW hsp fs fs.length (cstring_Bytes hst hr)
    ⟨hr, hst.1, ⟨?_, ?_, fun h => absurd rfl h, fun _ => ?_⟩, ?_⟩
    (fun c hc h => h0 (h ▸ hc)) (FmtA.lits _ fs fun c hc h => hp (h ▸ hc))
  all_goals simp only [AboveSp, Disj, errSink, eStatic]
  all_goals bv_omega

end JuicySteak.Image
