/-
The engine's runtime (`src/runtime.c`), proven safe on the binary.

`World μ os c e` collects the libc state every engine function relies on and
preserves: the data segment is read-write, the text segment is intact, the
allocator's arena is `[c, e)`, and `stdout`/`stderr` are valid output streams.
-/
import JuicySteak.Prog.Perror
import JuicySteak.Prog.Strtod
import JuicySteak.Prog.Vfprintf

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
  InR 0x40013000#64 0x160 a ∨ InR 0x4001e2e0#64 0x30 a ∨ InR 0x4001e330#64 0x11f40 a ∨
    InR stackLo 0x4000000 a ∨
    ((a.toNat < 0x40000000 ∨ stackTop.toNat ≤ a.toNat) ∧ ¬ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat))

theorem Frame.text' {μ μ' : Mem} {S : Addr → Prop} (h : textSegment.loaded μ) (hF : Frame μ μ' S)
    (hS : ∀ a, S a → a.toNat < 0x40000000 ∨ 0x400128f4 ≤ a.toNat) : textSegment.loaded μ' := by
  intro i hi
  have hv : textSegment.vaddr = 0x40000000#64 := rfl
  have hm : textSegment.memsz = 0x128f4 := rfl
  refine hF _ _ (h i hi) fun hs => ?_
  have := hS _ hs
  rw [hv] at this; rw [hm] at hi
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

theorem StdOk.frame {μ μ' : Mem} {os os' : OS} {S : Addr → Prop} (h : StdOk μ os)
    (hF : Frame μ μ' S) (hS : ∀ a, S a → a.toNat < 0x40013160 ∨ 0x4001e2e0 ≤ a.toNat)
    (hfds : os'.fds = os.fds) : StdOk μ' os' := by
  obtain ⟨po, pe, h1, h2, h3, h4, h5, ⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩, ho, he⟩ := h
  have h3' := h3; have h4' := h4; unfold FilePtr at h3' h4'
  have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ.load a m = some v →
      0x40013160 ≤ a.toNat → a.toNat + m ≤ 0x4001e2e0 → μ'.load a m = some v := fun h ha hb =>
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
    unfold EngineSafe InR stackLo stackTop at h1; rw [show stackTop.toNat = 0x44030ec0 from rfl] at h3
    unfold InR
    constructor <;> bv_omega
  std := h.std.frame hF (fun a ha => by have := hS a ha; unfold EngineSafe InR stackLo stackTop at this; bv_omega) hfds

/-- Output to `stdout` or `stderr` keeps `StdOk`. -/
theorem StdOk.io {μ μ' : Mem} {os os' : OS} {d : Nat} {sp fp : Addr} (h : StdOk μ os)
    (hfp : μ.load stdoutAddr 8 = some fp ∨ μ.load stderrAddr 8 = some fp) (hsp : SpOk d sp)
    (hF : Frame μ μ' (ioFoot d sp fp)) (hpos : PosOk μ' fp) (hfds : os'.fds = os.fds) :
    StdOk μ' os' := by
  obtain ⟨po, pe, h1, h2, h3, h4, h5, ⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩, ho, he⟩ := h
  have h3' := h3; have h4' := h4; unfold FilePtr at h3' h4'
  unfold SpOk at hsp
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp
  have hfp' : fp = po ∨ fp = pe := by
    rcases hfp with hfp | hfp
    · exact .inl (Option.some.inj (hfp.symm.trans h1))
    · exact .inr (Option.some.inj (hfp.symm.trans h2))
  have hff : 0x40013160 ≤ fp.toNat ∧ fp.toNat + 4120 ≤ 0x4001e268 := by
    rcases hfp' with rfl | rfl <;> omega
  have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, μ.load a m = some v →
      (∀ i < m, ¬ ioFoot d sp fp (a + BitVec.ofNat 64 i)) → μ'.load a m = some v := fun h hs =>
    hF.load h hs
  have h5' := h5; unfold FileSep at h5'
  refine ⟨po, pe, fr h1 ?_, fr h2 ?_, h3, h4, h5, ?_, ?_,
    ho.frame hF (fun i hi h' => by unfold ioFoot InR at h'; rcases hfp' with rfl | rfl <;> bv_omega) hfds,
    he.frame hF (fun i hi h' => by unfold ioFoot InR at h'; rcases hfp' with rfl | rfl <;> bv_omega) hfds⟩
  · intro i hi h'; unfold ioFoot InR stdoutAddr at h'; bv_omega
  · intro i hi h'; unfold ioFoot InR stderrAddr at h'; bv_omega
  · rcases hfp' with rfl | rfl
    · exact hpos
    · exact ⟨p, fr hp fun i hi h' => by unfold ioFoot InR at h'; bv_omega, hp'⟩
  · rcases hfp' with rfl | rfl
    · exact ⟨q, fr hq fun i hi h' => by unfold ioFoot InR at h'; bv_omega, hq'⟩
    · exact hpos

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
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  have hout := hA.out; have hle := hA.le
  rw [show stackTop.toNat = 0x44030ec0 from rfl] at hout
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

def xmallocAddr : Addr := 0x400082e8#64

/-- `World` after stack stores. -/
theorem World.stack {μ μ' : Mem} {os : OS} {c e sp : Addr} {d : Nat} (h : World μ os c e)
    (hsp : SpOk d sp) (hF : Frame μ μ' (InR (sp - BitVec.ofNat 64 d) d)) (hK : KeepPerm μ μ') :
    World μ' os c e :=
  h.frame hF hK (fun a ha => by
    unfold SpOk at hsp; unfold EngineSafe; right; right; right; left; unfold InR at *
    rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp
    rw [show stackLo = 0x40030ec0#64 from rfl]; bv_omega) rfl

/-- `World` after `malloc`. -/
theorem World.malloc {μ μ' : Mem} {os : OS} {c e c' e' sp p : Addr} {n : Nat} (h : World μ os c e)
    (hsp : MallocSp sp) (hM : MallocPost μ μ' sp c e c' e' n p) : World μ' os c' e' where
  data := hM.data
  text := hM.text
  alloc := hM.inv
  std := h.std.frame hM.frame (fun a ha => by
    have hout := h.alloc.out; have hle := h.alloc.le
    unfold MallocSp at hsp
    rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp
    rw [show stackTop.toNat = 0x44030ec0 from rfl] at hout
    unfold mallocFoot InR endAddr at ha; bv_omega) rfl

/-- `fwrite` to `stdout` or `stderr` keeps `World`. -/
theorem fwrite_std (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hsp : SpOk 128 (x 2))
    (h13 : μ.load stdoutAddr 8 = some (x 13) ∨ μ.load stderrAddr 8 = some (x 13)) (m : Nat) (hm : (x 11).toNat * (x 12).toNat = m)
    (hp : DataRange (x 10) m) (hrd : μ.readable (x 10) m)
    (hk : ∀ x' μ' os', Clobbers x x' callerSaved → World μ' os' c e →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩) :
    Wp n ⟨fwriteAddr, x, f, μ, os⟩ := by
  obtain ⟨po, pe, h1, h2, h3, h4, h5, hpo, hpe, ho, he⟩ := hW.std
  have hfp : FilePtr (x 13) ∧ PosOk μ (x 13) ∧ FileOut μ os (x 13) := by
    rcases h13 with h | h
    · rw [← Option.some.inj (h.symm.trans h1)] at h3 hpo ho; exact ⟨h3, hpo, ho⟩
    · rw [← Option.some.inj (h.symm.trans h2)] at h4 hpe he; exact ⟨h4, hpe, he⟩
  subst hm
  refine fwrite_spec n x f μ os hx0 hW.data hW.text hsp hfp.1 hfp.2.1 hfp.2.2 hp hrd ?_
  intro x' μ' os' hc hF hK ht hpos hfs hfds
  refine hk x' μ' os' hc ⟨hW.data.keep hK, ht, ?_, hW.std.io h13 hsp hF hpos hfds⟩
  refine hW.alloc.frame hF fun a ha _ => ?_
  have hout := hW.alloc.out; have hle := hW.alloc.le
  have h4' := hfp.1; unfold FilePtr at h4'; unfold SpOk at hsp
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp
  rw [show stackTop.toNat = 0x44030ec0 from rfl] at hout
  unfold ioFoot InR at ha; unfold InR endAddr; constructor <;> bv_omega

/-- The common out-of-memory exit: `fwrite("out of memory\n", 1, 14, stderr); exit(1)`,
entered at the `ld a3, stderr` with the 14-byte message address in `a0` after `pc + 4`. -/
theorem oom_exit (n : Nat) (pc : Addr) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hsp : SpOk 128 (x 2))
    (hpc : pc = 0x4000830c#64) :
    Wp n ⟨pc, x, f, μ, os⟩ := by
  subst hpc
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  obtain ⟨po, pe, h1, h2, -⟩ := hW.std
  wp_step
  rotate_left
  · rw [hgp]; rw_pre hD'
  rw [hgp, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, h2, Option.getD_some]
  iterate 5 wp_step
  obtain ⟨bs, hbl, hB⟩ := rodata_bytes hW.text 0x4000eb58#64 14 (by decide) (by decide)
  have hB1 := hB.1; have hB2 := hB.2.1; rw [hbl] at hB1 hB2
  refine fwrite_std n _ f μ os c e (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW
    (by reg_simp; exact hsp) (by reg_simp; exact .inr h2) 14 (by reg_simp; rfl)
    (by reg_simp; exact hB1) (by reg_simp; exact hB2) ?_
  intro x' μ' os' hc hW'
  reg_simp; simp only [BitVec.reduceNot, BitVec.reduceAnd]
  wp_step; wp_step
  exact libc_exit_spec n _ f μ' os' (by simp [updX]; rw [hc 0 (by decide)]; simp [updX, hx0])
    (by simp [updX]; rw [hc 3 (by decide)]; simp [updX, hgp]) hW'.data hW'.text
    (by simp [updX]; rw [hc 2 (by decide)]; simp [updX]; exact hsp.mono (by omega)) hW'.std.streams

theorem xmalloc_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hsp : SpOk 144 (x 2))
    (k : ∀ x' μ' c' e', Clobbers x x' callerSaved → World μ' os c' e' →
      APost μ μ' (x 2) 64 c e c' e' (if x 10 = 0 then 1 else (x 10).toNat) (x' 10) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨xmallocAddr, x, f, μ, os⟩ := by
  simp only [BitVec.reduceNot] at k
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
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
      Wp n ⟨0x400082f8#64, y, f, μ1, os⟩ := by
    intro y hy0 hy3 hy2 hy hy10
    wp_step
    apply malloc_spec n _ f μ1 os (by simp [hy0]) (by simpa) hW1.data hW1.text
      (by unfold MallocSp; reg_simp; rw [hy2]; rw [show stackLo.toNat = 0x40030ec0 from rfl,
        show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega) c e hW1.alloc
    intro x' μ' c' e' hc hM
    rw [show updX y 1 (1073775356#64) 2 = x 2 - 16 by simp [updX, hy2],
      show updX y 1 (1073775356#64) 10 = y 10 by simp [updX], hy10] at hM
    have hW' := hW1.malloc (by unfold MallocSp; rw [show stackLo.toNat = 0x40030ec0 from rfl,
        show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega) hM
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    pc_simp
    wp_step
    have hD2 := hW'.data
    unfold dataLo dataLen at hD2
    by_cases hq : x' 10 = 0
    · rw [if_pos hq]
      exact oom_exit n _ _ f μ' os c' e' (by reg_simp; exact hy0) (by reg_simp; exact hy3) hW'
        (by unfold SpOk; reg_simp; rw [hy2]; rw [show stackLo.toNat = 0x40030ec0 from rfl,
          show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega) rfl
    rw [if_neg hq]
    have hl2 : μ'.load (x 2 - 16 + 8#64) 8 = some (x 1) := by
      refine hM.frame.load (by rw [show x 2 - 16 + 8#64 = x 2 + 18446744073709551600#64 + 8#64 by bv_omega]; exact hl1) ?_
      intro i hi h
      have hout := hW1.alloc.out; have hle := hW1.alloc.le
      rw [show stackTop.toNat = 0x44030ec0 from rfl] at hout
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

def xreallocAddr : Addr := 0x4000832c#64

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
    rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp
    rw [show stackTop.toNat = 0x44030ec0 from rfl] at hout
    unfold reallocFoot InR endAddr at ha; bv_omega) rfl

/-- A live block survives writes to the stack. -/
theorem OldBlock.frame {μ μ' : Mem} {c e p : Addr} {m : Nat} {S : Addr → Prop} (h : OldBlock μ c e p m)
    (hF : Frame μ μ' S) (hK : KeepPerm μ μ')
    (hS : ∀ a, S a → stackLo.toNat ≤ a.toNat ∧ a.toNat < stackTop.toNat) : OldBlock μ' c e p m := by
  have hout := h.out; have hlo := h.lo
  rw [show stackTop.toNat = 0x44030ec0 from rfl] at hout
  refine { h with hdr := hF.load h.hdr fun i hi hs => ?_, rw := h.rw.keep hK }
  have := hS _ hs
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at this
  bv_omega

/-- The out-of-memory exit `xrealloc.part.0`. -/
theorem oom_part (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hsp : SpOk 144 (x 2)) :
    Wp n ⟨0x400080b4#64, x, f, μ, os⟩ := by
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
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
  obtain ⟨bs, hbl, hB⟩ := rodata_bytes hW1.text 0x4000eb58#64 14 (by decide) (by decide)
  have hB1 := hB.1; have hB2 := hB.2.1; rw [hbl] at hB1 hB2
  refine fwrite_std n _ f μ1 os c e (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW1
    (by reg_simp; unfold SpOk; rw [show stackLo.toNat = 0x40030ec0 from rfl,
      show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega) (by reg_simp; exact .inr h2') 14 (by reg_simp; rfl)
    (by reg_simp; exact hB1) (by reg_simp; exact hB2) ?_
  intro x' μ' os' hc hW'
  reg_simp; simp only [BitVec.reduceNot, BitVec.reduceAnd]
  wp_step; wp_step
  exact libc_exit_spec n _ f μ' os' (by simp [updX]; rw [hc 0 (by decide)]; simp [updX, hx0])
    (by simp [updX]; rw [hc 3 (by decide)]; simp [updX, hgp]) hW'.data hW'.text
    (by simp [updX]; rw [hc 2 (by decide)]; simp [updX]; unfold SpOk; rw [show stackLo.toNat = 0x40030ec0 from rfl,
      show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega) hW'.std.streams

/-- A live block's bytes survive writes to the stack. -/
theorem OldBlock.loadList_eq {μ μ' : Mem} {c e p : Addr} {m : Nat} {S : Addr → Prop} (h : OldBlock μ c e p m)
    (hF : Frame μ μ' S) (hS : ∀ a, S a → stackLo.toNat ≤ a.toNat ∧ a.toNat < stackTop.toNat) :
    μ'.loadList p m = μ.loadList p m := by
  have hout := h.out; have hlo := h.lo; have hlt := h.rw.1.lt
  rw [show stackTop.toNat = 0x44030ec0 from rfl] at hout
  symm; refine loadList_congr fun i hi => ?_
  obtain ⟨cc, hc, -⟩ := h.rw.2.1.2 (i + 16) (by omega)
  rw [show p - 16 + BitVec.ofNat 64 (i + 16) = p + BitVec.ofNat 64 i by bv_omega] at hc
  rw [hc, hF _ _ hc fun hs => ?_]
  have := hS _ hs
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at this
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
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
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
    unfold InR at ha; rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl]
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
      Wp n ⟨0x4000833c#64, y, f, μ1, os⟩ := by
    intro y hy0 hy3 hy2 hy hy10 hy11
    wp_step
    apply realloc_spec n _ f μ1 os (by simp [hy0]) (by simpa) hW1.data hW1.text
      (by unfold ReallocSp; reg_simp; rw [hy2]; rw [show stackLo.toNat = 0x40030ec0 from rfl,
        show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega) c e hW1.alloc m (by reg_simp; rw [hy10]; exact hold1)
    intro x' μ' c' e' hc hM
    rw [show updX y 1 (1073775424#64) 2 = x 2 - 16 by simp [updX, hy2],
      show updX y 1 (1073775424#64) 10 = x 10 by simp [updX, hy10],
      show updX y 1 (1073775424#64) 11 = y 11 by simp [updX], hy11] at hM
    have hW' := hW1.realloc (by unfold ReallocSp; rw [show stackLo.toNat = 0x40030ec0 from rfl,
        show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega) hM
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    pc_simp
    wp_step
    have hD2 := hW'.data
    unfold dataLo dataLen at hD2
    by_cases hq : x' 10 = 0
    · rw [if_pos hq]
      wp_step
      exact oom_part n _ f μ' os c' e' (by reg_simp; exact hy0) (by reg_simp; exact hy3) hW'
        (by unfold SpOk; reg_simp; rw [hy2]; rw [show stackLo.toNat = 0x40030ec0 from rfl,
          show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega)
    rw [if_neg hq]
    have hl2 : μ'.load (x 2 - 16 + 8#64) 8 = some (x 1) := by
      refine hM.frame.load (by rw [show x 2 - 16 + 8#64 = x 2 + 18446744073709551600#64 + 8#64 by bv_omega]; exact hl1) ?_
      intro i hi h
      have hout := hW1.alloc.out; have hle := hW1.alloc.le
      rw [show stackTop.toNat = 0x44030ec0 from rfl] at hout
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
      rw [show stackTop.toNat = 0x44030ec0 from rfl] at hout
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

end JuicySteak.Image
