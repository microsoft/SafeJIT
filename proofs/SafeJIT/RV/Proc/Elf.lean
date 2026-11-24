/-
The ELF64 loader semantics: what a static executable file means.

The top-level theorem is stated over the binary's bytes (`SafeJIT/RV/ElfFile.lean`)
read through this file, so this file is part of the trusted base.  It follows the
ELF64 specification and what Linux's `load_elf_binary` does for a static,
non-PIE executable:

* the entry point is `e_entry`;
* every `PT_LOAD` program header loads the `p_filesz` file bytes at `p_offset` to
  `p_vaddr`, zero-filled up to `p_memsz`, with the protection of `p_flags`;
* the other program headers do not affect memory (`Wf` excludes `PT_INTERP`, which
  would make Linux run an interpreter instead).

`Wf` collects what the loader checks, and what makes `Proc.Init` satisfiable:
the segments lie in the file, do not wrap around, and do not overlap.
-/
import SafeJIT.RV.Proc.Init

namespace SafeJIT.Proc.Elf

/-- The little-endian bytes of the `k`-byte words `ws`. -/
def bytesOf (k : Nat) (ws : List Nat) : List Byte :=
  ws.flatMap fun w => (List.range k).map fun i => BitVec.ofNat 8 (w >>> (8 * i))

/-! The readers are parametric in the byte at each offset (`get`), so that
`SafeJIT/RV/ElfCheck.lean` can evaluate them over a fast lookup of the same bytes. -/

/-- The little-endian unsigned integer of the `n` bytes at offset `off`. -/
def rdWith (get : Nat → Byte) (off n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => (get (off + i)).toNat + 256 * acc) 0

/-- A program header (the fields that matter). -/
structure Phdr where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat
  deriving DecidableEq, Repr

/-- Program header `i`: `e_phentsize` bytes each from `e_phoff`. -/
def phdrWith (get : Nat → Byte) (i : Nat) : Phdr :=
  let a := rdWith get 0x20 8 + rdWith get 0x36 2 * i
  { type := rdWith get a 4, flags := rdWith get (a + 4) 4, offset := rdWith get (a + 8) 8,
    vaddr := rdWith get (a + 16) 8, filesz := rdWith get (a + 32) 8,
    memsz := rdWith get (a + 40) 8 }

/-- The `e_phnum` program headers. -/
def phdrsWith (get : Nat → Byte) : List Phdr :=
  (List.range (rdWith get 0x38 2)).map (phdrWith get)

/-- Byte `i` of the file `f` (0 past its end). -/
def byte (f : List Byte) (i : Nat) : Byte := f.getD i 0

def rd (f : List Byte) : Nat → Nat → Nat := rdWith (byte f)
def phdrs (f : List Byte) : List Phdr := phdrsWith (byte f)

def PT_LOAD : Nat := 1
def PT_INTERP : Nat := 3

/-- The `PT_LOAD` headers, in file order. -/
def loads (f : List Byte) : List Phdr := (phdrs f).filter (·.type == PT_LOAD)

/-- The protection of a segment: `PF_R = 4`, `PF_W = 2`, `PF_X = 1`. -/
def Phdr.perm (p : Phdr) : Perm := ⟨p.flags.testBit 2, p.flags.testBit 1, p.flags.testBit 0⟩

/-- The segment a `PT_LOAD` header loads. -/
def Phdr.segment (f : List Byte) (p : Phdr) : Segment where
  vaddr := BitVec.ofNat 64 p.vaddr
  memsz := p.memsz
  data := (f.drop p.offset).take p.filesz
  perm := p.perm

/-- **The entry point.** -/
def entry (f : List Byte) : Addr := BitVec.ofNat 64 (rd f 0x18 8)

/-- **The loaded segments.** -/
def segments (f : List Byte) : List Segment := (loads f).map (Phdr.segment f)

/-- **A well-formed static RISC-V executable**, as `load_elf_binary` accepts it. -/
structure Wf (f : List Byte) : Prop where
  /-- `ELFMAG`, `ELFCLASS64`, `ELFDATA2LSB`, `EV_CURRENT` -/
  ident : f.take 7 = [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1]
  /-- `ET_EXEC`: not position independent -/
  type : rd f 0x10 2 = 2
  /-- `EM_RISCV` -/
  machine : rd f 0x12 2 = 243
  phentsize : rd f 0x36 2 = 56
  phdrs_in_file : rd f 0x20 8 + 56 * rd f 0x38 2 ≤ f.length
  /-- statically linked: no interpreter -/
  no_interp : ∀ p ∈ phdrs f, p.type ≠ PT_INTERP
  in_file : ∀ p ∈ loads f, p.offset + p.filesz ≤ f.length
  filesz_le : ∀ p ∈ loads f, p.filesz ≤ p.memsz
  no_wrap : ∀ p ∈ loads f, p.vaddr + p.memsz ≤ 2 ^ 64
  /-- `mmap` maps file pages: offset and address agree modulo the page size -/
  congruent : ∀ p ∈ loads f, p.offset % 4096 = p.vaddr % 4096
  /-- in ascending address order (as the ELF specification requires) and disjoint -/
  disjoint : (loads f).Pairwise fun p q => p.vaddr + p.memsz ≤ q.vaddr

end SafeJIT.Proc.Elf
