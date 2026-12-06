/-
`x86sim`: run a static x86-64 ELF on the sail-x86 model, as the process
language `SafeJIT.X86` prescribes.

  lake exe x86sim [--trace] ELF [ARGS...]

Unverified test harness.  It answers every event the way `evStep` allows
(the same permission checks; any fault, mode change or failed assertion is
a crash) and implements each syscall by one of the outcomes `sysStep`
permits, using the host's files and stdin/stdout/stderr.  Registers and
memory use fast concrete representations instead of `Regs`/`Proc.Mem`.
-/
import SafeJIT.X86.Init
import SafeJIT.X86.InitRegs

open Sail Sail.ArchSem LeanX86
open SafeJIT.Proc (Perm)
open SafeJIT.X86

namespace X86Sim

/-! ## Registers -/

abbrev RegVal := (r : Register) × RegisterType r

/-- The register file, indexed by constructor; `none` is the arbitrary
power-on value. -/
abbrev RegFile := Array (Option RegVal)

def RegFile.get (f : RegFile) (r : Register) : RegisterType r :=
  match f[r.ctorIdx]?.join with
  | some ⟨r', v⟩ => if h : r' = r then h ▸ v else someRegs r
  | none => someRegs r

def RegFile.set (f : RegFile) (r : Register) (v : RegisterType r) : RegFile :=
  if r.ctorIdx < f.size then f.set! r.ctorIdx (some ⟨r, v⟩)
  else panic! s!"RegFile too small for register {r.ctorIdx}"

/-- Must exceed the number of `Register` constructors (163 at present). -/
def RegFile.empty : RegFile := .replicate 256 none

def RegFile.gpr (f : RegFile) (i : Nat) : BitVec 64 := (f.get .GPR)[i]!

def RegFile.setGpr (f : RegFile) (i : Nat) (v : BitVec 64) : RegFile :=
  f.set .GPR ((f.get .GPR).set! i v)

/-! ## Memory -/

def pageBits : Nat := 12
def pageSz : Nat := 4096

structure Page where
  perm : Perm
  /-- `none`: all zero (not yet written). -/
  data : Option ByteArray

abbrev SMem := Std.HashMap Nat Page

def SMem.page? (μ : SMem) (a : Nat) : Option Page := μ[a >>> pageBits]?

def SMem.byte (μ : SMem) (a : Nat) : Option (Perm × UInt8) :=
  (μ.page? a).map fun p => (p.perm, match p.data with
    | some d => d[a % pageSz]!
    | none => 0)

/-- All of `[a, a+n)` is mapped with `ok perm`. -/
def SMem.can (μ : SMem) (ok : Perm → Bool) (a n : Nat) : Bool :=
  a + n ≤ 2 ^ 64 && (List.range n).all fun i => match μ.page? (a + i) with
    | some p => ok p.perm
    | none => false

def SMem.load (μ : SMem) (a n : Nat) : Option Nat := Id.run do
  let mut v := 0
  for i in [0:n] do
    match μ.byte (a + i) with
    | some (_, b) => v := v ||| (b.toNat <<< (8 * i))
    | none => return none
  return some v

def SMem.storeByte (μ : SMem) (a : Nat) (b : UInt8) : SMem :=
  match μ.page? a with
  | none => μ
  | some p =>
    let d := p.data.getD (ByteArray.mk (.replicate pageSz 0))
    μ.insert (a >>> pageBits) { p with data := some (d.set! (a % pageSz) b) }

def SMem.store (μ : SMem) (a n v : Nat) : SMem := Id.run do
  let mut μ := μ
  for i in [0:n] do
    μ := μ.storeByte (a + i) (UInt8.ofNat (v >>> (8 * i)))
  return μ

def SMem.storeBytes (μ : SMem) (a : Nat) (bs : ByteArray) : SMem := Id.run do
  let mut μ := μ
  for i in [0:bs.size] do
    μ := μ.storeByte (a + i) bs[i]!
  return μ

def SMem.loadBytes (μ : SMem) (a n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    out := out.push ((μ.byte (a + i)).map (·.2) |>.getD 0)
  return out

def SMem.map (μ : SMem) (a n : Nat) (p : Perm) : SMem := Id.run do
  let mut μ := μ
  for pg in [a >>> pageBits : (a + n + pageSz - 1) >>> pageBits] do
    μ := μ.insert pg ⟨p, none⟩
  return μ

def SMem.cstring (μ : SMem) (a : Nat) : Option ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:4096] do
    match μ.byte (a + i) with
    | some (p, b) =>
      if !p.r then return none
      if b == 0 then return some out
      out := out.push b
    | none => return none
  return none

/-! ## Running the model -/

structure St where
  regs : RegFile
  mem : SMem

/-- Run a Sail computation to completion, answering each event as `evStep`
allows (or reporting why no answer exists), and each choice with its first
alternative.  With `exec`, register writes are unrestricted (`RegRun`). -/
partial def run {X : Type} (exec : Bool) (m : SailM X) (s : St) : Except String (X × St) :=
  match m with
  | .pure x => .ok (x, s)
  | .impure (.inr n) k =>
    if h : (show Nat from n) = 0 then .error "empty choice"
    else run exec (k ⟨0, by simp only at h ⊢; omega⟩) s
  | .impure (.inl (.error e)) _ => .error s!"Sail error: {match e with
      | .Exit => "exit" | .Unreachable => "unreachable" | .Assertion msg => s!"assertion: {msg}"
      | .OutOfMemoryRange a => s!"out of memory range {a}" | .User _ => "user exception"
      | _ => "other"}"
  | .impure (.inl (.ok o)) k =>
    match o, k with
    | .regRead r _, k => run exec (k (s.regs.get r)) s
    | .regWrite r _ v, k =>
      if exec then run exec (k ()) { s with regs := s.regs.set r v } else
      match r, v with
      | .fault_pending, b =>
        if b then .error "fault (exception)" else run exec (k ()) { s with regs := s.regs.set .fault_pending b }
      | .cur_cpl, c =>
        let c : RegisterType .cur_cpl := c
        if c = 3 then run exec (k ()) { s with regs := s.regs.set .cur_cpl c }
        else .error s!"CPL change to {c}"
      | .cur_mode, m =>
        let m : RegisterType .cur_mode := m
        if m == .LongMode then run exec (k ()) { s with regs := s.regs.set .cur_mode m } else .error "mode change"
      | .system_state, v =>
        let v : RegisterType .system_state := v
        if v == .SysRunning then run exec (k ()) { s with regs := s.regs.set .system_state v }
        else .error "system state change (HLT?)"
      | r, v => run exec (k ()) { s with regs := s.regs.set r v }
    | .memRead req, k =>
      let a := req.pa.toNat
      let n := req.size
      let ok := if akIfetch req.accessKind then Perm.x else Perm.r
      if s.mem.can ok a n then
        match s.mem.load a n with
        | some w => run exec (k (.ok (BitVec.ofNat (8 * n) w, 0))) s
        | none => .error s!"unmapped read at {a}"
      else .error s!"segfault: read of {n} bytes at {Nat.toDigits 16 a |> String.ofList}"
    | .memWrite req w _, k =>
      let a := req.pa.toNat
      let n := req.size
      if s.mem.can (fun p => p.r && p.w) a n then
        run exec (k (.ok ())) { s with mem := s.mem.store a n w.toNat }
      else .error s!"segfault: write of {n} bytes at {Nat.toDigits 16 a |> String.ofList}"
    | .getCycleCount, k => run exec (k (0 : Nat)) s
    | .memWriteAnnounce _, k | .barrier _, k | .cacheOp _, k | .tlbOp _, k | .clockCycle, k
    | .translationStart _, k | .translationEnd _, k | .archException _, k | .returnException, k
    | .printMessage _, k => run exec (k ()) s

/-! ## The kernel -/

inductive Fd where
  | input | out (n : Nat) | file (cs : ByteArray) (off : Nat)

structure Kern where
  fds : Std.HashMap Nat Fd
  /-- Next mmap address (allocating downwards). -/
  mmapTop : Nat

def userTop : Nat := 2 ^ 47 - pageSz
def ENOENT : Nat := 2
def EBADF : Nat := 9
def EINVAL : Nat := 22
def errno (e : Nat) : BitVec 64 := -(BitVec.ofNat 64 e)

inductive SysRes where
  | ret (r : BitVec 64) (s : St) (k : Kern)
  | exit (code : UInt8)

def roundPage (n : Nat) : Nat := (n + pageSz - 1) / pageSz * pageSz

def syscall (s : St) (k : Kern) : IO SysRes := do
  let nr := (s.regs.gpr 0).toNat
  let a i := (sysArg (fun r => s.regs.get r) i)
  match nr with
  | 60 | 231 => return .exit (a 0).toNat.toUInt8
  | 1 => -- write
    let fd := (a 0).toNat; let buf := (a 1).toNat; let len := (a 2).toNat
    match k.fds[fd]? with
    | some (.out n) =>
      unless s.mem.can Perm.r buf len do throw (.userError "write: unreadable buffer")
      let bs := s.mem.loadBytes buf len
      if n == 1 then (← IO.getStdout).write bs; (← IO.getStdout).flush
      else (← IO.getStderr).write bs
      return .ret (BitVec.ofNat 64 len) s k
    | _ => throw (.userError s!"write to fd {fd}")
  | 0 => -- read
    let fd := (a 0).toNat; let buf := (a 1).toNat; let len := (a 2).toNat
    unless s.mem.can Perm.w buf len do throw (.userError "read: unwritable buffer")
    match k.fds[fd]? with
    | some .input =>
      let bs ← (← IO.getStdin).read len.toUSize
      return .ret (BitVec.ofNat 64 bs.size) { s with mem := s.mem.storeBytes buf bs } k
    | some (.file cs off) =>
      let bs := cs.extract off (off + len)
      return .ret (BitVec.ofNat 64 bs.size) { s with mem := s.mem.storeBytes buf bs }
        { k with fds := k.fds.insert fd (.file cs (off + bs.size)) }
    | _ => throw (.userError s!"read from fd {fd}")
  | 257 => -- openat
    unless a 0 == -100 && (a 2).toNat == 0 do throw (.userError "openat: unsupported flags")
    let some p := s.mem.cstring (a 1).toNat | throw (.userError "openat: bad path")
    let path := String.fromUTF8! p
    match ← (IO.FS.readBinFile path).toBaseIO with
    | .ok cs =>
      let fd := (List.range 1024).find? (fun i => !k.fds.contains i) |>.getD 1024
      return .ret (BitVec.ofNat 64 fd) s { k with fds := k.fds.insert fd (.file cs 0) }
    | .error _ => return .ret (errno ENOENT) s k
  | 3 => return .ret 0 s { k with fds := k.fds.erase (a 0).toNat }
  | 8 => -- lseek
    let fd := (a 0).toNat
    match k.fds[fd]? with
    | some (.file cs off) =>
      let base : Int := match (a 2).toNat with | 0 => 0 | 1 => off | _ => cs.size
      let n := base + (a 1).toInt
      if n < 0 then return .ret (errno EINVAL) s k
      return .ret (BitVec.ofInt 64 n) s { k with fds := k.fds.insert fd (.file cs n.toNat) }
    | _ => throw (.userError "lseek on non-file")
  | 9 => -- mmap
    unless a 0 == 0 && (a 3).toNat == 0x22 && a 4 == -1 && a 5 == 0 do
      throw (.userError "mmap: unsupported arguments")
    let len := roundPage (a 1).toNat
    let base := k.mmapTop - len
    return .ret (BitVec.ofNat 64 base)
      { s with mem := s.mem.map base len (Perm.ofProt (a 2)) } { k with mmapTop := base }
  | 10 => -- mprotect
    let base := (a 0).toNat; let len := roundPage (a 1).toNat
    unless base % pageSz == 0 && s.mem.can (fun _ => true) base len do
      throw (.userError "mprotect of unmapped memory")
    let mut μ := s.mem
    for pg in [base >>> pageBits : (base + len) >>> pageBits] do
      if let some p := μ[pg]? then μ := μ.insert pg { p with perm := Perm.ofProt (a 2) }
    return .ret 0 { s with mem := μ } k
  | 11 => -- munmap
    let base := (a 0).toNat; let len := roundPage (a 1).toNat
    unless base % pageSz == 0 && s.mem.can (fun _ => true) base len do
      throw (.userError "munmap of unmapped memory")
    let mut μ := s.mem
    for pg in [base >>> pageBits : (base + len) >>> pageBits] do μ := μ.erase pg
    return .ret 0 { s with mem := μ } k
  | 228 => -- clock_gettime
    let tp := (a 1).toNat
    unless s.mem.can Perm.w tp 16 do throw (.userError "clock_gettime: bad buffer")
    let ns ← IO.monoNanosNow
    let v := (ns / 1000000000) ||| ((ns % 1000000000) <<< 64)
    return .ret 0 { s with mem := s.mem.store tp 16 v } k
  | _ => throw (.userError s!"unsupported syscall {nr}")

/-! ## Loading -/

def u (bs : ByteArray) (off n : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [0:n] do v := v ||| (bs[off + i]!.toNat <<< (8 * i))
  return v

/-- Map the `PT_LOAD` segments of a static ELF64; returns the entry point. -/
def loadElf (bs : ByteArray) (μ : SMem) : Except String (Nat × SMem) := do
  unless bs.size ≥ 64 && u bs 0 4 == 0x464c457f && bs[4]! == 2 && u bs 18 2 == 62 do
    throw "not an x86-64 ELF64 file"
  let entry := u bs 24 8; let phoff := u bs 32 8
  let phentsize := u bs 54 2; let phnum := u bs 56 2
  let mut μ := μ
  for i in [0:phnum] do
    let ph := phoff + i * phentsize
    if u bs ph 4 == 1 then
      let flags := u bs (ph + 4) 4; let off := u bs (ph + 8) 8; let va := u bs (ph + 16) 8
      let filesz := u bs (ph + 32) 8; let memsz := u bs (ph + 40) 8
      let perm : Perm := ⟨flags &&& 4 != 0, flags &&& 2 != 0, flags &&& 1 != 0⟩
      μ := μ.map va memsz perm
      μ := μ.storeBytes va (bs.extract off (off + filesz))
  return (entry, μ)

def stackHi : Nat := 0x7ffffffff000
def stackSize : Nat := 1024 * 1024

/-- The initial stack: strings at the top, then the `StackFrame`. -/
def setupStack (μ : SMem) (argv : List String) : Nat × SMem := Id.run do
  let lo := stackHi - stackSize
  let mut μ := μ.map lo stackSize ⟨true, true, false⟩
  let mut p := stackHi
  let mut ptrs := #[]
  for s in argv.reverse do
    let b := s.toUTF8.push 0
    p := p - b.size
    μ := μ.storeBytes p b
    ptrs := ptrs.push p
  ptrs := ptrs.reverse
  let frame := 8 * (argv.length + 2)
  let sp := (p - frame) / 16 * 16
  μ := μ.store sp 8 argv.length
  for h : i in [0:ptrs.size] do μ := μ.store (sp + 8 * (i + 1)) 8 ptrs[i]
  μ := μ.store (sp + 8 * (argv.length + 1)) 8 0
  return (sp, μ)

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

partial def loop (trace : Bool) (s : St) (k : Kern) (n : Nat) : IO (UInt8 × Nat) := do
  let rip := (s.regs.get .RIP).toNat
  if trace then IO.eprintln s!"[{n}] rip={hex rip}"
  if s.mem.can Perm.x rip 2 && s.mem.load rip 2 == some 0x050F then
    unless s.regs.get .TF == 0 do throw (.userError "syscall with TF set")
    match ← syscall s k with
    | .exit c => return (c, n + 1)
    | .ret r s' k' =>
      let regs := ((s'.regs.setGpr 0 r).setGpr 1 (BitVec.ofNat 64 (rip + 2))).setGpr 11 0
      loop trace { s' with regs := regs.set .RIP (BitVec.ofNat 64 (rip + 2)) } k' (n + 1)
  else
    match run false cycle s with
    | .ok ((), s') => loop trace s' k (n + 1)
    | .error e => throw (.userError s!"crash at rip={hex rip} after {n} instructions: {e}")

end X86Sim

open X86Sim in
def main (args : List String) : IO UInt32 := do
  let (trace, args) := match args with
    | "--trace" :: rest => (true, rest) | _ => (false, args)
  let elf :: _ := args | IO.eprintln "usage: x86sim [--trace] ELF [ARGS...]"; return 2
  let bs ← IO.FS.readBinFile elf
  let (entry, μ) ← IO.ofExcept (loadElf bs {})
  let (sp, μ) := setupStack μ args
  let st : St := { regs := RegFile.empty, mem := μ }
  let st ← IO.ofExcept (run true (execProg (BitVec.ofNat 64 entry) (BitVec.ofNat 64 sp)) st |>.map (·.2))
  let k : Kern := { fds := Std.HashMap.ofList [(0, .input), (1, .out 1), (2, .out 2)],
                    mmapTop := 0x7f0000000000 }
  let t0 ← IO.monoMsNow
  let (code, n) ← loop trace st k 0
  let t1 ← IO.monoMsNow
  IO.eprintln s!"[x86sim] exit {code} after {n} instructions, {t1 - t0} ms"
  return code.toUInt32
