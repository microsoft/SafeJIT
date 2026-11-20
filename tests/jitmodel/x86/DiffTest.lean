import SafeJITX86.Jit.Model

/-! Differential test of the JIT model against `jit_compile`: reads the `JITDT` dump of
`safejit-dt` (see `run.sh`) and checks that the x86 `compile` (`proofs/x86/SafeJITX86/Jit/Model.lean`) produces the same code, pc map and
failure flag for every compilation. -/

open SafeJIT SafeJIT.Sep SafeJIT.X86.Jit

def nums (l : String) : List Int :=
  ((l.splitOn " ").drop 2).filterMap String.toInt?

def field (ls : List String) (k : String) : List Int :=
  match ls.find? (·.startsWith s!"JITDT {k}") with
  | some l => nums l
  | none => []

def check (n : Nat) (blk : List String) (helpers globals : BitVec 64) : IO Bool := do
  let hdr := field blk "begin"
  let [nlocals, nconsts, maxStack, _] := hdr | throw (IO.userError "bad header")
  let fc : FnCode :=
    { code := (field blk "code").map (BitVec.ofInt 8), depth := (field blk "depth").map (BitVec.ofInt 16),
      nlocals := nlocals.toNat, nconsts := nconsts.toNat, maxStack := maxStack.toNat }
  let i : JIn :=
    { fc, consts := (field blk "consts").map (BitVec.ofInt 64),
      tgts := (field blk "tgts").map (BitVec.ofInt 8), fb := (field blk "fb").map (BitVec.ofInt 8),
      helpers, globals, ics := BitVec.ofInt 64 ((field blk "ics").headD 0),
      lf := (field blk "lf").map (BitVec.ofInt 64) }
  let r := compile i
  let buf := (field blk "buf").map Int.toNat
  let ok := r.buf.map (·.toNat) == buf ∧ r.pcMap == field blk "pcmap" ∧
    r.failed == (field blk "failed" == [1])
  unless ok do
    IO.println s!"MISMATCH in compilation {n}: failed {r.failed} vs {field blk "failed"}"
    let mb := r.buf.map (·.toNat)
    match (List.range (max mb.length buf.length)).find? (fun k => mb[k]? != buf[k]?) with
    | some k => IO.println s!"  first buf difference at {k}: model {mb[k]?} C {buf[k]?}"
    | none => IO.println s!"  pcmap model {r.pcMap} C {field blk "pcmap"}"
  return ok

def main (args : List String) : IO UInt32 := do
  let [file, h, g] := args | throw (IO.userError "usage: DiffTest dump helpers globals")
  let ls := (← IO.FS.lines file).toList.filter (·.startsWith "JITDT ")
  let mut blocks : List (List String) := []
  let mut cur : List String := []
  for l in ls do
    cur := cur ++ [l]
    if l == "JITDT end" then blocks := blocks ++ [cur]; cur := []
  let mut bad := 0
  let mut n := 0
  for b in blocks do
    unless ← check n b (BitVec.ofNat 64 h.toNat!) (BitVec.ofNat 64 g.toNat!) do bad := bad + 1
    n := n + 1
  IO.println s!"{n} compilations, {bad} mismatches"
  return if bad = 0 ∧ n > 0 then 0 else 1
