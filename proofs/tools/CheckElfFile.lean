/-
Checks `SafeJIT/ElfFile.lean` against the binary, byte for byte, so that the
dump script (`tools/elf2raw.py`) need not be trusted.  From `proofs/`:

  lake env lean --run tools/CheckElfFile.lean ../safejit
-/
import SafeJIT.ElfFile

open SafeJIT

def main (args : List String) : IO UInt32 := do
  let path := args.headD "../safejit"
  let bs ← IO.FS.readBinFile path
  let f := ElfFile.file.toArray
  if bs.size != f.size then
    IO.eprintln s!"{path}: {bs.size} bytes, ElfFile.file: {f.size}"
    return 1
  for i in [0:bs.size] do
    if f[i]!.toNat != bs[i]!.toNat then
      IO.eprintln s!"{path}: byte {i} is {bs[i]!}, in ElfFile.file {f[i]!}"
      return 1
  IO.println s!"{path}: all {bs.size} bytes agree with SafeJIT/ElfFile.lean"
  return 0
