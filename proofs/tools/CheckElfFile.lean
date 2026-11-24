/-
Checks `proofs/SafeJIT/RV/ElfFile.lean` against the binary, byte for byte, so that the
dump script (`proofs/tools/elf2raw.py`) need not be trusted.  From the repository root:

  lake env lean --run proofs/tools/CheckElfFile.lean safejit-riscv64
-/
import SafeJIT.RV.ElfFile

open SafeJIT

def main (args : List String) : IO UInt32 := do
  let path := args.headD "safejit-riscv64"
  let bs ← IO.FS.readBinFile path
  let f := ElfFile.file.toArray
  if bs.size != f.size then
    IO.eprintln s!"{path}: {bs.size} bytes, ElfFile.file: {f.size}"
    return 1
  for i in [0:bs.size] do
    if f[i]!.toNat != bs[i]!.toNat then
      IO.eprintln s!"{path}: byte {i} is {bs[i]!}, in ElfFile.file {f[i]!}"
      return 1
  IO.println s!"{path}: all {bs.size} bytes agree with SafeJIT/RV/ElfFile.lean"
  return 0
