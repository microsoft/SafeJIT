import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.StrEq
import SafeJIT.RV.Sep.Intf.BinopS
import SafeJIT.Sep.Model.Main

/-! The interface of `SafeJIT.Sep.Main`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-! ## `usage` -/

/-- `usage(argv0)` (`40007fc0`): print the usage text to `stderr` and `exit(2)`. -/
spec_theorem usage_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm pa : Perm} {s : List Byte}
    {dq dq' : DFrac} {thr md : BitVec 32}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1344 ≤ (x 2).toNat)
    (hpm : pm.r = true) (hpa : pa.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ roImg pm -∗ □ argv0 (x 10) pa s -∗ slots (x 2 - 1344) 168 -∗
      ptsN &opt+0x4#64 dq rwPerm 4 thr -∗ ptsN &opt+0x8#64 dq' rwPerm 4 md -∗ rtWorld -∗ Φ 2 -∗
      WP (AExpr.run ⟨&usage#64, x, f⟩) {{ Φ }}

/-! ## Option parsing -/

theorem ro_cstr {pm : Perm} (j : Nat) (s : List Byte) (a : Addr) (ha : &_etext#64 + BitVec.ofNat 64 j = a)
    (h : (postText.drop j).take (s.length + 1) = s ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ s) :
    roImg pm ⊢ cstrQ a .discard pm s := by
  unfold cstrQ; iintro H; isplitr; · ipureintro; exact h0
  rw [← ha]; iapply roImg_str j s h hj; iexact H
/-- The options `main` writes: `opt.jit`, `opt.jit_threshold`, `opt.max_deopts`,
`opt.trace_jit`, `opt.dump_jit` and `opt.dump_bytecode`. -/
def optSt : IP := iprop(∃ (b : BitVec (8 * 1)) (thr md : BitVec (8 * 4)) (tj dj db : BitVec (8 * 1)),
  ptsN &opt#64 (.own 1) rwPerm 1 b ∗ ptsN &opt+0x4#64 (.own 1) rwPerm 4 thr ∗
  ptsN &opt+0x8#64 (.own 1) rwPerm 4 md ∗ ptsN &opt+0xc#64 (.own 1) rwPerm 1 tj ∗
  ptsN &opt+0xd#64 (.own 1) rwPerm 1 dj ∗ ptsN &opt+0xe#64 (.own 1) rwPerm 1 db)
theorem optSt_open : optSt ⊢ ∃ (b : BitVec (8 * 1)) (thr md : BitVec (8 * 4)) (tj dj db : BitVec (8 * 1)),
    ptsN &opt#64 (.own 1) rwPerm 1 b ∗ ptsN &opt+0x4#64 (.own 1) rwPerm 4 thr ∗
    ptsN &opt+0x8#64 (.own 1) rwPerm 4 md ∗ ptsN &opt+0xc#64 (.own 1) rwPerm 1 tj ∗
    ptsN &opt+0xd#64 (.own 1) rwPerm 1 dj ∗ ptsN &opt+0xe#64 (.own 1) rwPerm 1 db := by
  unfold optSt; exact .rfl
/-- Read-only context of the option loop. -/
def mCtx (pm : Perm) (Φ : Byte → IP) : IP :=
  iprop(⌜pm.r = true⌝ ∗ textCode ∗ fmtRo pm ∗ roImg pm ∗ Φ 2)
/-- The registers `main`'s option loop keeps. -/
structure MLSt (sp av : Addr) (y : Nat → BitVec 64) : Prop where
  x0 : y 0 = 0
  gp : y 3 = gpAddr
  sp : y 2 = sp
  s3 : y 19 = &opt#64
  s4 : y 20 = (0x40019000#64 : Addr)
  s5 : y 21 = (0x40019000#64 : Addr)
  s6 : y 22 = (0x40019000#64 : Addr)
  s7 : y 23 = (0x40019000#64 : Addr)
  s9 : y 25 = 1#64
  s10 : y 26 = av
  s11 : y 27 = (0x40019000#64 : Addr)
/-- The exit of the option loop (`40000264`). -/
abbrev mlK (sp av : Addr) (f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ y, ⌜MLSt sp av y⌝ -∗ □ fileArg (y 24) -∗ slots (sp - 1344) 168 -∗ optSt -∗ rtWorld -∗
    WP (AExpr.run ⟨&main+0xe8#64, y, f⟩) {{ Φ }})
/-- A point of the option loop, with the persistent `P` (the rest of `argv`). -/
abbrev mlAt (P : IP) (sp av : Addr) (f : Nat → BitVec 64) (Φ : Byte → IP) (pm : Perm) (pc : BitVec 64)
    (y : Nat → BitVec 64) : IP :=
  iprop(□ P -∗ □ mCtx pm Φ -∗ □ argvHd av -∗ □ fileArg (y 24) -∗ slots (sp - 1344) 168 -∗ optSt -∗
    rtWorld -∗ mlK sp av f Φ -∗ WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }})
section mloop
variable {sp av : Addr} {f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
  (hsp : sp.toNat % 16 = 0) (hsl : 1344 ≤ sp.toNat) (hav : av.toNat % 8 = 0)

section iter
variable {t : List (Addr × List Byte)} {s0 : Addr} {e : Addr × List Byte} {m : Nat}
  (hb : s0.toNat + 8 * (m + 1) < 2 ^ 64) (he : e.1 ≠ 0 ∧ e.2.length < 2 ^ 47)
  (hn : 0 < m → ∀ y', MLSt sp av y' → y' 8 = s0 + 8 → y' 18 = s0 + BitVec.ofNat 64 (8 * (m + 1)) →
    ⊢ mlAt (argvAt (s0 + 8) t) sp av f Φ pm &main+0x90#64 y')

end iter

include hsp hsl hav in
/-- The option loop over `argv[1..]`. -/
spec_theorem ml_loop (t : List (Addr × List Byte)) {s0 : Addr} {e : Addr × List Byte}
    {y : Nat → BitVec 64} (hal : s0.toNat % 8 = 0)
    (hb : s0.toNat + 8 * (t.length + 1) < 2 ^ 64)
    (hst : MLSt sp av y) (h8 : y 8 = s0) (h18 : y 18 = s0 + BitVec.ofNat 64 (8 * (t.length + 1))) :
    ⊢ mlAt (argvAt s0 (e :: t)) sp av f Φ pm &main+0x90#64 y

end mloop

end SafeJIT.Sep
