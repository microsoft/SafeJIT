import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.Vfprintf
import SafeJIT.Sep.Model.Perror

/-! The interface of `SafeJIT.Sep.Perror`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # Separation-logic `perror`

`perror(s)` writes `"s: "` (unless `s` is empty), then the message for `errno` (from the
`CSWTCH.28` table, or `"Unknown error %d"` via `fprintf`) and a newline to `stderr`, flushing it if
it is unbuffered.  The rodata it reads is the persistent `perrRo`. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option linter.unusedSectionVars false

/-- `.rodata` at `&rodata+0x2444` (320 bytes): `CSWTCH.28`, which holds absolute addresses. -/
def perrB : List Byte := (postText.drop 0x2444).take 320
/-- `perror`'s read-only data: the message strings and `CSWTCH.28`. -/
abbrev perrRo (pm : Perm) : IP :=
  iprop(bytesQ &rodata+0x13bc#64 .discard pm perrA ∗ bytesQ &rodata+0x2444#64 .discard pm perrB)
section perk
variable (x f : Nat → BitVec 64) (os : OS) (pe : Addr) (dqe dqs : DFrac) (ps : Perm) (s : List Byte)
  (Φ : Byte → IP)

/-- What `perror` keeps unchanged: `stderr`, `errno`, the prefix string and `__fmt`'s statics. -/
abbrev pRest : IP :=
  iprop(ptsN &stderr#64 dqe rwPerm 8 pe ∗ errno ∗ cstrQ (x 10) dqs ps s ∗ bnAt eBn ∗ anyBytes eDig 780)
/-- The continuation of `perror`. -/
abbrev perK : IP :=
  iprop(∀ os' x' f', ⌜Clobbers x x' callerSaved ∧ FAg f f' ∧ SameFds os os'⌝ -∗
    slots (x 2 - 1376) 172 -∗ osIs os' -∗ (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗
    pRest x pe dqe dqs ps s -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
end perk

section pp
variable {x f : Nat → BitVec 64} {os : OS} {pe : Addr} {dqe dqs : DFrac} {ps : Perm} {s : List Byte}
  {Φ : Byte → IP}

/-- `perror`'s registers between its prologue and epilogue. -/
def PRegs (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 18 :: callerSaved) ∧ y 2 = x 2 - 48 ∧ 1376 ≤ (x 2).toNat ∧
    (x 2).toNat % 16 = 0 ∧ x 0 = 0
omit G in
theorem PRegs.of {x y y' : Nat → BitVec 64} (hP : PRegs x y) (h : Clobbers y y' (1 :: 8 :: 18 :: callerSaved)) :
    PRegs x y' := by
  obtain ⟨hy, hy2, hsl, hsp, hx0⟩ := hP
  refine ⟨hy.trans (h.mono fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega), ?_, hsl, hsp, hx0⟩
  rw [h 2 (by decide), hy2]
set_option hygiene false in
/-- Reassemble `pFrame` from `H0` … `H5`. -/
macro "pframe_close" : tactic => `(tactic| (
  isplitl [H0]; · first | iexact H0 | (iexists _; iexact H0)
  isplitl [H1]; · first | iexact H1 | (iexists _; iexact H1)
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  iexact H5))
set_option hygiene false in
/-- Reassemble `pMid` from `HS`, the frame (`HP` or `H0` … `H5`), `Hos`, the file (`HFl`, or opened as
`hfp`, `Hfd`, …), `Hpe`, `Her`, `Hstr`, `Hbn`, `Hd` and `K`, given `hout2`. -/
macro "pmid_close" : tactic => `(tactic| (
  isplitl [HS]; · iapply slots_mv (by bv_omega) $$ HS
  first | (isplitl [HP]; · iexact HP) | (isplitl [H0 H1 H2 H3 H4 H5]; · pframe_close)
  isplitl [Hos]; · iexact Hos
  first
    | (isplitl [HFl]; · iexists _, _, _, _; isplitr; (· ipureintro; exact hout2); iexact HFl)
    | (isplitl [Hfd Hu Haf Herr Hpos Hbuf]
       · iexists fd', u', af', pos'; isplitr; · ipureintro; exact hout2
         file_close)
  isplitl [Hpe Her Hstr Hbn Hd]
  · isplitl [Hpe]; · iexact Hpe
    iframe Her Hstr Hbn Hd
  iexact K))
/-- `perror(s)` (`4000d290`): write `"s: <message>\n"` (just `"<message>\n"` if `s` is empty) to `stderr`. -/
spec_theorem perror_spec (hx0 : x 0 = 0) (hsl : 1376 ≤ (x 2).toNat) (hsp : (x 2).toNat % 16 = 0)
    (hgp : x 3 = gpAddr) (hpe : pe ≠ 0) (hps : ps.r = true) (hsn : s.length < 2 ^ 64) (pm : Perm)
    (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ perrRo pm -∗ slots (x 2 - 1376) 172 -∗ osIs os -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗ pRest x pe dqe dqs ps s -∗
      perK x f os pe dqe dqs ps s Φ -∗ WP (AExpr.run ⟨&perror#64, x, f⟩) {{ Φ }}

end pp

end SafeJIT.Sep
