/-
`__fmt`: the end of a directive, verbatim directives and `%%`.
-/
import SafeJIT.X86.Sep.PrintfVa

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option hygiene false in
/-- The side conditions of a 4-byte access to owned bytes. -/
macro "pfmside4" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | exact hdat.load4 hfit
  | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.store (n := 4) (by simp) (by decide) _)

set_option hygiene false in
/-- `FR` of `f .GPR` after `xstep`s that only set scratch registers. -/
macro "xfr" : tactic => `(tactic| (rw [hgpr]; repeat (first | exact hF | refine FR.set ?_ _ _ (by decide))))

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.out_spec.Stmt]

/-- Peek at `gp_offset`. -/
theorem va_peek_gp {ap rsa ov : Addr} {c : VaCur} {dqr : DFrac} {pr : Perm} {dqa : DFrac} {pa : Perm}
    {R O : List (BitVec 64)} :
    vaAt ap rsa ov c dqr pr dqa pa R O ⊢ ptsN ap (.own 1) rwPerm 4 (BitVec.ofNat _ c.gp) ∗
      (ptsN ap (.own 1) rwPerm 4 (BitVec.ofNat _ c.gp) -∗ vaAt ap rsa ov c dqr pr dqa pa R O) := by
  unfold vaAt
  iintro ⟨%hv, Hg, H⟩
  isplitl [Hg]; · iexact Hg
  iintro Hg
  isplitr; · ipureintro; exact hv
  isplitl [Hg]; · iexact Hg
  iexact H

/-- Peek at `fp_offset`. -/
theorem va_peek_fp {ap rsa ov : Addr} {c : VaCur} {dqr : DFrac} {pr : Perm} {dqa : DFrac} {pa : Perm}
    {R O : List (BitVec 64)} :
    vaAt ap rsa ov c dqr pr dqa pa R O ⊢ ptsN (ap + 4) (.own 1) rwPerm 4 (BitVec.ofNat _ c.fp) ∗
      (ptsN (ap + 4) (.own 1) rwPerm 4 (BitVec.ofNat _ c.fp) -∗ vaAt ap rsa ov c dqr pr dqa pa R O) := by
  unfold vaAt
  iintro ⟨%hv, Hg, Hf, H⟩
  isplitl [Hf]; · iexact Hf
  iintro Hf
  isplitr; · ipureintro; exact hv
  isplitl [Hg]; · iexact Hg
  isplitl [Hf]; · iexact Hf
  iexact H

/-- The cursor after the `*` arguments of the directive at `i`. -/
abbrev cStar (P : FP) (i : Nat) (c : VaCur) : VaCur :=
  (vaTake P.R P.O (List.replicate (parseDir (P.fs.drop (i + 1))).valSlot false) c).2

/-- The resources at a parsed directive: the spec and the loop's resources. -/
abbrev fDirRes (P : FP) (i k : Nat) (out : List Byte) (c : VaCur) (os' : OS) : IP :=
  iprop(fFr P.sp ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
      ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) ∗ fRes P out (cStar P i c) os')

/-- The position after the directive at `i`. -/
abbrev nxt (P : FP) (i : Nat) : Nat := P.fs.length - (parseDir (P.fs.drop (i + 1))).rest.length

/-- A directive handler at `pc` for conversions `C`: `r13` is past the directive. -/
def fHd (P : FP) (i : Nat) (pc : BitVec 64) (C : Byte → Prop) : Prop :=
  ∀ (k js : Nat) (out : List Byte) (c c' : VaCur) (s1 ss' : List StrR) (b m' : Nat) (os' : OS) (f : Regs),
    DS P i k js out c c' s1 ss' b m' → SameFds P.os os' → Cfg f → f .RIP = pc → FR P (f .GPR) →
    (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i → (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i) →
    (f .GPR)[0]! = BitVec.setWidth 64 (parseDir (P.fs.drop (i + 1))).conv → C (parseDir (P.fs.drop (i + 1))).conv →
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

omit G in
theorem Dir.nargs_eq (d : Dir) : d.nargs = d.valSlot + (if d.hasArg then 1 else 0) := by
  unfold Dir.nargs Dir.valSlot; omega

/-- Back to the loop head after emitting `o` for the directive at `i`. -/
theorem f_fin {P : FP} {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR} {b m' : Nat}
    (hD : DS P i k js out c c' s1 ss' b m') (hIH : fIH P i) (o : List Byte) (ho : o.length ≤ b)
    (he : (parseDir (P.fs.drop (i + 1))).conv = 101 →
      (P.args.drop k).getD (parseDir (P.fs.drop (i + 1))).valSlot 0 >>> 52#6 &&& 2047#64 ≠ 2047#64 →
      (101#8 : Byte) ∈ o)
    {os2 : OS} {f : Regs} (hos : SameFds P.os os2) (hcfg : Cfg f) (hrip : f .RIP = 0x40953f#64)
    (hF : FR P (f .GPR)) (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i)) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      slots (P.sp - 88) 7 -∗ fRes P (out ++ o) c' os2 -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  obtain ⟨hI, hlt⟩ := hD.next o ho he
  exact hIH _ hlt _ _ _ _ os2 f hI hos hcfg hrip hF h13

omit G in
theorem sub_ofNat (a : Addr) (i n : Nat) (h : i ≤ n) (hn : n < 2 ^ 64) :
    a + BitVec.ofNat 64 n - (a + BitVec.ofNat 64 i) = BitVec.ofNat 64 (n - i) := by
  have e : a + BitVec.ofNat 64 n = (a + BitVec.ofNat 64 i) + BitVec.ofNat 64 (n - i) := by
    rw [ofNat_addr]; congr 2; omega
  rw [e]; generalize a + BitVec.ofNat 64 i = x; generalize BitVec.ofNat 64 (n - i) = y; bv_omega

set_option maxHeartbeats 4000000 in
/-- `0x409658`: a directive without argument is copied verbatim with `out`. -/
theorem f_verb {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409658#64) (hF : FR P (f .GPR))
    (h7 : (f .GPR)[7]! = P.fmt + BitVec.ofNat 64 i) (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hna : (parseDir (P.fs.drop (i + 1))).hasArg = false) (h37 : (parseDir (P.fs.drop (i + 1))).conv ≠ 37) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, HRs⟩
  xstep Hc
  xstep Hc
  xstep Hc
  have hv : cStar P i c = c' := hD.va.noval hna
  have hb := hD.dirS.2.2.2.2.2.2.2 (by simp [hna]) h37
  have hsl := (parseDir_suffix (P.fs.drop (i + 1))).length_le
  simp only [List.length_drop] at hb hsl
  have hi := hD.hi
  have hm := hD.hm
  have hfs := hP.fsl
  obtain ⟨n, hn⟩ : ∃ n, n = nxt P i - i := ⟨_, rfl⟩
  simp only [nxt] at hn
  have hin : i + n = nxt P i := by simp only [nxt]; omega
  obtain ⟨hI, -⟩ := hD.next ((P.fs.drop i).take n) (by simp; omega)
    (fun hc => by simp [Dir.hasArg, Dir.isInt, hc] at hna)
  simp only [nxt] at hin
  rw [← hin] at hI
  ihave Hfr := fFr_close _ _ _ $$ Hfr
  rw [hv]
  iapply (f_out hP hcfg hrip (by rw [hgpr]; exact hF.set 2 _ (by decide)) (by pfxreg; exact h7)
    (by pfxreg; rw [h13, h7]; simp only [nxt]; rw [← hin, sub_ofNat _ _ _ (by omega) (by omega)]; congr 1; omega)
    (by pfxreg; rw [h13]; simp only [nxt]; rw [hin]) (by omega) (by omega) hos hI (hIH _ (by omega)))
    $$ Ht Hc HR HB Hfr HRs

end SafeJIT.X86.Sep
