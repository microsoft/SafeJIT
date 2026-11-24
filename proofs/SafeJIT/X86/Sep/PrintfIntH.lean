/-
`__fmt`: loading an integer directive's argument (`0x409744`, `0x409777`, `0x4097de`, `0x409a17`, `0x409adf`).
-/
import SafeJIT.X86.Sep.PrintfInt

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.out_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.fmt_int_spec.Stmt]

/-- An integer directive's resources with its argument cell at `a` open. -/
abbrev fCell (P : FP) (i k : Nat) (out : List Byte) (c' : VaCur) (os' : OS) (a : Addr) (dq : DFrac) (p : Perm)
    (v : BitVec 64) : IP :=
  iprop(fFr P.sp ((parseDir (P.fs.drop (i + 1))).widthA (P.args.drop k))
      ((parseDir (P.fs.drop (i + 1))).precVA (P.args.drop k)) ∗
    slots (P.sp - 1296) 151 ∗ osIs os' ∗ sinkAt os' P.o (P.acc ++ out) (P.r - out.length) ∗
    ptsN a dq p 8 v ∗ (ptsN a dq p 8 v -∗ vaAt P.ap P.rsa P.ov c' P.dqr P.pr P.dqa P.pa P.R P.O) ∗ fKeep P)

set_option maxHeartbeats 8000000 in
/-- `0x409777`: `%u`/`%x`/`%X` with a 64-bit argument at RCX. -/
theorem f_uld8 {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409777#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true)
    {a : Addr} {dq : DFrac} {p : Perm} {v : BitVec 64} (h1 : (f .GPR)[1]! = a) (hp : p.r = true) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fCell P i k out c' os' a dq p v -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hx, Hw, Hkp⟩
  rw [ptsN_eq_bytes 8 a v]
  xstep Hc with Hx (v := v)
  all_goals try rw [h1]
  all_goals try (simpa using hdat.readable hfit hp (n := 8) (off := 0) (by simp [bytesOf_qword, qword]))
  all_goals try mside
  ihave Hva := Hw $$ Hx
  iapply (f_ucall hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint) $$ Ht Hc HR HB
  isplitl [Hfr]; · iexact Hfr
  isplitl [Hs]; · iexact Hs
  isplitl [Hos]; · iexact Hos
  isplitl [HK]; · iexact HK
  isplitl [Hva]; · iexact Hva
  iexact Hkp

set_option maxHeartbeats 8000000 in
/-- `0x409744`: `%u`/`%x`/`%X` with a 32-bit argument at RCX. -/
theorem f_uld4 {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409744#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true)
    {a : Addr} {dq : DFrac} {p : Perm} {v : BitVec 64} (h1 : (f .GPR)[1]! = a) (hp : p.r = true) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fCell P i k out c' os' a dq p v -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hx, Hw, Hkp⟩
  rw [ptsN_eq_bytes 8 a v]
  xstep Hc with Hx (v := v.extractLsb' 0 32)
  all_goals try rw [h1]
  all_goals try (simpa using hdat.readable hfit hp (n := 4) (off := 0) (by simp [bytesOf_qword, qword]))
  all_goals try exact hdat.load4of8 hfit
  all_goals try mside
  ihave Hva := Hw $$ Hx
  ihave Hr : fIntRes P i k out c' os' $$ [Hfr Hs Hos HK Hva Hkp]
  · isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp
  xstep Hc; xstep Hc
  split at hrip
  · xstep Hc; xstep Hc
    iapply (f_ucall hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint) $$ Ht Hc HR HB Hr
  xstep Hc; xstep Hc
  split at hrip
  · iapply (f_ucall hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint) $$ Ht Hc HR HB Hr
  xstep Hc; xstep Hc
  iapply (f_ucall hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint) $$ Ht Hc HR HB Hr

set_option maxHeartbeats 8000000 in
/-- `0x409a17`: `%d`/`%i` with a 64-bit argument at RDX. -/
theorem f_sld8a {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409a17#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true)
    {a : Addr} {dq : DFrac} {p : Perm} {v : BitVec 64} (h2 : (f .GPR)[2]! = a) (hp : p.r = true) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fCell P i k out c' os' a dq p v -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hx, Hw, Hkp⟩
  rw [ptsN_eq_bytes 8 a v]
  xstep Hc with Hx (v := v)
  all_goals try rw [h2]
  all_goals try (simpa using hdat.readable hfit hp (n := 8) (off := 0) (by simp [bytesOf_qword, qword]))
  all_goals try exact hdat.load4of8 hfit
  all_goals try mside
  ihave Hva := Hw $$ Hx
  ihave Hr : fIntRes P i k out c' os' $$ [Hfr Hs Hos HK Hva Hkp]
  · isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp
  xstep Hc
  iapply (f_scall hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint) $$ Ht Hc HR HB Hr

set_option maxHeartbeats 8000000 in
/-- `0x409adf`: `%d`/`%i` (`%zd`) with a 64-bit argument at RDX. -/
theorem f_sld8b {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x409adf#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true)
    {a : Addr} {dq : DFrac} {p : Perm} {v : BitVec 64} (h2 : (f .GPR)[2]! = a) (hp : p.r = true) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fCell P i k out c' os' a dq p v -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hx, Hw, Hkp⟩
  rw [ptsN_eq_bytes 8 a v]
  xstep Hc with Hx (v := v)
  all_goals try rw [h2]
  all_goals try (simpa using hdat.readable hfit hp (n := 8) (off := 0) (by simp [bytesOf_qword, qword]))
  all_goals try exact hdat.load4of8 hfit
  all_goals try mside
  ihave Hva := Hw $$ Hx
  ihave Hr : fIntRes P i k out c' os' $$ [Hfr Hs Hos HK Hva Hkp]
  · isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp
  xstep Hc; xstep Hc
  iapply (f_scall hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint) $$ Ht Hc HR HB Hr

set_option maxHeartbeats 8000000 in
/-- `0x4097de`: `%d`/`%i` with a 32-bit argument at RDX. -/
theorem f_sld4 {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs}
    (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x4097de#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (hint : (parseDir (P.fs.drop (i + 1))).isInt = true)
    {a : Addr} {dq : DFrac} {p : Perm} {v : BitVec 64} (h2 : (f .GPR)[2]! = a) (hp : p.r = true) :
    ⊢ textCode -∗ codeAt 0x4094e0#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fCell P i k out c' os' a dq p v -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hx, Hw, Hkp⟩
  rw [ptsN_eq_bytes 8 a v]
  xstep Hc with Hx (v := v.extractLsb' 0 32)
  all_goals try rw [h2]
  all_goals try (simpa using hdat.readable hfit hp (n := 4) (off := 0) (by simp [bytesOf_qword, qword]))
  all_goals try exact hdat.load4of8 hfit
  all_goals try mside
  ihave Hva := Hw $$ Hx
  ihave Hr : fIntRes P i k out c' os' $$ [Hfr Hs Hos HK Hva Hkp]
  · isplitl [Hfr]; · iexact Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitl [HK]; · iexact HK
    isplitl [Hva]; · iexact Hva
    iexact Hkp
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · iapply (f_scall hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint) $$ Ht Hc HR HB Hr
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · iapply (f_scall hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint) $$ Ht Hc HR HB Hr
  xstep Hc; xstep Hc; xstep Hc
  iapply (f_scall hP hD hos hIH hcfg hrip (by xfr') (by pfxreg; exact h13) hint) $$ Ht Hc HR HB Hr

end SafeJIT.X86.Sep
