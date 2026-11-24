/-
Calls of `__syscall` (`0x40b6a0`) for the stdio layer: `__syscall` shuffles its
arguments, runs `syscall` at `0x40b6b7` and returns.  `sx_sys` packages this for any
syscall rule; `sx_write`, `sx_read`, `sx_lseek`, `sx_close` instantiate it.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.Stdio
import SafeJIT.X86.Sep.LibcSys
import SafeJIT.X86.Sep.Sys

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS Fd)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The registers after the kernel returns `v` from the `syscall` at `f`. -/
abbrev sxAfter (f : Regs) (v rcx r11 : BitVec 64) : Regs :=
  (f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)

theorem sx_atSys {f : Regs} (hrip : f .RIP = 0x40b6b7#64) :
    ∀ μ os, (codeSeg 0x40b6a0#64 syscallCode).loaded μ → atSyscall ⟨f, μ, os⟩ := by
  intro μ os hcode
  have := code_fetch hcode (by decide) (x := 0x40b6b7#64) (n := 2) (v := syscallInsn)
    (by decide) (by decide +kernel)
  simp only [atSyscall, hrip]
  exact ⟨this.2, this.1⟩

set_option maxHeartbeats 4000000 in
/-- A call of `__syscall` whose `syscall` follows the rule `hR` (with resources `P`,
giving `Q v` for the kernel's result `v`). -/
theorem sx_sys {E : CoPset} {Φ : Byte → IP} {f : Regs} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {dq : DFrac} {p : Perm} {a6 : BitVec 64} (P : IP) (Q : BitVec 64 → IP)
    (hcfg : Cfg f) (hrip : f .RIP = &__syscall#64) (hpr' : pm'.r = true) (hpr : p.r = true)
    (hR : ∀ f', Cfg f' → f' .RIP = 0x40b6b7#64 → f' .GPR = syscallRegs (f .GPR) a6 →
      ⊢ codeAt 0x40b6a0#64 syscallCode -∗ P -∗
        (∀ v rcx r11, Q v -∗ WP (AExpr.run (sxAfter f' v rcx r11)) @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) :
    ⊢ textCode -∗ ptsN ((f .GPR)[4]! + 8) dq p 8 a6 -∗ P -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR)
        (fun f' => iprop(∃ v, ⌜(f' .GPR)[0]! = v⌝ ∗ Q v ∗ ptsN ((f .GPR)[4]! + 8) dq p 8 a6)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Ht Ha HP Hr HK
  ihave #Hc := syscall_code $$ Ht
  have M := syscall_spec (E := E) (Φ := Φ) (dq := dq) (a6 := a6) hcfg hrip hpr
  rw [hG] at M
  iapply M $$ Ht Ha
  iintro %f1 %⟨hcfg1, hrip1, hgpr1⟩ Ha
  iapply (hR f1 hcfg1 hrip1 hgpr1) $$ Hc HP
  iintro %v %rcx %r11 HQ
  have hcfg2 : Cfg (sxAfter f1 v rcx r11) := (hcfg1.set_gpr (sysRetGprs f1 v rcx r11)).set_rip (f1 .RIP + 2)
  have hrip2 : (sxAfter f1 v rcx r11) .RIP = 0x40b6b9#64 := by
    simp only [Regs.set_same, hrip1]; rfl
  have hgpr2 : (sxAfter f1 v rcx r11) .GPR = (((syscallRegs Gr a6).set! 0 v).set! 1 rcx).set! 11 r11 := by
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, sysRetGprs,
      hgpr1, vector_set_eq_set!]
  generalize sxAfter f1 v rcx r11 = f at hcfg2 hrip2 hgpr2 ⊢
  clear hcfg hrip hcfg1 hrip1 hgpr1
  revert hcfg2 hrip2 hgpr2; intro hcfg hrip hgpr
  have h4 : (f .GPR)[4]! = Gr[4]! := by
    rw [hgpr, syscallRegs]; simp (disch := decide) only [vector_set!_getElem!_ne]
  rw [syscallRegs] at hgpr
  xstep Hc with Hr (v := ra)
  · simpa [h4] using hdat.load8 hfit
  · simpa [h4] using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hx : XRet Gr Gr[4]! ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide)]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
  have h0 : (f .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  iapply HK $$ %f %hx [HQ Ha] Hr
  iexists v; iframe HQ Ha; ipureintro; exact h0

omit G in
theorem sxr_0 (g : Vector (BitVec 64) 16) (a6 : BitVec 64) : (syscallRegs g a6)[0]! = g[7]! := by
  simp (disch := decide) only [syscallRegs, vector_set!_getElem!_ne, vector_set!_getElem!_self]
omit G in
theorem sxr_7 (g : Vector (BitVec 64) 16) (a6 : BitVec 64) : (syscallRegs g a6)[7]! = g[6]! := by
  simp (disch := decide) only [syscallRegs, vector_set!_getElem!_ne, vector_set!_getElem!_self]
omit G in
theorem sxr_6 (g : Vector (BitVec 64) 16) (a6 : BitVec 64) : (syscallRegs g a6)[6]! = g[2]! := by
  simp (disch := decide) only [syscallRegs, vector_set!_getElem!_ne, vector_set!_getElem!_self]
omit G in
theorem sxr_2 (g : Vector (BitVec 64) 16) (a6 : BitVec 64) : (syscallRegs g a6)[2]! = g[1]! := by
  simp (disch := decide) only [syscallRegs, vector_set!_getElem!_ne, vector_set!_getElem!_self]

/-- The return of `__syscall`: the kernel's result `Q v` in RAX, the stack word back. -/
abbrev sxPost (sp : Addr) (dq : DFrac) (p : Perm) (a6 : BitVec 64) (Q : BitVec 64 → IP) (f' : Regs) : IP :=
  iprop(∃ v, ⌜(f' .GPR)[0]! = v⌝ ∗ Q v ∗ ptsN (sp + 8) dq p 8 a6)

/-- `__syscall(SYS_write, fd, d, len)`. -/
theorem sx_write {E : CoPset} {Φ : Byte → IP} {f : Regs} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {dq : DFrac} {p : Perm} {a6 : BitVec 64} {os : OS} {s : Nat} {dqb : DFrac} {pb : Perm} {ds : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &__syscall#64) (hpr' : pm'.r = true) (hpr : p.r = true)
    (hnr : (f .GPR)[7]! = 1#64) (hfd : os.fds (f .GPR)[6]!.toNat = some (.out s))
    (hlen : ds.length = (f .GPR)[1]!.toNat) (hpb : pb.r = true) :
    ⊢ textCode -∗ ptsN ((f .GPR)[4]! + 8) dq p 8 a6 -∗ iprop(osIs os ∗ bytesQ (f .GPR)[2]! dqb pb ds) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (sxPost (f .GPR)[4]! dq p a6 fun v =>
        iprop(∃ os', ⌜WriteRes os s ds v os'⌝ ∗ osIs os' ∗ bytesQ (f .GPR)[2]! dqb pb ds)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} :=
  sx_sys _ _ hcfg hrip hpr' hpr fun f' hc hr hg => by
    iintro #Hc ⟨Hos, Hb⟩ K
    iapply (wp_sys_write (os := os) (sx_atSys hr) hc.TF ?hnr ?hd ?hfd ?hlen hpb) $$ Hc Hos Hb
    case hnr => rw [gpr_0, hg, sxr_0, hnr]
    case hd => rw [sysArg_1, hg, sxr_6]
    case hfd => rwa [sysArg_0, hg, sxr_7]
    case hlen => rwa [sysArg_2, hg, sxr_2]
    iintro %v %os' %rcx %r11 %hw Hos Hb
    iapply K $$ %v %rcx %r11
    iexists os'; iframe Hos Hb; ipureintro; exact hw

/-- `__syscall(SYS_read, fd, d, len)` on a descriptor other than stdout/stderr. -/
theorem sx_read {E : CoPset} {Φ : Byte → IP} {f : Regs} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {dq : DFrac} {p : Perm} {a6 : BitVec 64} {os : OS} {fd : Fd} {pb : Perm} {ds : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &__syscall#64) (hpr' : pm'.r = true) (hpr : p.r = true)
    (hnr : (f .GPR)[7]! = 0#64) (hfd : os.fds (f .GPR)[6]!.toNat = some fd)
    (hf1 : fd ≠ .out 1) (hf2 : fd ≠ .out 2)
    (hlen : ds.length = (f .GPR)[1]!.toNat) (hpw : pb.w = true) :
    ⊢ textCode -∗ ptsN ((f .GPR)[4]! + 8) dq p 8 a6 -∗ iprop(osIs os ∗ bytesAt (f .GPR)[2]! pb ds) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (sxPost (f .GPR)[4]! dq p a6 fun v =>
        iprop(∃ data os', ⌜ReadRes os (f .GPR)[6]!.toNat (f .GPR)[1]!.toNat v data os'⌝ ∗ osIs os' ∗
          bytesAt (f .GPR)[2]! pb (data ++ ds.drop data.length))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} :=
  sx_sys _ _ hcfg hrip hpr' hpr fun f' hc hr hg => by
    iintro #Hc ⟨Hos, Hb⟩ K
    iapply (wp_sys_read (os := os) (sx_atSys hr) hc.TF ?hnr ?hd ?hfd hf1 hf2 ?hlen hpw) $$ Hc Hos Hb
    case hnr => rw [gpr_0, hg, sxr_0, hnr]
    case hd => rw [sysArg_1, hg, sxr_6]
    case hfd => rwa [sysArg_0, hg, sxr_7]
    case hlen => rwa [sysArg_2, hg, sxr_2]
    iintro %v %data %os' %rcx %r11 %hw Hos Hb
    rw [sysArg_0, sysArg_2, hg, sxr_7, sxr_2] at hw
    iapply K $$ %v %rcx %r11
    iexists data, os'; iframe Hos Hb; ipureintro; exact hw

/-- `__syscall(SYS_lseek, fd, off, whence)` on a regular file. -/
theorem sx_lseek {E : CoPset} {Φ : Byte → IP} {f : Regs} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {dq : DFrac} {p : Perm} {a6 : BitVec 64} {os : OS} {cs : List Byte} {off : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &__syscall#64) (hpr' : pm'.r = true) (hpr : p.r = true)
    (hnr : (f .GPR)[7]! = 8#64) (hfd : os.fds (f .GPR)[6]!.toNat = some (.file cs off)) :
    ⊢ textCode -∗ ptsN ((f .GPR)[4]! + 8) dq p 8 a6 -∗ osIs os -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (sxPost (f .GPR)[4]! dq p a6 fun v =>
        iprop(∃ os', ⌜LseekRes os (f .GPR)[6]!.toNat (f .GPR)[1]!.toNat (f .GPR)[2]! v os'⌝ ∗ osIs os')) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} :=
  sx_sys _ _ hcfg hrip hpr' hpr fun f' hc hr hg => by
    iintro #Hc Hos K
    iapply (wp_sys_lseek (os := os) (sx_atSys hr) hc.TF ?hnr ?hfd) $$ Hc Hos
    case hnr => rw [gpr_0, hg, sxr_0, hnr]
    case hfd => rwa [sysArg_0, hg, sxr_7]
    iintro %v %os' %rcx %r11 %hw Hos
    rw [sysArg_0, sysArg_1, sysArg_2, hg, sxr_7, sxr_6, sxr_2] at hw
    iapply K $$ %v %rcx %r11
    iexists os'; iframe Hos; ipureintro; exact hw

/-- `__syscall(SYS_close, fd)`. -/
theorem sx_close {E : CoPset} {Φ : Byte → IP} {f : Regs} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {dq : DFrac} {p : Perm} {a6 : BitVec 64} {os : OS}
    (hcfg : Cfg f) (hrip : f .RIP = &__syscall#64) (hpr' : pm'.r = true) (hpr : p.r = true)
    (hnr : (f .GPR)[7]! = 3#64) :
    ⊢ textCode -∗ ptsN ((f .GPR)[4]! + 8) dq p 8 a6 -∗ osIs os -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (sxPost (f .GPR)[4]! dq p a6 fun v =>
        iprop(∃ os', ⌜CloseRes os (f .GPR)[6]!.toNat v os'⌝ ∗ osIs os')) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} :=
  sx_sys _ _ hcfg hrip hpr' hpr fun f' hc hr hg => by
    iintro #Hc Hos K
    iapply (wp_sys_close (os := os) (sx_atSys hr) hc.TF ?hnr) $$ Hc Hos
    case hnr => rw [gpr_0, hg, sxr_0, hnr]
    iintro %v %os' %rcx %r11 %hw Hos
    rw [sysArg_0, hg, sxr_7] at hw
    iapply K $$ %v %rcx %r11
    iexists os'; iframe Hos; ipureintro; exact hw

/-- `__syscall(SYS_openat, AT_FDCWD, path, O_RDONLY)`. -/
theorem sx_openat {E : CoPset} {Φ : Byte → IP} {f : Regs} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {dq : DFrac} {p : Perm} {a6 : BitVec 64} {os : OS} {dqs : DFrac} {ps : Perm} {s : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &__syscall#64) (hpr' : pm'.r = true) (hpr : p.r = true)
    (hnr : (f .GPR)[7]! = 257#64) (hat : (f .GPR)[6]! = SafeJIT.Proc.Sys.AT_FDCWD)
    (hfl : (f .GPR)[1]! = 0#64) (hps : ps.r = true) :
    ⊢ textCode -∗ ptsN ((f .GPR)[4]! + 8) dq p 8 a6 -∗ iprop(osIs os ∗ cstrQ (f .GPR)[2]! dqs ps s) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (sxPost (f .GPR)[4]! dq p a6 fun v =>
        iprop(∃ os', ⌜OpenRes os s v os'⌝ ∗ osIs os' ∗ cstrQ (f .GPR)[2]! dqs ps s)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} :=
  sx_sys _ _ hcfg hrip hpr' hpr fun f' hc hr hg => by
    iintro #Hc ⟨Hos, Hb⟩ K
    iapply (wp_sys_openat (os := os) (sx_atSys hr) hc.TF ?hnr ?hd ?hat ?hfl hps) $$ Hc Hos Hb
    case hnr => rw [gpr_0, hg, sxr_0, hnr]
    case hd => rw [sysArg_1, hg, sxr_6]
    case hat => rw [sysArg_0, hg, sxr_7, hat]
    case hfl => rw [sysArg_2, hg, sxr_2, hfl]; rfl
    iintro %v %os' %rcx %r11 %hw Hos Hb
    iapply K $$ %v %rcx %r11
    iexists os'; iframe Hos Hb; ipureintro; exact hw

end SafeJIT.X86.Sep
