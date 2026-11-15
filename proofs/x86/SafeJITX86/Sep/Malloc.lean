/-
The size-class allocator of `src/libc/malloc.c` in the x86 separation logic,
over the shared model `SafeJIT.Sep.Model.Malloc`.

`size_class_out` (at `0x40f7a0`):

    40f7a0: cmp    $0x400,%rdi
    40f7a7: jbe    40f7d0
    40f7a9: mov    $0x41,%eax
    40f7ae: mov    $0x800,%edx
    40f7b3: cmp    $0x800,%rdi
    40f7ba: jbe    40f7e0
    40f7bc: nopl   0x0(%rax)
    40f7c0: add    %rdx,%rdx
    40f7c3: add    $0x1,%rax
    40f7c7: cmp    %rdi,%rdx
    40f7ca: jb     40f7c0
    40f7cc: ret
    40f7cd: nopl   (%rax)
    40f7d0: lea    0xf(%rdi),%rax
    40f7d4: shr    $0x4,%rax
    40f7d8: ret
    40f7d9: nopl   0x0(%rax)
    40f7e0: ret
-/
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.Layout
import SafeJITX86.Bridges
import SafeJIT.Sep.Model.Malloc

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def sizeClassCode : List Byte :=
  [0x48, 0x81, 0xff, 0x00, 0x04, 0x00, 0x00, 0x76, 0x27, 0xb8, 0x41, 0x00, 0x00, 0x00, 0xba, 0x00,
   0x08, 0x00, 0x00, 0x48, 0x81, 0xff, 0x00, 0x08, 0x00, 0x00, 0x76, 0x24, 0x0f, 0x1f, 0x40, 0x00,
   0x48, 0x01, 0xd2, 0x48, 0x83, 0xc0, 0x01, 0x48, 0x39, 0xfa, 0x72, 0xf4, 0xc3, 0x0f, 0x1f, 0x00,
   0x48, 0x8d, 0x47, 0x0f, 0x48, 0xc1, 0xe8, 0x04, 0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0xc3]

theorem vector_set!_020 {α : Type} {n : Nat} (v : Vector α n) (a b c : α) :
    ((v.set! 0 a).set! 2 b).set! 0 c = (v.set! 0 c).set! 2 b := by
  ext j hj; by_cases e0 : 0 = j <;> by_cases e2 : 2 = j <;> simp [e0, e2] <;> omega

/-- `jbe` after `cmp c, x`: taken iff `x ≤ c`. -/
theorem cond_be (x c : BitVec 64) :
    (BitVec.ofBool (x.usubOverflow c) = 1#1 ∨ BitVec.ofBool (x - c == 0) = 1#1) ↔ x.toNat ≤ c.toNat := by
  by_cases h : x.toNat < c.toNat
  · simp [BitVec.usubOverflow, h]; omega
  · have : x - c = 0 ↔ x = c := by constructor <;> intro e <;> bv_omega
    simp [BitVec.usubOverflow, h, BitVec.toNat_eq]; omega

theorem vector_set!_self_get {α : Type} [Inhabited α] {n : Nat} (v : Vector α n) (a : α) :
    (v.set! 0 a).set! 2 v[2]! = v.set! 0 a := by
  ext j hj; by_cases e2 : 2 = j
  · subst e2; simp [hj]
  · simp [e2]

variable [G : EngineGS]

/-- `size_class_out`'s continuation: at `ra` with RAX = `n`'s class, RDX clobbered,
RSP popped and the other general-purpose registers unchanged. -/
abbrev sizeClassK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (dq' : DFrac)
    (pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f' rdx, ⌜Cfg f' ∧ f' .RIP = ra ∧
      f' .GPR = ((Gr.set! 0 (BitVec.ofNat 64 (mclass n))).set! 2 rdx).set! 4 (sp + 8)⌝ -∗
    bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16}

theorem sc_ret (hsp : Gr[4]! = sp) (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f)
    (pc : Addr) (hpc : pc = 0x40f7cc#64 ∨ pc = 0x40f7d8#64 ∨ pc = 0x40f7e0#64) (hrip : f .RIP = pc)
    {n : Nat} {rdx : BitVec 64}
    (hgpr : f .GPR = (Gr.set! 0 (BitVec.ofNat 64 (mclass n))).set! 2 rdx) :
    ⊢ codeAt 0x40f7a0#64 sizeClassCode -∗ bytesQ sp dq' pm' (qword ra) -∗
      sizeClassK E Φ sp ra n dq' pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hsp
  iintro #Hc Hr HK
  rcases hpc with rfl | rfl | rfl <;>
  · xstep Hc with Hr (v := ra)
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f %rdx %⟨hcfg, hrip, hgpr⟩ Hr

/-- The loop at `0x40f7c0`, from class `k` (RAX) of capacity `ccap k` (RDX). -/
theorem sc_loop (hsp : Gr[4]! = sp) (hpr' : pm'.r = true) {n : Nat} (hn : n ≤ 2 ^ 40)
    (hdi : Gr[7]! = BitVec.ofNat 64 n) :
    ∀ (d k : Nat) (f : Regs), d = 94 - k → 64 < k → k ≤ 94 → ccap k < n →
      bigCls n (ccap k) k = mclass n → Cfg f → f .RIP = 0x40f7c0#64 →
      f .GPR = (Gr.set! 0 (BitVec.ofNat 64 k)).set! 2 (BitVec.ofNat 64 (ccap k)) →
    ⊢ codeAt 0x40f7a0#64 sizeClassCode -∗ bytesQ sp dq' pm' (qword ra) -∗
      sizeClassK E Φ sp ra n dq' pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}
  | d, k, f, hd, hk, hk', hc, hb, hcfg, hrip, hgpr => by
    have hk94 : k < 94 := by
      refine Nat.lt_of_le_of_ne hk' fun h' => ?_
      subst h'; rw [ccap_94] at hc; omega
    have hcl := ccap_le hk (by omega)
    have hcs := ccap_succ hk
    iintro #Hc Hr HK
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have e2 : BitVec.ofNat 64 (ccap k) + BitVec.ofNat 64 (ccap k) = BitVec.ofNat 64 (ccap (k + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [e2, vector_set!_020] at hgpr
    rw [e2, hdi] at hrip
    have hstep := bigCls_step (n := n) hc hk94
    rw [← ccap_succ hk] at hstep
    have hc1 := ccap_le (k := k + 1) (by omega) (by omega)
    have hlt_iff : (BitVec.ofNat 64 (ccap (k + 1))).usubOverflow (BitVec.ofNat 64 n) = decide (ccap (k + 1) < n) := by
      simp only [BitVec.usubOverflow, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hlt_iff] at hrip
    by_cases hlt : ccap (k + 1) < n
    · rw [if_pos (by simp [hlt])] at hrip
      iapply (sc_loop hsp hpr' hn hdi (94 - (k + 1)) (k + 1) f rfl (by omega) (by omega) hlt
        (hb ▸ hstep.symm) hcfg hrip hgpr) $$ Hc Hr HK
    · rw [if_neg (by simp [hlt])] at hrip
      rw [bigCls_stop (n := n) (c := ccap (k + 1)) (k := k + 1) (by omega)] at hstep
      rw [show k + 1 = mclass n by rw [← hb, hstep]] at hgpr
      iapply (sc_ret hsp hpr' hcfg _ (.inl rfl) hrip hgpr) $$ Hc Hr HK
termination_by d => d
decreasing_by omega

end

/-- **`size_class_out(n)`.** With `n ≤ 2^40` in RDI and the return address on the
stack, returns `mclass n` in RAX (RDX clobbered, RSP popped). -/
theorem size_class_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40f7a0#64) (hn : (f .GPR)[7]!.toNat ≤ 2 ^ 40)
    (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40f7a0#64 sizeClassCode -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      sizeClassK E Φ (f .GPR)[4]! ra (f .GPR)[7]!.toNat dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  generalize hN : Gr[7]!.toNat = n at hn ⊢
  have hdi : Gr[7]! = BitVec.ofNat 64 n := by rw [← hN]; simp
  iintro #Hc Hr HK
  xstep Hc; xstep Hc
  by_cases hs : n ≤ 1024
  · rw [if_pos ((cond_be _ _).2 (by rw [hN]; simp; omega))] at hrip
    xstep Hc; xstep Hc
    have e : (Gr[7]! + 15#64) >>> (4#8 &&& 63#8) = BitVec.ofNat 64 (mclass n) := by
      rw [mclass, if_pos hs, hdi]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]; omega
    rw [e] at hgpr
    iapply (sc_ret (rdx := Gr[2]!) rfl hpr' hcfg _ (.inr (.inl rfl)) hrip
      (by rw [hgpr, vector_set!_self_get])) $$ Hc Hr HK
  · rw [if_neg (mt (cond_be _ _).1 (by rw [hN]; simp; omega))] at hrip
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    by_cases h2 : n ≤ 2048
    · rw [if_pos ((cond_be _ _).2 (by rw [hN]; simp; omega))] at hrip
      have : mclass n = 65 := by rw [mclass, if_neg hs, bigCls_stop h2]
      iapply (sc_ret rfl hpr' hcfg _ (.inr (.inr rfl)) hrip (by rw [hgpr, this])) $$ Hc Hr HK
    · rw [if_neg (mt (cond_be _ _).1 (by rw [hN]; simp; omega))] at hrip
      xstep Hc
      iapply (sc_loop rfl hpr' hn hdi _ 65 f rfl (by decide) (by decide) (by show 2048 < n; omega)
        (by rw [mclass, if_neg hs]; rfl) hcfg hrip (by rw [hgpr]; rfl)) $$ Hc Hr HK
