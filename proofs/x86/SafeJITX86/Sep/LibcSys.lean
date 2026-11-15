/-
The syscall wrappers of `src/libc/syscall.c` in the x86 separation logic.

`mmap` (at `0x411080`):

    411080: movslq %edx,%rdx
    411083: mov    $0x9,%eax
    411088: movslq %ecx,%r10
    41108b: movslq %r8d,%r8
    41108e: syscall
    411090: mov    %rax,%rdi
    411093: cmp    $0xfffffffffffff001,%rax
    411099: jae    4110d8
    41109b: movabs $0x800000000000,%rcx
    4110a5: lea    (%rax,%rsi,1),%rdx
    4110a9: cmp    %rdx,%rcx
    4110ac: jb     4110b0
    4110ae: ret
    4110af: nop
    4110b0: mov    $0xb,%eax          -- munmap a mapping above 2^47
    4110b5: xor    %edx,%edx             (unreachable: the kernel keeps
    4110b7: xor    %r10d,%r10d            mappings below `Sys.userTop`)
    4110ba: xor    %r8d,%r8d
    4110bd: xor    %r9d,%r9d
    4110c0: syscall
    4110c2: movl   $0xc,errno
    4110cc: mov    $0xffffffffffffffff,%rax
    4110d3: ret
    4110d4: nopl   0x0(%rax)
    4110d8: neg    %edi
    4110da: mov    %edi,errno
    4110e0: jmp    4110cc
-/
import SafeJITX86.Sep.Sys
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.Layout
import SafeJITX86.Bridges
import SafeJIT.Sep.Model.Errno

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS pageSize)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem _root_.SafeJIT.X86.Cfg.set_rip {g : Regs} (h : Cfg g) (v : RegisterType .RIP) : Cfg (g.set .RIP v) := by
  cases h; constructor <;> simp only [Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, *]

/-! The syscall arguments as GPRs. -/
theorem sysArg_0 (f : Regs) : sysArg f 0 = (f .GPR)[7]! := by simp [sysArg, Regs.gpr]; rfl
theorem sysArg_1 (f : Regs) : sysArg f 1 = (f .GPR)[6]! := by simp [sysArg, Regs.gpr]; rfl
theorem sysArg_2 (f : Regs) : sysArg f 2 = (f .GPR)[2]! := by simp [sysArg, Regs.gpr]
theorem sysArg_3 (f : Regs) : sysArg f 3 = (f .GPR)[10]! := by simp [sysArg, Regs.gpr]; rfl
theorem sysArg_4 (f : Regs) : sysArg f 4 = (f .GPR)[8]! := by simp [sysArg, Regs.gpr]; rfl
theorem sysArg_5 (f : Regs) : sysArg f 5 = (f .GPR)[9]! := by simp [sysArg, Regs.gpr]; rfl
theorem gpr_0 (f : Regs) : f.gpr 0 = (f .GPR)[0]! := by simp [Regs.gpr]

/-! ## Whole-word stores -/

theorem bytesOf_getD : ∀ (n : Nat) (w : BitVec (8 * n)) (i : Nat), i < n →
    (bytesOf n w).getD i 0 = w.extractLsb' (8 * i) 8
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, w, 0, _ => by simp [bytesOf]
  | n + 1, w, i + 1, h => by
    simp only [bytesOf, List.getD_cons_succ]
    rw [bytesOf_getD n _ i (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [show 8 * (i + 1) = 8 + 8 * i by omega]
    simp [BitVec.getLsbD_extractLsb', show 8 * i + j < 8 * n by omega, Nat.add_assoc]

variable [G : EngineGS]

omit G in
theorem writes_store {μ : Mem} {a : Addr} {n : Nat} (w : BitVec (8 * n)) :
    Writes a n μ (μ.store a n w) := by
  intro x hx
  rw [Mem.store_apply, if_neg]
  simp only [Mem.inRange, decide_eq_true_eq]
  intro hl
  apply hx _ hl
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_sub]
  omega

omit G in
theorem Holds.store {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte} (h : Holds μ a p bs)
    {n : Nat} (hl : bs.length = n) (hn : n < 2 ^ 64) (w : BitVec (8 * n)) :
    Holds (μ.store a n w) a p (bytesOf n w) := by
  intro j hj
  rw [bytesOf_length] at hj
  rw [Mem.store_apply, if_pos (by simp [Mem.inRange, Mem.sub_add_ofNat a (show j < 2 ^ 64 by omega), hj]),
    h j (by omega), Mem.sub_add_ofNat a (show j < 2 ^ 64 by omega), bytesOf_getD n w j hj]
  rfl

/-! ## `errno` -/

theorem errno_intro {w : BitVec (8 * 4)} : bytesAt 0x43d284#64 rwPerm (bytesOf 4 w) ⊢ errno := by
  unfold errno; iintro H; iexists w; rw [ptsN_eq_bytes]; iexact H
theorem errno_open : errno ⊢ ∃ w : BitVec (8 * 4), bytesAt 0x43d284#64 rwPerm (bytesOf 4 w) := by
  unfold errno; iintro ⟨%w, H⟩; iexists w; rw [ptsN_eq_bytes]; iexact H

/-! ## `mmap` -/

def mmapCode : List Byte :=
  [0x48, 0x63, 0xd2, 0xb8, 0x09, 0x00, 0x00, 0x00, 0x4c, 0x63, 0xd1, 0x4d, 0x63, 0xc0, 0x0f, 0x05,
   0x48, 0x89, 0xc7, 0x48, 0x3d, 0x01, 0xf0, 0xff, 0xff, 0x73, 0x3d, 0x48, 0xb9, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x80, 0x00, 0x00, 0x48, 0x8d, 0x14, 0x30, 0x48, 0x39, 0xd1, 0x72, 0x02, 0xc3, 0x90,
   0xb8, 0x0b, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9,
   0x0f, 0x05, 0xc7, 0x05, 0xb8, 0xc1, 0x02, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x48, 0xc7, 0xc0, 0xff,
   0xff, 0xff, 0xff, 0xc3, 0x0f, 0x1f, 0x40, 0x00, 0xf7, 0xdf, 0x89, 0x3d, 0xa4, 0xc1, 0x02, 0x00,
   0xeb, 0xea]

/-- The callee-saved registers, and `rsi`/`r9`, which `mmap` leaves alone. -/
def mmapKept : List Nat := [3, 5, 6, 9, 12, 13, 14, 15]

/-- `mmap`'s continuation: at `ra` with RSP popped and RAX = `v`, either `-1` or
fresh zero pages. -/
abbrev mmapK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (len : Nat) (p : Perm) (os : OS)
    (dq' : DFrac) (pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f' v L, ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[0]! = v ∧ (f' .GPR)[4]! = sp + 8 ∧
      (∀ i ∈ mmapKept, (f' .GPR)[i]! = Gr[i]!) ∧
      ((v = -1 ∧ L = 0) ∨ (MmapOk v L ∧ L = pageUp len))⌝ -∗
    bytesAt v p (List.replicate L 0) -∗ osIs os -∗ errno -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`mmap(NULL, len, prot, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)`.** -/
theorem mmap_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {sp ra : Addr} {dq' : DFrac}
    {pm' : Perm} (hcfg : Cfg f) (hrip : f .RIP = 0x411080#64) (hsp : (f .GPR)[4]! = sp)
    (ha : (f .GPR)[7]! = 0) (hlen : 0 < (f .GPR)[6]!.toNat)
    (hfl : ((f .GPR)[1]!.setWidth 32).signExtend 64 = 0x22#64)
    (hfd : ((f .GPR)[8]!.setWidth 32).signExtend 64 = -1) (h9 : (f .GPR)[9]! = 0)
    (hpr' : pm'.r = true) :
    ⊢ codeAt 0x411080#64 mmapCode -∗ osIs os -∗ errno -∗ bytesQ sp dq' pm' (qword ra) -∗
      mmapK E Φ sp ra (f .GPR)[6]!.toNat
        (Perm.ofProt (((f .GPR)[2]!.setWidth 32).signExtend 64)) os dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  subst hsp
  iintro #Hc Hos He Hr HK
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, *, vector_set!_getElem!_ne] at hgpr
  iapply (wp_sys_mmap (os := os) ?hcall hcfg.TF ?hnr ?ha ?hlen ?hfl ?hfd ?hof) $$ Hc Hos
  case hcall =>
    intro μ os hcode
    have := code_fetch hcode (by decide) (x := 0x41108e#64) (n := 2) (v := syscallInsn)
      (by decide) (by decide +kernel)
    simp only [atSyscall, hrip]
    exact ⟨this.2, this.1⟩
  all_goals try (simp (disch := decide) only [sysArg_0, sysArg_1, sysArg_2,
    sysArg_3, sysArg_4, sysArg_5, gpr_0, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self,
    ha, h9])
  all_goals try (first | decide | (simp; done) | exact hlen)
  iintro %v %L %rcx %r11 %hv Hb Hos
  have hcfg' := (hcfg.set_gpr (sysRetGprs f v rcx r11)).set_rip (f .RIP + 2)
  have hrip' : ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)) .RIP = 0x411090#64 := by
    simp only [Regs.set_same, hrip]; rfl
  have hgpr' : ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)) .GPR =
      (((((((Gr.set! 2 ((Gr[2]!.setWidth 32).signExtend 64)).set! 0 9#64).set! 10 34#64).set! 8 (-1)).set!
        0 v).set! 1 rcx).set! 11 r11) := by
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, sysRetGprs, hgpr,
      vector_set_eq_set!]
  generalize (f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2) = f1 at hcfg' hrip' hgpr' ⊢
  clear hcfg hrip hgpr hzf hsf hpf hcf hof
  revert hcfg' hrip' hgpr'; intro hcfg hrip hgpr
  generalize hG1 : (((((((Gr.set! 2 ((Gr[2]!.setWidth 32).signExtend 64)).set! 0 9#64).set! 10 34#64).set! 8
    (-1)).set! 0 v).set! 1 rcx).set! 11 r11) = G1 at hgpr
  have h1k : ∀ i ∈ 4 :: mmapKept, G1[i]! = Gr[i]! := by
    intro i hi
    simp only [mmapKept, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rw [← hG1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have h10 : G1[0]! = v := by
    rw [← hG1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h4 : G1[4] = Gr[4] := by simpa using h1k 4 (by simp)
  clear hG1
  xstep Hc; xstep Hc; xstep Hc
  simp only [Functions.RAX, h10] at hrip
  rcases hv with ⟨he, rfl⟩ | ⟨hok, rfl⟩
  · -- the kernel failed: `errno = -v`, return -1
    obtain ⟨e, he1, he2, rfl⟩ := he
    rw [if_pos (by
      have : ¬ (-(BitVec.ofNat 64 e)).toNat < 18446744073709547521 := by
        simp [BitVec.toNat_neg]; omega
      simp only [BitVec.usubOverflow, BitVec.toNat_ofNat] at this ⊢
      simp only [this, decide_false, BitVec.ofBool_false]; rfl)] at hrip
    ihave He := errno_open $$ He
    icases He with ⟨%w, He⟩
    xstep Hc
    have hw : gpr32 f1 7 = -((-(BitVec.ofNat 64 e)).setWidth 32) := by
      simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self]
      bv_decide
    xstep Hc with He writes (bytesOf 4 (-((-(BitVec.ofNat 64 e)).setWidth 32)))
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
    · exact writes_store _
    · rw [hw]; exact hdat.store (n := 4) (by simp) (by decide) _
    ihave He := errno_intro $$ He
    xstep Hc
    xstep Hc
    xstep Hc with Hr (v := ra)
    · simpa [h4] using hdat.load8 hfit
    · simpa [h4] using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hk : ∀ i ∈ mmapKept, (f1 .GPR)[i]! = Gr[i]! := by
      intro i hi
      have := h1k i (List.mem_cons_of_mem _ hi)
      simp only [mmapKept, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa (disch := decide) only [vector_set!_getElem!_ne] using this
    have h0 : (f1 .GPR)[0]! = -1 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
    have h4' : (f1 .GPR)[4]! = Gr[4]! + 8 := by
      rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), h1k 4 (by simp)]
    ihave Hb := bytesQ_nil_move (b := -1) (bs := List.replicate 0 0) rfl $$ Hb
    iapply HK $$ %f1 %(-1) %0 %⟨hcfg, hrip, h0, h4', hk, .inl ⟨rfl, rfl⟩⟩ Hb Hos He Hr
  · obtain ⟨hal, hv⟩ := hok
    rw [if_neg (by
      have : v.toNat < 18446744073709547521 := by
        have := X86.Sys.userTop; simp [X86.Sys.userTop] at hv; omega
      simp only [BitVec.usubOverflow, BitVec.toNat_ofNat] at this ⊢
      simp only [this, decide_true, BitVec.ofBool_true]; decide)] at hrip
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have h6 : G1[6]! = Gr[6]! := h1k 6 (by simp [mmapKept])
    have hle : Gr[6]!.toNat ≤ pageUp Gr[6]!.toNat := by simp only [pageUp, pageSize]; omega
    have hv' : v.toNat + Gr[6]!.toNat ≤ 2 ^ 47 - 4096 := by
      have := hv; unfold X86.Sys.userTop at this; have : pageSize = 4096 := rfl; omega
    have hsum : (v + Gr[6]!).toNat = v.toNat + Gr[6]!.toNat := by
      simp only [BitVec.toNat_add]; omega
    have hnb : (140737488355328#64).usubOverflow (v + Gr[6]!) = false := by
      unfold BitVec.usubOverflow; rw [hsum]; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
    rw [h10, h6, hnb, if_neg (by decide)] at hrip
    xstep Hc with Hr (v := ra)
    · simpa [h4] using hdat.load8 hfit
    · simpa [h4] using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hk : ∀ i ∈ mmapKept, (f1 .GPR)[i]! = Gr[i]! := by
      intro i hi
      have := h1k i (List.mem_cons_of_mem _ hi)
      simp only [mmapKept, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa (disch := decide) only [vector_set!_getElem!_ne] using this
    have h0 : (f1 .GPR)[0]! = v := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h10]
    have h4' : (f1 .GPR)[4]! = Gr[4]! + 8 := by
      rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), h1k 4 (by simp)]
    iapply HK $$ %f1 %v %(pageUp Gr[6]!.toNat)
      %⟨hcfg, hrip, h0, h4', hk, .inr ⟨⟨hal, hv⟩, rfl⟩⟩ Hb Hos He Hr

end SafeJIT.X86.Sep
