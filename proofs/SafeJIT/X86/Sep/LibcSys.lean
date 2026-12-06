/-
The syscall wrappers of `src/libc/syscall.c` in the x86 separation logic.

`mmap` (at `0x40b6e0`):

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
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.LibcSys
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ArchSem LeanX86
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

def mmapCode : List Byte :=
  [0x48, 0x63, 0xd2, 0xb8, 0x09, 0x00, 0x00, 0x00, 0x4c, 0x63, 0xd1, 0x4d, 0x63, 0xc0, 0x0f, 0x05,
   0x48, 0x89, 0xc7, 0x48, 0x3d, 0x01, 0xf0, 0xff, 0xff, 0x73, 0x3d, 0x48, 0xb9, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x80, 0x00, 0x00, 0x48, 0x8d, 0x14, 0x30, 0x48, 0x39, 0xd1, 0x72, 0x02, 0xc3, 0x90,
   0xb8, 0x0b, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9,
   0x0f, 0x05, 0xc7, 0x05, 0x58, 0xcb, 0x03, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x48, 0xc7, 0xc0, 0xff,
   0xff, 0xff, 0xff, 0xc3, 0x0f, 0x1f, 0x40, 0x00, 0xf7, 0xdf, 0x89, 0x3d, 0x44, 0xcb, 0x03, 0x00,
   0xeb, 0xea]

variable [G : EngineGS]

theorem mmap_code : textCode ⊢ codeAt 0x40b6e0#64 mmapCode := textCode_code (by decide +kernel)

/-! ## `errno` -/

theorem errno_intro {w : BitVec (8 * 4)} : bytesAt 0x448284#64 rwPerm (bytesOf 4 w) ⊢ errno := by
  unfold errno; iintro H; iexists w; rw [ptsN_eq_bytes]; iexact H
theorem errno_open : errno ⊢ ∃ w : BitVec (8 * 4), bytesAt 0x448284#64 rwPerm (bytesOf 4 w) := by
  unfold errno; iintro ⟨%w, H⟩; iexists w; rw [ptsN_eq_bytes]; iexact H

/-! ## `mmap` -/

set_option maxHeartbeats 400000 in
spec_holds mmap_spec := by
  replace hrip : f .RIP = 0x40b6e0#64 := hrip
  generalize hG : f .GPR = Gr at *
  subst hsp
  iintro #Ht Hos He Hr HK
  ihave #Hc := mmap_code $$ Ht
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, *, vector_set!_getElem!_ne] at hgpr
  iapply (wp_sys_mmap (os := os) ?hcall hcfg.TF ?hnr ?ha ?hlen ?hfl ?hfd ?hof) $$ Hc Hos
  case hcall =>
    intro μ os hcode
    have := code_fetch hcode (by decide) (x := 0x40b6ee#64) (n := 2) (v := syscallInsn)
      (by decide) (by decide +kernel)
    simp only [atSyscall, hrip]
    exact ⟨this.2, this.1⟩
  all_goals try (simp (disch := decide) only [sysArg_0, sysArg_1, sysArg_2,
    sysArg_3, sysArg_4, sysArg_5, gpr_0, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self,
    ha, h9])
  all_goals try (first | decide | (simp; done) | exact hlen)
  iintro %v %L %rcx %r11 %hv Hb Hos
  have hcfg' := (hcfg.set_gpr (sysRetGprs f v rcx r11)).set_rip (f .RIP + 2)
  have hrip' : ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)) .RIP = 0x40b6f0#64 := by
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

/-! ## `munmap`, `mprotect`, `clock_gettime` -/

omit G in
/-- The wrappers' `lea 0xfff(%rax),%rdx; cmp $0xffe,%rdx; jbe` error test. -/
theorem jbe_isErr (v : BitVec 64) :
    (BitVec.ofBool ((v + 4095#64).usubOverflow 4094#64) = 1#1 ∨
      BitVec.ofBool (v + 4095#64 - 4094#64 == 0) = 1#1) ↔ Proc.Sys.isErr v := by
  rw [← sysFailed_iff]; unfold sysFailed; bv_decide

def munmapCode : List Byte :=
  [0xb8, 0x0b, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9,
   0x0f, 0x05, 0x48, 0x8d, 0x90, 0xff, 0x0f, 0x00, 0x00, 0x48, 0x81, 0xfa, 0xfe, 0x0f, 0x00, 0x00,
   0x76, 0x06, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xf7, 0xd8, 0x89, 0x05, 0x04, 0xcb, 0x03, 0x00,
   0xb8, 0xff, 0xff, 0xff, 0xff, 0xc3]

theorem munmap_code : textCode ⊢ codeAt 0x40b750#64 munmapCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 4000000 in
spec_holds munmap_spec := by
  replace hrip : f .RIP = 0x40b750#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht Hos He Hb Hr HK
  ihave #Hc := munmap_code $$ Ht
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  try simp (disch := decide) only [gpr32, *, vector_set!_getElem!_ne] at hgpr
  iapply (wp_sys_munmap (os := os) ?hcall hcfg.TF ?hnr ?hd ?hal ?hlen hpg) $$ Hc Hos Hb
  case hcall =>
    intro μ os hcode
    have := code_fetch hcode (by decide) (x := 0x40b760#64) (n := 2) (v := syscallInsn)
      (by decide) (by decide +kernel)
    simp only [atSyscall, hrip]
    exact ⟨this.2, this.1⟩
  all_goals try (simp (disch := decide) only [sysArg_0, sysArg_1,
    gpr_0, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (first | decide | (simp; done) | exact hlen | exact hal)
  iintro %v %ds' %rcx %r11 %hv Hb Hos
  have hcfg' := (hcfg.set_gpr (sysRetGprs f v rcx r11)).set_rip (f .RIP + 2)
  have hrip' : ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)) .RIP = 0x40b762#64 := by
    simp only [Regs.set_same, hrip]; rfl
  have hgpr' : ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)) .GPR =
      ((((((((Gr.set! 0 11#64).set! 2 0#64).set! 10 0#64).set! 8 0#64).set! 9 0#64).set! 0 v).set! 1 rcx).set! 11 r11) := by
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, sysRetGprs, hgpr,
      vector_set_eq_set!]
  generalize (f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2) = f1 at hcfg' hrip' hgpr' ⊢
  clear hcfg hrip hgpr hzf hsf hpf hcf hof
  revert hcfg' hrip' hgpr'; intro hcfg hrip hgpr
  xstep Hc; xstep Hc; xstep Hc
  rcases hv with ⟨he, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos ((jbe_isErr v).2 he)] at hrip
    ihave He := errno_open $$ He
    icases He with ⟨%w, He⟩
    xstep Hc
    have hw : gpr32 f1 0 = -(v.setWidth 32) := by
      simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne]
      bv_decide
    xstep Hc with He writes (bytesOf 4 (-(v.setWidth 32)))
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
    · exact writes_store _
    · rw [hw]; exact hdat.store (n := 4) (by simp) (by decide) _
    ihave He := errno_intro $$ He
    xstep Hc
    xstep Hc with Hr (v := ra)
    · simpa (disch := decide) only [hgpr, vector_set!_getElem!_ne] using hdat.load8 hfit
    · simpa (disch := decide) [hgpr, vector_set!_getElem!_ne] using
        hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f1 %⟨hcfg, hrip, ?_, ?_⟩ [Hb Hos He] Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    · intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    iexists ds'
    isplitl []
    · ipureintro; left; constructor
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
      · rfl
    iframe Hb Hos He
  · rw [if_neg (by decide)] at hrip
    xstep Hc with Hr (v := ra)
    · simpa (disch := decide) only [hgpr, vector_set!_getElem!_ne] using hdat.load8 hfit
    · simpa (disch := decide) [hgpr, vector_set!_getElem!_ne] using
        hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f1 %⟨hcfg, hrip, ?_, ?_⟩ [Hb Hos He] Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    · intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    iexists []
    isplitl []
    · ipureintro; right; constructor
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · rfl
    iframe Hb Hos He

def mprotectCode : List Byte :=
  [0x48, 0x63, 0xd2, 0xb8, 0x0a, 0x00, 0x00, 0x00, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31,
   0xc9, 0x0f, 0x05, 0x48, 0x8d, 0x90, 0xff, 0x0f, 0x00, 0x00, 0x48, 0x81, 0xfa, 0xfe, 0x0f, 0x00,
   0x00, 0x76, 0x05, 0xc3, 0x0f, 0x1f, 0x40, 0x00, 0xf7, 0xd8, 0x89, 0x05, 0xc4, 0xca, 0x03, 0x00,
   0xb8, 0xff, 0xff, 0xff, 0xff, 0xc3]

theorem mprotect_code : textCode ⊢ codeAt 0x40b790#64 mprotectCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 4000000 in
spec_holds mprotect_spec := by
  replace hrip : f .RIP = 0x40b790#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht Hos He Hb Hr HK
  ihave #Hc := mprotect_code $$ Ht
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  try simp (disch := decide) only [gpr32, *] at hgpr
  iapply (wp_sys_mprotect (os := os) ?hcall hcfg.TF ?hnr ?hd ?hal ?hlen hpg) $$ Hc Hos Hb
  case hcall =>
    intro μ os hcode
    have := code_fetch hcode (by decide) (x := 0x40b7a1#64) (n := 2) (v := syscallInsn)
      (by decide) (by decide +kernel)
    simp only [atSyscall, hrip]
    exact ⟨this.2, this.1⟩
  all_goals try (simp (disch := decide) only [sysArg_0, sysArg_1, sysArg_2,
    gpr_0, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (first | decide | (simp; done) | exact hlen | exact hal)
  iintro %v %p' %rcx %r11 %hv Hb Hos
  have hcfg' := (hcfg.set_gpr (sysRetGprs f v rcx r11)).set_rip (f .RIP + 2)
  have hrip' : ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)) .RIP = 0x40b7a3#64 := by
    simp only [Regs.set_same, hrip]; rfl
  have hgpr' : ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)) .GPR =
      ((((((((Gr.set! 2 ((Gr[2]!.setWidth 32).signExtend 64)).set! 0 10#64).set! 10 0#64).set! 8 0#64).set! 9 0#64).set! 0 v).set! 1 rcx).set! 11 r11) := by
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, sysRetGprs, hgpr,
      vector_set_eq_set!]
  generalize (f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2) = f1 at hcfg' hrip' hgpr' ⊢
  clear hcfg hrip hgpr hzf hsf hpf hcf hof
  revert hcfg' hrip' hgpr'; intro hcfg hrip hgpr
  xstep Hc; xstep Hc; xstep Hc
  rcases hv with ⟨he, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos ((jbe_isErr v).2 he)] at hrip
    ihave He := errno_open $$ He
    icases He with ⟨%w, He⟩
    xstep Hc
    have hw : gpr32 f1 0 = -(v.setWidth 32) := by
      simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne]
      bv_decide
    xstep Hc with He writes (bytesOf 4 (-(v.setWidth 32)))
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
    · exact writes_store _
    · rw [hw]; exact hdat.store (n := 4) (by simp) (by decide) _
    ihave He := errno_intro $$ He
    xstep Hc
    xstep Hc with Hr (v := ra)
    · simpa (disch := decide) only [hgpr, vector_set!_getElem!_ne] using hdat.load8 hfit
    · simpa (disch := decide) [hgpr, vector_set!_getElem!_ne] using
        hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f1 %⟨hcfg, hrip, ?_, ?_⟩ [Hb Hos He] Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    · intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    iexists p'
    isplitl []
    · ipureintro; left; constructor
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
      · rfl
    iframe Hb Hos He
  · rw [if_neg (by decide)] at hrip
    xstep Hc with Hr (v := ra)
    · simpa (disch := decide) only [hgpr, vector_set!_getElem!_ne] using hdat.load8 hfit
    · simpa (disch := decide) [hgpr, vector_set!_getElem!_ne] using
        hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f1 %⟨hcfg, hrip, ?_, ?_⟩ [Hb Hos He] Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    · intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    iexists _
    isplitl []
    · ipureintro; right; constructor
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · rfl
    iframe Hb Hos He

def clock_gettimeCode : List Byte :=
  [0x48, 0x63, 0xff, 0xb8, 0xe4, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0,
   0x45, 0x31, 0xc9, 0x0f, 0x05, 0x48, 0x8d, 0x90, 0xff, 0x0f, 0x00, 0x00, 0x48, 0x81, 0xfa, 0xfe,
   0x0f, 0x00, 0x00, 0x76, 0x0b, 0xc3, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xf7, 0xd8, 0x89, 0x05, 0x7c, 0xca, 0x03, 0x00, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xc3]

theorem clock_gettime_code : textCode ⊢ codeAt 0x40b7d0#64 clock_gettimeCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 4000000 in
spec_holds clock_gettime_spec := by
  replace hrip : f .RIP = 0x40b7d0#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht Hos He Hb Hr HK
  ihave #Hc := clock_gettime_code $$ Ht
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  try simp (disch := decide) only [gpr32, *] at hgpr
  iapply (wp_sys_clock_gettime (os := os) ?hcall hcfg.TF ?hnr ?hd hpw) $$ Hc Hos Hb
  case hcall =>
    intro μ os hcode
    have := code_fetch hcode (by decide) (x := 0x40b7e3#64) (n := 2) (v := syscallInsn)
      (by decide) (by decide +kernel)
    simp only [atSyscall, hrip]
    exact ⟨this.2, this.1⟩
  all_goals try (simp (disch := decide) only [sysArg_1,
    gpr_0, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (first | decide | (simp; done) | exact hlen | exact hal)
  iintro %v %w' %rcx %r11 %hv Hos Hb
  have hcfg' := (hcfg.set_gpr (sysRetGprs f v rcx r11)).set_rip (f .RIP + 2)
  have hrip' : ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)) .RIP = 0x40b7e5#64 := by
    simp only [Regs.set_same, hrip]; rfl
  have hgpr' : ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)) .GPR =
      (((((((((Gr.set! 7 ((Gr[7]!.setWidth 32).signExtend 64)).set! 0 228#64).set! 2 0#64).set! 10 0#64).set! 8 0#64).set! 9 0#64).set! 0 v).set! 1 rcx).set! 11 r11) := by
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, sysRetGprs, hgpr,
      vector_set_eq_set!]
  generalize (f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2) = f1 at hcfg' hrip' hgpr' ⊢
  clear hcfg hrip hgpr hzf hsf hpf hcf hof
  revert hcfg' hrip' hgpr'; intro hcfg hrip hgpr
  xstep Hc; xstep Hc; xstep Hc
  rcases hv with he | rfl
  · rw [if_pos ((jbe_isErr v).2 he)] at hrip
    ihave He := errno_open $$ He
    icases He with ⟨%w, He⟩
    xstep Hc
    have hw : gpr32 f1 0 = -(v.setWidth 32) := by
      simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne]
      bv_decide
    xstep Hc with He writes (bytesOf 4 (-(v.setWidth 32)))
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
    · exact writes_store _
    · rw [hw]; exact hdat.store (n := 4) (by simp) (by decide) _
    ihave He := errno_intro $$ He
    xstep Hc
    xstep Hc with Hr (v := ra)
    · simpa (disch := decide) only [hgpr, vector_set!_getElem!_ne] using hdat.load8 hfit
    · simpa (disch := decide) [hgpr, vector_set!_getElem!_ne] using
        hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f1 %⟨hcfg, hrip, ?_, ?_⟩ [Hb Hos He] Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    · intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    iexists w'
    isplitl []
    · ipureintro; left
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
    iframe Hb Hos He
  · rw [if_neg (by decide)] at hrip
    xstep Hc with Hr (v := ra)
    · simpa (disch := decide) only [hgpr, vector_set!_getElem!_ne] using hdat.load8 hfit
    · simpa (disch := decide) [hgpr, vector_set!_getElem!_ne] using
        hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f1 %⟨hcfg, hrip, ?_, ?_⟩ [Hb Hos He] Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    · intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    iexists w'
    isplitl []
    · ipureintro; right
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    iframe Hb Hos He

/-! ## `__syscall_ret` and `__syscall` -/

def syscallRetCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x48, 0x81, 0xff, 0x01, 0xf0, 0xff, 0xff, 0x73, 0x04, 0xc3, 0x0f, 0x1f, 0x00,
   0xf7, 0xd8, 0x89, 0x05, 0xac, 0xcb, 0x03, 0x00, 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3]

theorem syscallRet_code : textCode ⊢ codeAt 0x40b6c0#64 syscallRetCode :=
  textCode_code (by decide +kernel)

set_option maxHeartbeats 4000000 in
spec_holds syscall_ret_spec := by
  replace hrip : f .RIP = 0x40b6c0#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht He Hr HK
  ihave #Hc := syscallRet_code $$ Ht
  xstep Hc; xstep Hc; xstep Hc
  have hf : sysFailed Gr[7]! ↔ BitVec.ofBool (Gr[7]!.usubOverflow 18446744073709547521#64) = 0#1 := by
    unfold sysFailed; bv_decide
  by_cases h : sysFailed Gr[7]!
  · rw [if_pos (hf.1 h)] at hrip
    ihave He := errno_open $$ He
    icases He with ⟨%w, He⟩
    xstep Hc
    have hw : gpr32 f 0 = -(Gr[7]!.setWidth 32) := by
      simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self]
      bv_decide
    xstep Hc with He writes (bytesOf 4 (-(Gr[7]!.setWidth 32)))
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
    · exact writes_store _
    · rw [hw]; exact hdat.store (n := 4) (by simp) (by decide) _
    ihave He := errno_intro $$ He
    xstep Hc
    xstep Hc with Hr (v := ra)
    · simpa (disch := decide) only [hgpr, vector_set!_getElem!_ne] using hdat.load8 hfit
    · simpa (disch := decide) [hgpr, vector_set!_getElem!_ne] using
        hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f %⟨hcfg, hrip, ?_, ?_⟩ [He] Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    · intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    isplitl []
    · ipureintro
      rw [hgpr, sysRetVal, if_pos h]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
    iexact He
  · rw [if_neg (fun h' => h (hf.2 h'))] at hrip
    xstep Hc with Hr (v := ra)
    · simpa (disch := decide) only [hgpr, vector_set!_getElem!_ne] using hdat.load8 hfit
    · simpa (disch := decide) [hgpr, vector_set!_getElem!_ne] using
        hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f %⟨hcfg, hrip, ?_, ?_⟩ [He] Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    · intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    isplitl []
    · ipureintro
      rw [hgpr, sysRetVal, if_neg h]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    iexact He

def syscallCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x4d, 0x89, 0xc2, 0x48, 0x89, 0xf7, 0x4d, 0x89, 0xc8, 0x48, 0x89, 0xd6, 0x4c,
   0x8b, 0x4c, 0x24, 0x08, 0x48, 0x89, 0xca, 0x0f, 0x05, 0xc3]

theorem syscall_code : textCode ⊢ codeAt 0x40b6a0#64 syscallCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 4000000 in
spec_holds syscall_spec := by
  replace hrip : f .RIP = 0x40b6a0#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht Ha HK
  ihave #Hc := syscall_code $$ Ht
  rw [ptsN_eq_bytes, bytesOf_qword]
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  xstep Hc with Ha (v := a6)
  · simpa using (huser 0 (by simp [qword])).canonical
  · simpa using hdat.load8 hfit
  · simpa using hdat.readable hfit hpr (n := 8) (off := 0) (by simp [qword])
  xstep Hc
  iapply HK $$ %f %⟨hcfg, hrip, ?_⟩ Ha
  rw [hgpr, syscallRegs]; vset_ext

end SafeJIT.X86.Sep
