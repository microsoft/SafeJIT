/-
The compiler's state in memory on x86: `xrealloc` on growable buffers and `emit_byte`
(`emit_byte.isra.0`, at `0x4019c0`, `src/compiler.c`).

    4019c0: push %rbp; push %rbx; sub $0x8,%rsp
    4019c6: movslq 0x18(%rdi),%rdx; cmp $0xffff,%edx; je 401a67
    4019d6: mov %rdi,%rbx; mov %esi,%ebp; cmp 0x1c(%rdi),%edx; je 401a10
    4019e0: mov 0x28(%rdi),%rax
    4019e4: mov 0x20(%rbx),%rcx; mov $0xffffffff,%esi; mov %si,(%rcx,%rdx,2)
    4019f1: movb $0x0,(%rax,%rdx,1); movslq 0x18(%rbx),%rax; mov 0x10(%rbx),%rdx
    4019fd: lea 0x1(%rax),%ecx; mov %ecx,0x18(%rbx); mov %bpl,(%rdx,%rax,1)
    401a07: add $0x8,%rsp; pop %rbx; pop %rbp; ret
    401a10: test %edx,%edx; jne 401a60; mov $0x100,%esi; mov $0x100,%edx
    401a1e: mov %edx,0x1c(%rbx); mov 0x10(%rbx),%rdi; call xrealloc
    401a2a: movslq 0x1c(%rbx),%rsi; mov 0x20(%rbx),%rdi; mov %rax,0x10(%rbx); add %rsi,%rsi
    401a39: call xrealloc; movslq 0x1c(%rbx),%rsi; mov 0x28(%rbx),%rdi; mov %rax,0x20(%rbx)
    401a4a: call xrealloc; movslq 0x18(%rbx),%rdx; mov %rax,0x28(%rbx); jmp 4019e4
    401a60: add %edx,%edx; movslq %edx,%rsi; jmp 401a1e
    401a67: mov $0x418058,%edi; xor %eax,%eax; call syntax_error
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompState
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.CompErrTail

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `emit_byte.isra.0`, `0x4019c0`–`0x401a73`. -/
def ebCode : List Byte :=
  [0x55, 0x53, 0x48, 0x83, 0xec, 0x08, 0x48, 0x63, 0x57, 0x18, 0x81, 0xfa, 0xff, 0xff, 0x00, 0x00,
   0x0f, 0x84, 0x91, 0x00, 0x00, 0x00, 0x48, 0x89, 0xfb, 0x89, 0xf5, 0x3b, 0x57, 0x1c, 0x74, 0x30,
   0x48, 0x8b, 0x47, 0x28, 0x48, 0x8b, 0x4b, 0x20, 0xbe, 0xff, 0xff, 0xff, 0xff, 0x66, 0x89, 0x34,
   0x51, 0xc6, 0x04, 0x10, 0x00, 0x48, 0x63, 0x43, 0x18, 0x48, 0x8b, 0x53, 0x10, 0x8d, 0x48, 0x01,
   0x89, 0x4b, 0x18, 0x40, 0x88, 0x2c, 0x02, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0xc3, 0x66, 0x90,
   0x85, 0xd2, 0x75, 0x4c, 0xbe, 0x00, 0x01, 0x00, 0x00, 0xba, 0x00, 0x01, 0x00, 0x00, 0x89, 0x53,
   0x1c, 0x48, 0x8b, 0x7b, 0x10, 0xe8, 0x86, 0x47, 0x00, 0x00, 0x48, 0x63, 0x73, 0x1c, 0x48, 0x8b,
   0x7b, 0x20, 0x48, 0x89, 0x43, 0x10, 0x48, 0x01, 0xf6, 0xe8, 0x72, 0x47, 0x00, 0x00, 0x48, 0x63,
   0x73, 0x1c, 0x48, 0x8b, 0x7b, 0x28, 0x48, 0x89, 0x43, 0x20, 0xe8, 0x61, 0x47, 0x00, 0x00, 0x48,
   0x63, 0x53, 0x18, 0x48, 0x89, 0x43, 0x28, 0xeb, 0x8b, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xb7, 0xbf, 0x58, 0x80, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0xdd,
   0xf8, 0xff, 0xff]

variable [G : EngineGS]

theorem eb_code : textCode ⊢ codeAt 0x4019c0#64 ebCode := textCode_code (by decide +kernel)

/-! ## Pure lemmas -/

theorem xcs_hB_append (hs : List (BitVec 16)) (h : BitVec 16) :
    halfsBytes (hs ++ [h]) = halfsBytes hs ++ bytesOf 2 h := by
  simp [halfsBytes]

theorem xcs_sext {a : Nat} (ha : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := cs_sext_ofNat ha

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

omit J in
/-- A buffer reallocated to `n ≥ |bs|` bytes. -/
theorem xcs_gbuf_xr {p p' : Addr} {n : Nat} {bs rest : List Byte} (h1 : bs.length ≤ n) :
    (⌜p' = p ∧ n ≤ (bs ++ rest).length⌝ ∗ oldBlk p (bs ++ rest) ∨
        mblock p' n (bs ++ rest ++ List.replicate (n - (bs ++ rest).length) 0)) -∗ gbuf p' n bs := by
  iintro (⟨%h, Ho⟩ | Hm)
  · unfold gbuf; iexists rest; rw [h.1]
    isplitr
    · ipureintro; simp only [List.length_append] at h; omega
    iexact Ho
  · unfold gbuf; iexists rest ++ List.replicate (n - (bs ++ rest).length) 0
    unfold mblock
    icases Hm with ⟨%hm, H1, H2, Hb⟩
    isplitr
    · ipureintro; simp only [List.length_append] at hm ⊢; omega
    iright; unfold mblock
    rw [← List.append_assoc, hm.2.2.2]
    isplitr
    · ipureintro; exact ⟨hm.1, hm.2.1, hm.2.2.1, rfl⟩
    iframe H1; iframe H2; iexact Hb

spec_holds xrealloc_gbuf := by
  iintro #HR #HΦ Hs HW Hg Hb K
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #HI, -⟩
  ihave #Hro := roImg_rt $$ HI
  unfold rtWorld; icases HW with ⟨%os, Hos, HS, He, HA, HW⟩
  ihave ⟨%rest, %hr, Ho⟩ := (show gbuf (f .GPR)[7]! cap bs ⊢ iprop(∃ rest : List Byte,
    ⌜bs.length ≤ cap ∧ cap ≤ bs.length + rest.length⌝ ∗ oldBlk (f .GPR)[7]! (bs ++ rest)) by
      unfold gbuf; exact .rfl) $$ Hg
  iapply xrealloc_spec (f := f) (os := os) (Φ := Φ) (pm := pm) (bs := bs ++ rest) hcfg hrip hpr' hpm
    $$ Ht Hro HΦ Hs Hos HS He HA Ho Hb
  iintro %f' %hc ⟨Hm, HA, Hs, Hos, HS, He⟩ Hr
  have hsz : xmSize (f .GPR)[6]! = n := by
    rw [h6]; simp only [xmSize]
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega
  rw [hsz]
  iapply K $$ %f' %hc [Hs Hos HS He HA HW Hm] Hr
  simp only []
  iframe Hs
  isplitl [Hos HS He HA HW]
  · iexists os; iframe Hos; iframe HS; iframe He; iframe HA; iexact HW
  · iapply xcs_gbuf_xr (n := n) hn $$ Hm

end heap

section tail
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 8000000 in
/-- `emit_byte` from `0x4019e4` (`rax = pt`, `rdx = len`): `depth[len] = -1`, `is_target[len] = 0`,
`code[len++] = b`, restore and return. -/
theorem xeb_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {sp s pc pd pt : Addr} {cap : Nat}
    {code tgt : List Byte} {depth : List (BitVec 16)} {w0 : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4019e4#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = s) (h0 : (f .GPR)[0]! = pt)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (h5 : (f .GPR)[5]!.setWidth 8 = Gr[6]!.setWidth 8) (hr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hlt : code.length < cap) (hcap : cap < 2 ^ 17) (hd : depth.length = code.length)
    (ht : tgt.length = code.length) :
    ⊢ codeAt 0x4019c0#64 ebCode -∗ ptsN (sp - 24) (.own 1) rwPerm 8 w0 -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
      bytesQ sp dq' pm' (qword ra) -∗
      ptsN (s + 16#64) (.own 1) rwPerm 8 pc -∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (s + 32#64) (.own 1) rwPerm 8 pd -∗
      gbuf pc cap code -∗ gbuf pd (2 * cap) (halfsBytes depth) -∗ gbuf pt cap tgt -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 24) 3 -∗ bytesQ sp dq' pm' (qword ra) -∗
        ptsN (s + 16#64) (.own 1) rwPerm 8 pc -∗
        ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (s + 32#64) (.own 1) rwPerm 8 pd -∗
        gbuf pc cap (code ++ [Gr[6]!.setWidth 8]) -∗ gbuf pd (2 * cap) (halfsBytes (depth ++ [-1])) -∗
        gbuf pt cap (tgt ++ [0]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc S0 S1 S2 Hra Hpc Hlen Hpd Bc Bd Bt K
  ihave ⟨%vd, %⟨hd1, hd2⟩, Hd, Kd⟩ := gbuf_push (p := pd) 2 (by rw [hB_length]; omega) (by omega) $$ Bd
  ihave ⟨%vt, %⟨ht1, ht2⟩, Hb1, Kt⟩ := gbuf_push (p := pt) 1 (by omega) (by omega) $$ Bt
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := pc) 1 (by omega) (by omega) $$ Bc
  rw [hB_length, hd] at hd1 ⊢
  rw [ht] at ht1 ⊢
  simp only [ptsN_eq_bytes]
  xstep Hc with Hpd (v := pd)
  all_goals try (rw [h3])
  all_goals try mside
  xstep Hc
  obtain ⟨m1, hm1⟩ : ∃ v : BitVec 16, v = 0xffff#16 := ⟨_, rfl⟩
  have ad : G0[2]! <<< 1#2 = BitVec.ofNat 64 (2 * code.length) := by
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  xstep Hc with Hd writes (bytesOf 2 m1)
  all_goals try (rw [ad])
  all_goals try (subst hm1; pside)
  obtain ⟨z1, hz1⟩ : ∃ v : BitVec 8, v = 0#8 := ⟨_, rfl⟩
  xstep Hc with Hb1 writes (bytesOf 1 z1)
  all_goals try (rw [h0, h2])
  all_goals try (subst hz1; pside)
  xstep Hc with Hlen (v := BitVec.ofNat 32 code.length)
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc with Hpc (v := pc)
  all_goals try (rw [h3])
  all_goals try mside
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (code.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 code.length) = BitVec.ofNat 64 code.length :=
    cs_sext_ofNat (by omega)
  xstep Hc with Hb writes (bytesOf 1 (Gr[6]!.setWidth 8))
  all_goals try (rw [hsx])
  all_goals try (rw [h5])
  all_goals try pside
  xstep Hc
  xstep Hc with S1 (v := Gr[3]!)
  all_goals try (rw [h4, show sp - 24 + 8#64 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc with S2 (v := Gr[5]!)
  all_goals try (rw [h4, show sp - 24 + 8#64 + 8 = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4, show sp - 24 + 8#64 + 8 + 8 = sp by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact hr _ (by decide)
  ihave S0 := ptsN_of_bytes $$ S0
  ihave S0 := slots_of_ptsN $$ S0
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S0 := slots_cat 1 1 (by bv_omega) $$ S0 S1
  ihave S0 := slots_cat 2 1 (by bv_omega) $$ S0 S2
  subst hl1 hm1 hz1
  rw [xcs_hB_append, show (-1 : BitVec 16) = 65535#16 by decide,
    show tgt ++ [0] = tgt ++ bytesOf 1 0#8 by rfl,
    show code ++ [Gr[6]!.setWidth 8] = code ++ bytesOf 1 (Gr[6]!.setWidth 8) by
      simp only [bytesOf, List.append_cancel_left_eq, List.cons.injEq, _root_.and_true]; bv_decide]
  ihave Bc := Kc $$ Hb
  ihave Bd := Kd $$ Hd
  ihave Bt := Kt $$ Hb1
  iapply K $$ %f %hret S0 Hra Hpc Hlen Hpd Bc Bd Bt

end tail

theorem xeb_slot {a : Addr} {w : BitVec 64} : ⊢ bytesAt a rwPerm (qword w) -∗ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

section grow
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

/-- After an `xrealloc` call from `emit_byte`'s frame: back at `rip` with `rbx = s`, the frame
and `[5, 12, 13, 14, 15]` intact. -/
abbrev xebR (f2 : Regs) (rip sp s : Addr) (H : Vector (BitVec 64) 16) : Prop :=
  Cfg f2 ∧ f2 .RIP = rip ∧ (f2 .GPR)[4]! = sp - 24 ∧ (f2 .GPR)[3]! = s ∧
    ∀ i ∈ [5, 12, 13, 14, 15], (f2 .GPR)[i]! = H[i]!

set_option maxHeartbeats 8000000 in
/-- `0x401a1e`: `fs->cap = nc; fs->code = xrealloc(fs->code, nc)`. -/
theorem xeb_g1 {H : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp s pc : Addr} {cap nc : Nat}
    {code : List Byte} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401a1e#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = s) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc) (hk : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = H[i]!)
    (hn : code.length ≤ nc) (hn0 : 0 < nc) (hn1 : nc < 2 ^ 31) :
    ⊢ codeAt 0x4019c0#64 ebCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 176) 18 -∗ slots (sp - 32) 1 -∗
      rtWorld -∗ ptsN (s + 28#64) (.own 1) rwPerm 4 wc -∗ ptsN (s + 16#64) (.own 1) rwPerm 8 pc -∗
      gbuf pc cap code -∗
      (∀ f2, ⌜xebR f2 0x401a2a#64 sp s H⌝ -∗ slots (sp - 176) 18 -∗ slots (sp - 32) 1 -∗ rtWorld -∗
        ptsN (s + 28#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ ptsN (s + 16#64) (.own 1) rwPerm 8 pc -∗
        gbuf (f2 .GPR)[0]! nc code -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Hs1 HW Hcap Hpc Bc K
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  simp only [ptsN_eq_bytes]
  obtain ⟨c1, hc1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 nc := ⟨_, rfl⟩
  have hx : gpr32 f 2 = c1 := by
    simp only [gpr32, hG, h2, hc1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hcap writes (bytesOf 4 c1)
  all_goals try (rw [h3])
  all_goals try (rw [hx])
  all_goals try pside
  xstep Hc with Hpc (v := pc)
  all_goals try (rw [h3])
  all_goals try mside
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401a2a#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = pc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xrealloc_gbuf (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := cap) (n := nc) (bs := code) hcfg hrip rfl h6c hn hn0 (by omega)
  rw [h4c, h7c, show sp - 32 - 144 = sp - 176 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  rw [← hc1]
  iapply K $$ %f2 %⟨hcfg2, hrip2, by rw [h42]; bv_omega, by rw [hk2 3 (by decide), hk1 3 (by decide), h3],
    fun i hi => by
      rw [hk2 i (by simp at hi ⊢; omega), hk1 i (by simp at hi ⊢; omega), hk i hi]⟩
    Hs H0 HW Hcap Hpc Bc

set_option maxHeartbeats 8000000 in
/-- `0x401a2a`: `fs->depth = xrealloc(fs->depth, 2 * nc)` (after storing the new code buffer). -/
theorem xeb_g2 {H : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp s p0 pb : Addr} {cap nc : Nat}
    {bs : List Byte} {wo : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401a2a#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = s) (h0 : (f .GPR)[0]! = p0)
    (hk : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = H[i]!)
    (hn : bs.length ≤ (2 * nc)) (hn0 : 0 < nc) (hn1 : nc < 2 ^ 31) :
    ⊢ codeAt 0x4019c0#64 ebCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 176) 18 -∗ slots (sp - 32) 1 -∗
      rtWorld -∗ ptsN (s + 28#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗
      ptsN (s + 32#64) (.own 1) rwPerm 8 pb -∗ ptsN (s + 16#64) (.own 1) rwPerm 8 wo -∗
      gbuf pb cap bs -∗
      (∀ f2, ⌜xebR f2 0x401a3e#64 sp s H⌝ -∗ slots (sp - 176) 18 -∗ slots (sp - 32) 1 -∗ rtWorld -∗
        ptsN (s + 28#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ ptsN (s + 32#64) (.own 1) rwPerm 8 pb -∗
        ptsN (s + 16#64) (.own 1) rwPerm 8 p0 -∗
        gbuf (f2 .GPR)[0]! (2 * nc) bs -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Hs1 HW Hcap Hpb Hpw Bb K
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  simp only [ptsN_eq_bytes]
  xstep Hc with Hcap (v := BitVec.ofNat 32 nc)
  all_goals try (rw [h3])
  all_goals try pside
  have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 nc) = BitVec.ofNat 64 nc := cs_sext_ofNat (by omega)
  xstep Hc with Hpb (v := pb)
  all_goals try (rw [h3])
  all_goals try mside
  xstep Hc with Hpw writes (bytesOf 8 p0)
  all_goals try (rw [h3])
  all_goals try (rw [h0])
  all_goals try mside
  xstep Hc
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401a3e#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = pb := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 (2 * nc) := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hk1 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xrealloc_gbuf (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := cap) (n := (2 * nc)) (bs := bs) hcfg hrip rfl h6c hn (by omega) (by omega)
  rw [h4c, h7c, show sp - 32 - 144 = sp - 176 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bb H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bb⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  iapply K $$ %f2 %⟨hcfg2, hrip2, by rw [h42]; bv_omega, by rw [hk2 3 (by decide), hk1 3 (by decide), h3],
    fun i hi => by
      rw [hk2 i (by simp at hi ⊢; omega), hk1 i (by simp at hi ⊢; omega), hk i hi]⟩
    Hs H0 HW Hcap Hpb Hpw Bb

set_option maxHeartbeats 8000000 in
/-- `0x401a3e`: `fs->is_target = xrealloc(fs->is_target, nc)` (after storing the new depth buffer). -/
theorem xeb_g3 {H : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp s p0 pb : Addr} {cap nc : Nat}
    {bs : List Byte} {wo : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401a3e#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = s) (h0 : (f .GPR)[0]! = p0)
    (hk : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = H[i]!)
    (hn : bs.length ≤ nc) (hn0 : 0 < nc) (hn1 : nc < 2 ^ 31) :
    ⊢ codeAt 0x4019c0#64 ebCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 176) 18 -∗ slots (sp - 32) 1 -∗
      rtWorld -∗ ptsN (s + 28#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗
      ptsN (s + 40#64) (.own 1) rwPerm 8 pb -∗ ptsN (s + 32#64) (.own 1) rwPerm 8 wo -∗
      gbuf pb cap bs -∗
      (∀ f2, ⌜xebR f2 0x401a4f#64 sp s H⌝ -∗ slots (sp - 176) 18 -∗ slots (sp - 32) 1 -∗ rtWorld -∗
        ptsN (s + 28#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ ptsN (s + 40#64) (.own 1) rwPerm 8 pb -∗
        ptsN (s + 32#64) (.own 1) rwPerm 8 p0 -∗
        gbuf (f2 .GPR)[0]! nc bs -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Hs1 HW Hcap Hpb Hpw Bb K
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  simp only [ptsN_eq_bytes]
  xstep Hc with Hcap (v := BitVec.ofNat 32 nc)
  all_goals try (rw [h3])
  all_goals try pside
  have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 nc) = BitVec.ofNat 64 nc := cs_sext_ofNat (by omega)
  xstep Hc with Hpb (v := pb)
  all_goals try (rw [h3])
  all_goals try mside
  xstep Hc with Hpw writes (bytesOf 8 p0)
  all_goals try (rw [h3])
  all_goals try (rw [h0])
  all_goals try mside
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401a4f#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = pb := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx]
  have hk1 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xrealloc_gbuf (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := cap) (n := nc) (bs := bs) hcfg hrip rfl h6c hn (by omega) (by omega)
  rw [h4c, h7c, show sp - 32 - 144 = sp - 176 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bb H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bb⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  iapply K $$ %f2 %⟨hcfg2, hrip2, by rw [h42]; bv_omega, by rw [hk2 3 (by decide), hk1 3 (by decide), h3],
    fun i hi => by
      rw [hk2 i (by simp at hi ⊢; omega), hk1 i (by simp at hi ⊢; omega), hk i hi]⟩
    Hs H0 HW Hcap Hpb Hpw Bb

set_option maxHeartbeats 8000000 in
/-- `emit_byte`'s grow path from `0x401a1e` (`edx = esi = nc`): store the new capacity,
`xrealloc` the three buffers, and append. -/
theorem xeb_grow {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp s pc pd pt : Addr}
    {cap nc : Nat} {code tgt : List Byte} {depth : List (BitVec 16)} {w0 : BitVec 64} {wc : BitVec 32}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401a1e#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = s) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h5 : (f .GPR)[5]!.setWidth 8 = Gr[6]!.setWidth 8) (hr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hn1 : code.length < nc) (hn2 : nc < 2 ^ 17) (hl : code.length < 0xffff)
    (hd : depth.length = code.length) (ht : tgt.length = code.length) :
    ⊢ codeAt 0x4019c0#64 ebCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 176) 18 -∗ slots (sp - 32) 1 -∗
      rtWorld -∗ ptsN (sp - 24) (.own 1) rwPerm 8 w0 -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
      bytesQ sp dq' pm' (qword ra) -∗
      ptsN (s + 16#64) (.own 1) rwPerm 8 pc -∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (s + 28#64) (.own 1) rwPerm 4 wc -∗ ptsN (s + 32#64) (.own 1) rwPerm 8 pd -∗
      ptsN (s + 40#64) (.own 1) rwPerm 8 pt -∗
      gbuf pc cap code -∗ gbuf pd (2 * cap) (halfsBytes depth) -∗ gbuf pt cap tgt -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 176) 18 -∗ slots (sp - 32) 1 -∗ slots (sp - 24) 3 -∗
        rtWorld -∗ bytesQ sp dq' pm' (qword ra) -∗
        bufAt s (code ++ [Gr[6]!.setWidth 8]) (depth ++ [-1]) (tgt ++ [0]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Hs1 HW S0 S1 S2 Hra Hpc Hlen Hcap Hpd Hpt Bc Bd Bt K
  have hk : ∀ i ∈ [5, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := fun i _ => by rw [hG]
  iapply xeb_g1 (H := G0) (cap := cap) (nc := nc) hcfg hrip (by rw [hG, h4]) (by rw [hG, h3])
    (by rw [hG, h2]) (by rw [hG, h6]) hk (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs Hs1 HW Hcap Hpc Bc
  iintro %f1 %⟨hcfg1, hrip1, h41, h31, hk1⟩ Hs Hs1 HW Hcap Hpc Bc
  iapply xeb_g2 (H := G0) (cap := 2 * cap) (nc := nc) hcfg1 hrip1 h41 h31 rfl hk1
    (by rw [hB_length]; omega) (by omega) (by omega) $$ Hc HR HΦ Hs Hs1 HW Hcap Hpd Hpc Bd
  iintro %f2 %⟨hcfg2, hrip2, h42, h32, hk2⟩ Hs Hs1 HW Hcap Hpd Hpc Bd
  iapply xeb_g3 (H := G0) (cap := cap) (nc := nc) hcfg2 hrip2 h42 h32 rfl hk2
    (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs Hs1 HW Hcap Hpt Hpd Bt
  iintro %f3 %⟨hcfg3, hrip3, h43, h33, hk3⟩ Hs Hs1 HW Hcap Hpt Hpd Bt
  clear hcfg1 hrip1 hcfg2 hrip2 hcfg hrip
  generalize hp1 : (f1 .GPR)[0]! = p1 at *
  generalize hp2 : (f2 .GPR)[0]! = p2 at *
  generalize hp3 : (f3 .GPR)[0]! = p3 at *
  rw [ptsN_eq_bytes 4 (s + 24#64), ptsN_eq_bytes 8 (s + 40#64)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 code.length)
  all_goals try (rw [h33])
  all_goals try pside
  xstep Hc with Hpt writes (bytesOf 8 p3)
  all_goals try (rw [h33])
  all_goals try (rw [hp3])
  all_goals try mside
  xstep Hc
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hpt := ptsN_of_bytes $$ Hpt
  iapply xeb_tail (Gr := Gr) (pc := p1) (pd := p2) (pt := p3) (cap := nc) (code := code) (tgt := tgt)
    (depth := depth) hpr' hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h43])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h33])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hp3])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
        rw [hk3 5 (by decide), ← h5])
    (fun i hi => by
      rw [hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        rw [hk3 _ (by decide), ← hr _ (by decide)])
    hn1 (by omega) hd ht $$ Hc S0 S1 S2 Hra Hpc Hlen Hpd Bc Bd Bt
  iintro %f' %hret Hsl Hra Hpc Hlen Hpd Bc Bd Bt
  iapply K $$ %f' %hret Hs Hs1 Hsl HW Hra
  unfold bufAt
  iexists p1, p2, p3, nc
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show (code ++ [Gr[6]!.setWidth 8]).length = code.length + 1 by simp]
  iframe Hpc Hlen Hcap Hpd Hpt Bc Bd Bt

set_option maxHeartbeats 8000000 in
/-- `0x401a10` (`len == cap`): the new capacity `nc = len ? 2 * len : 256`, then grow. -/
theorem xeb_g0 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp s pc pd pt : Addr}
    {code tgt : List Byte} {depth : List (BitVec 16)} {w0 : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401a10#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = s) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (h5 : (f .GPR)[5]!.setWidth 8 = Gr[6]!.setWidth 8) (hr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hl : code.length < 0xffff) (hd : depth.length = code.length) (ht : tgt.length = code.length) :
    ⊢ codeAt 0x4019c0#64 ebCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 176) 18 -∗ slots (sp - 32) 1 -∗
      rtWorld -∗ ptsN (sp - 24) (.own 1) rwPerm 8 w0 -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
      bytesQ sp dq' pm' (qword ra) -∗
      ptsN (s + 16#64) (.own 1) rwPerm 8 pc -∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (s + 28#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ ptsN (s + 32#64) (.own 1) rwPerm 8 pd -∗
      ptsN (s + 40#64) (.own 1) rwPerm 8 pt -∗
      gbuf pc code.length code -∗ gbuf pd (2 * code.length) (halfsBytes depth) -∗ gbuf pt code.length tgt -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 176) 18 -∗ slots (sp - 32) 1 -∗ slots (sp - 24) 3 -∗
        rtWorld -∗ bytesQ sp dq' pm' (qword ra) -∗
        bufAt s (code ++ [Gr[6]!.setWidth 8]) (depth ++ [-1]) (tgt ++ [0]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Hs1 HW S0 S1 S2 Hra Hpc Hlen Hcap Hpd Hpt Bc Bd Bt K
  have hx : gpr32 f 2 = BitVec.ofNat 32 code.length := by
    simp only [gpr32, hG, h2]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx] at hzf
  xstep Hc
  by_cases hz : code.length = 0
  · rw [if_neg (by rw [hz]; decide)] at hrip
    xstep Hc
    xstep Hc
    iapply xeb_grow (Gr := Gr) (cap := code.length) (nc := 256) hpr' hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5)
      (fun i hi => by
        rw [hgpr]
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
      (by omega) (by omega) hl hd ht $$ Hc HR HΦ Hs Hs1 HW S0 S1 S2 Hra Hpc Hlen Hcap Hpd Hpt Bc Bd Bt K
  · rw [if_pos (by
      have : BitVec.ofNat 32 code.length ≠ 0 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have h' : (BitVec.ofNat 32 code.length == 0) = false := beq_eq_false_iff_ne.mpr this
      rw [h']; rfl)] at hrip
    have hx2 : gpr32 f 2 = BitVec.ofNat 32 code.length := by
      simp only [gpr32, hgpr, h2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx2] at hgpr
    have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * code.length) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp; omega
    xstep Hc
    rw [hy] at hgpr
    xstep Hc
    iapply xeb_grow (Gr := Gr) (cap := code.length) (nc := 2 * code.length) hpr' hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          apply BitVec.eq_of_toNat_eq; simp; omega)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          exact cs_sext_ofNat (by omega))
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5)
      (fun i hi => by
        rw [hgpr]
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
      (by omega) (by omega) hl hd ht $$ Hc HR HΦ Hs Hs1 HW S0 S1 S2 Hra Hpc Hlen Hcap Hpd Hpt Bc Bd Bt K

end grow

theorem xeb_sw (x : BitVec 64) : ((x.setWidth 32).setWidth 64).setWidth 8 = x.setWidth 8 := by
  bv_decide

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
variable {E : CoPset} {Φ : Byte → IP}

theorem xeb_msg : RoHas 0x418058#64 (cMsg "function too large" ++ [0]) := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- `0x401a67`: `syntax_error("function too large")`. -/
theorem xeb_err {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x401a67#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hal : sp.toNat % 16 = 8) (hsl : 1832 ≤ sp.toNat) :
    ⊢ codeAt 0x4019c0#64 ebCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1824) 224 -∗
      slots (sp - 32) 1 -∗ rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs Hs1 HW
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  xstep Hc
  xstep Hc
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401a73#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = 0x418058#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h7c]; exact xeb_msg) (by decide) (by decide)
  rw [h4c, show sp - 32 - 1792 = sp - 1824 by bv_omega] at M
  iapply M $$ HC HV Hs HW HΦ

set_option maxHeartbeats 8000000 in
spec_holds emit_byte_spec := by
  replace hrip : f .RIP = 0x4019c0#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x4019c0#64 ebCode := cCtx_rt.trans (rtCtx_text.trans eb_code)
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, Gr[7]! = s := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  rw [hs]
  iintro #HC #HΦ HV Hs HW HB Hra K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := hTC $$ HC
  unfold bufAt
  icases HB with ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hpt, Bc, Bd, Bt⟩
  ihave ⟨Hs, Hs4⟩ := (slots_split (b := sp - 32) 224 4 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hs18⟩ := (slots_split (b := sp - 176) 206 18 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs1, Hs3⟩ := (slots_split (b := sp - 24) 1 3 (by bv_omega)).1 $$ Hs4
  ihave ⟨⟨%w0, S0⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w1, S1⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w2, S2⟩, -⟩ := slots_succ.1 $$ Hs3
  rw [ptsN_eq_bytes 8 (sp - 16) w1, ptsN_eq_bytes 8 (sp - 8) w2]
  xstep Hc with S2 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  rw [show sp - 8 - 8 - 8#64 = sp - 24 by bv_omega] at hgpr
  have h7 : (f .GPR)[7]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hs]
  rw [ptsN_eq_bytes 4 (s + 24#64) (BitVec.ofNat 32 code.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 code.length)
  all_goals try (rw [hs])
  all_goals try pside
  have hx : gpr32 f 2 = BitVec.ofNat 32 code.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx] at hzf
  xstep Hc
  rw [cs_sext_ofNat (by omega)] at hgpr
  by_cases hz : code.length = 0xffff
  · rw [if_pos (by rw [hz]; decide)] at hrip
    ihave Hs := slots_cat (b := sp - 176) 206 18 (by bv_omega) $$ Hs Hs18
    iapply xeb_err (sp := sp) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      hal hsl $$ Hc HC HΦ HV Hs Hs1 HW
  have hne : (BitVec.ofNat 32 code.length - 65535#32 == 0) = false := by
    simp only [beq_eq_false_iff_ne]; intro h; apply hz
    have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
  rw [if_neg (by rw [hne]; decide)] at hrip
  xstep Hc
  have hx6 : gpr32 f 6 = Gr[6]!.setWidth 32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [hx6] at hgpr
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 code.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  rw [ptsN_eq_bytes 4 (s + 28#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [hs])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  obtain ⟨hcl, hcap, hlf, hd, ht⟩ := hinv
  have h3 : (f .GPR)[3]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs]
  have h4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h5 : (f .GPR)[5]!.setWidth 8 = Gr[6]!.setWidth 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact xeb_sw _
  have hr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := fun i hi => by
    rw [hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have hl : code.length < 0xffff := by omega
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  by_cases hc : code.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    iapply xeb_g0 (Gr := Gr) (sp := sp) (s := s) (pm := pm) hpr' hcfg hrip h4 h3 h2 h5 hr hl hd ht
      $$ Hc HR HΦ Hs18 Hs1 HW S0 S1 S2 Hra Hpc Hlen Hcap Hpd Hpt Bc Bd Bt
    iintro %f' %hret Hs18 Hs1 Hs3 HW Hra B
    ihave Hs := slots_cat (b := sp - 176) 206 18 (by bv_omega) $$ Hs Hs18
    ihave Hs1 := slots_cat (b := sp - 24) 1 3 (by bv_omega) $$ Hs1 Hs3
    ihave Hs := slots_cat (b := sp - 32) (206 + 18) (1 + 3) (by bv_omega) $$ Hs Hs1
    iapply K $$ %f' %hret [Hs HW HV B] Hra
    isplitl [Hs]
    · iexact Hs
    iframe HW HV
    unfold bufAt
    iexact B
  · have hne2 : (BitVec.ofNat 32 code.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    rw [ptsN_eq_bytes 8 (s + 40#64) pt]
    xstep Hc with Hpt (v := pt)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    all_goals try (rw [hs])
    all_goals try mside
    ihave Hpt := ptsN_of_bytes $$ Hpt
    iapply xeb_tail (Gr := Gr) (sp := sp) (s := s) (cap := cap) hpr' hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          exact xeb_sw _)
      (fun i hi => by
        rw [hgpr]
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne])
      (by omega) hcap hd ht $$ Hc S0 S1 S2 Hra Hpc Hlen Hpd Bc Bd Bt
    iintro %f' %hret Hs3 Hra Hpc Hlen Hpd Bc Bd Bt
    ihave Hs := slots_cat (b := sp - 176) 206 18 (by bv_omega) $$ Hs Hs18
    ihave Hs1 := slots_cat (b := sp - 24) 1 3 (by bv_omega) $$ Hs1 Hs3
    ihave Hs := slots_cat (b := sp - 32) (206 + 18) (1 + 3) (by bv_omega) $$ Hs Hs1
    iapply K $$ %f' %hret [Hs HW HV Hpc Hlen Hcap Hpd Hpt Bc Bd Bt] Hra
    isplitl [Hs]
    · iexact Hs
    iframe HW HV
    iexists pc, pd, pt, cap
    isplitr
    · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [show (code ++ [Gr[6]!.setWidth 8]).length = code.length + 1 by simp]
    iframe Hpc Hlen Hcap Hpd Hpt Bc Bd Bt

end main

end SafeJIT.X86.Sep
