/-
`ALUI.part.0` (`0x408d50`, `src/x86_64/jit.c`): `emit(j, 0, w, 0x83, op, false, d, 0)` and an
inlined `put8(j, imm)`.

    408d50: push %rbp; xor %r9d,%r9d; mov %r8d,%ebp; mov %esi,%r8d; push %rbx; xor %esi,%esi
    408d5d: mov %rdi,%rbx; sub $0x8,%rsp; push $0x0; push %rcx; mov $0x83,%ecx; call emit
    408d71: pop %rax; movslq 0x10(%rbx),%rdx; pop %rcx; cmp 0x14(%rbx),%edx; je 408d98
    408d7c: mov 0x8(%rbx),%rax
    408d80: lea 0x1(%rdx),%ecx; mov %ecx,0x10(%rbx); mov %bpl,(%rax,%rdx,1)
    408d8a: add $0x8,%rsp; pop %rbx; pop %rbp; ret
    408d98: test %edx,%edx; jne 408dc0; mov $0x1000,%esi; mov $0x1000,%edx
    408da6: mov %edx,0x14(%rbx); mov 0x8(%rbx),%rdi; call xrealloc
    408db2: movslq 0x10(%rbx),%rdx; mov %rax,0x8(%rbx); jmp 408d80
    408dc0: add %edx,%edx; movslq %edx,%rsi; jmp 408da6
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.Emitter
import SafeJITX86.Sep.CompState

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `ALUI.part.0`, `0x408d50`–`0x408dc7`. -/
def xa8Code : List Byte :=
  [0x55, 0x45, 0x31, 0xc9, 0x44, 0x89, 0xc5, 0x41, 0x89, 0xf0, 0x53, 0x31, 0xf6, 0x48, 0x89, 0xfb,
   0x48, 0x83, 0xec, 0x08, 0x6a, 0x00, 0x51, 0xb9, 0x83, 0x00, 0x00, 0x00, 0xe8, 0x4f, 0xfb, 0xff,
   0xff, 0x58, 0x48, 0x63, 0x53, 0x10, 0x59, 0x3b, 0x53, 0x14, 0x74, 0x1c, 0x48, 0x8b, 0x43, 0x08,
   0x8d, 0x4a, 0x01, 0x89, 0x4b, 0x10, 0x40, 0x88, 0x2c, 0x10, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d,
   0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x85, 0xd2, 0x75, 0x24, 0xbe, 0x00, 0x10, 0x00,
   0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53, 0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0xfe, 0xd3,
   0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0xeb, 0xc4, 0x0f, 0x1f, 0x40, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xdf]

variable [G : EngineGS]

theorem xa8_code : textCode ⊢ codeAt 0x408d50#64 xa8Code := textCode_code (by decide +kernel)

section tail
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 8000000 in
/-- From `0x408d80` (`rax = buf`, `rdx = len < cap`): `buf[len++] = bpl`, restore and return. -/
theorem xa8_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {sp j b : Addr} {cap : Nat}
    {code : List Byte} {w0 : BitVec 64} {y : Byte}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x408d80#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = j) (h0 : (f .GPR)[0]! = b)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 code.length)
    (h5 : (f .GPR)[5]!.setWidth 8 = y) (hr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hlt : code.length < cap) :
    ⊢ codeAt 0x408d50#64 xa8Code -∗ ptsN (sp - 24) (.own 1) rwPerm 8 w0 -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
      bytesQ sp dq' pm' (qword ra) -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 24) 3 -∗ bytesQ sp dq' pm' (qword ra) -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [y]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc S0 S1 S2 Hra Hlen Bc K
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  simp only [ptsN_eq_bytes]
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (code.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h3])
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc with Hb writes (bytesOf 1 y)
  all_goals try (rw [h0, h2])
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
  subst hl1
  have hy : code ++ [y] = code ++ bytesOf 1 y := by
    simp only [bytesOf, List.append_cancel_left_eq, List.cons.injEq, _root_.and_true]; bv_decide
  rw [hy]
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %hret S0 Hra Hlen Bc

end tail

section grow
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

/-- `xrealloc_gbuf` with the components of the world `xrealloc` uses instead of `rtWorld`. -/
theorem xa8_xrealloc_os {f : Regs} {os : OS} {pm : Perm} {cap n : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &xrealloc#64) (hpr' : pm'.r = true)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 n) (hn : bs.length ≤ n) (hn0 : 0 < n) (hn1 : n < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 144) 18 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ gbuf (f .GPR)[7]! cap bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        slots ((f .GPR)[4]! - 144) 18 ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗
        gbuf (f' .GPR)[0]! n bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos HS He HA Hg Hb K
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #HI, -⟩
  ihave #Hro := roImg_rt $$ HI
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
  iapply K $$ %f' %hc [Hs Hos HS He HA Hm] Hr
  simp only []
  iframe Hs; iframe Hos; iframe HS; iframe He; iframe HA
  iapply xcs_gbuf_xr (n := n) hn $$ Hm

set_option maxHeartbeats 8000000 in
/-- The grow path from `0x408da6` (`edx = rsi = nc`): `j->cap = nc; j->buf = xrealloc(j->buf, nc)`,
then append. -/
theorem xa8_grow {os : OS} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j b : Addr} {nc : Nat}
    {code : List Byte} {w0 : BitVec 64} {wc : BitVec 32} {y : Byte}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x408da6#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h5 : (f .GPR)[5]!.setWidth 8 = y) (hr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hn : code.length < nc) (hn1 : nc < 2 ^ 31) :
    ⊢ codeAt 0x408d50#64 xa8Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 176) 18 -∗ slots (sp - 32) 1 -∗
      osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ ptsN (sp - 24) (.own 1) rwPerm 8 w0 -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
      bytesQ sp dq' pm' (qword ra) -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' b', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 176) 18 -∗ slots (sp - 32) 1 -∗ slots (sp - 24) 3 -∗
        osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ bytesQ sp dq' pm' (qword ra) -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (code ++ [y]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs Hs1 Hos HS He HA S0 S1 S2 Hra Hpb Hlen Hcap Bc K
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (j + 20#64) wc, ptsN_eq_bytes 8 (j + 8#64) b,
    ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 code.length), ptsN_eq_bytes 8 (sp - 32) w1]
  obtain ⟨c1, hc1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 nc := ⟨_, rfl⟩
  have hx : gpr32 f 2 = c1 := by
    simp only [gpr32, hG, h2, hc1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hcap writes (bytesOf 4 c1)
  all_goals try (rw [h3])
  all_goals try (rw [hx])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h3])
  all_goals try mside
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408db2#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xa8_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := code.length) (n := nc) (bs := code) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 32 - 144 = sp - 176 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos HS He HA Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, HS, He, HA, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = j := by rw [hk2 3 (by decide), hk1 3 (by decide), h3]
  xstep Hc with Hlen (v := BitVec.ofNat 32 code.length)
  all_goals try (rw [h32])
  all_goals try pside
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hc1 hb2
  iapply xa8_tail (Gr := Gr) (sp := sp) (j := j) (b := G2[0]!) (cap := nc) (code := code) (y := y) hpr' hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h42]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h32)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
        rw [hk2 5 (by decide), hk1 5 (by decide), h5])
    (fun i hi => by
      rw [hgpr]
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        rw [hk2 _ (by decide), hk1 _ (by decide)] <;> exact hr _ (by decide))
    hn $$ Hc S0 S1 S2 Hra Hlen Bc
  iintro %f' %hret S3 Hra Hlen Bc
  iapply K $$ %f' %(G2[0]!) %hret Hs H0 S3 Hos HS He HA Hra Hpb Hlen Hcap Bc

theorem xa8_gbuf_len {p : Addr} {cap : Nat} {bs : List Byte} :
    gbuf p cap bs ⊢ ⌜bs.length ≤ cap⌝ ∗ gbuf p cap bs := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  isplitr
  · ipureintro; exact hr.1
  iexists rest
  isplitr
  · ipureintro; exact hr
  iexact Ho

set_option maxHeartbeats 8000000 in
/-- After `emit` returns (`0x408d71`): pop the stack arguments and `put8(j, bpl)`. -/
theorem xa8_after {os : OS} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j : Addr}
    {bs : List Byte} {y : Byte} {w0 v1 v2 : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x408d71#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h3 : (f .GPR)[3]! = j)
    (h5 : (f .GPR)[5]!.setWidth 8 = y) (hr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x408d50#64 xa8Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 272) 29 -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 v1 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 v2 -∗
      osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ ptsN (sp - 24) (.own 1) rwPerm 8 w0 -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
      bytesQ sp dq' pm' (qword ra) -∗ xjBuf j bs -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 272) 34 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ xjBuf j (bs ++ [y]) -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs P1 P2 Hos HS He HA S0 S1 S2 Hra HB K
  unfold xjBuf
  icases HB with ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩
  ihave ⟨%hle, Bc⟩ := xa8_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 8 (sp - 40) v1, ptsN_eq_bytes 8 (sp - 32) v2,
    ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with P1 (v := v1)
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h3])
  all_goals try pside
  have h4a : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have h3a : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  xstep Hc with P2 (v := v2)
  all_goals try (rw [h4a])
  all_goals try (rw [show G0[4]! + 8 = sp - 32 by rw [h4]; bv_omega])
  all_goals try mside
  have h3b : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; first | exact h3 | exact h3a
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [h3b])
  all_goals try (rw [h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have hk3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hk5 : (f .GPR)[5]!.setWidth 8 = y := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
  have hkr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := fun i hi => by
    rw [hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;>
      exact hr _ (by decide)
  clear hgpr
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P1 := slots_of_ptsN $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P2 := slots_of_ptsN $$ P2
  ihave Hs := slots_cat 29 1 (by bv_omega) $$ Hs P1
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    ihave ⟨Hs, Hs18⟩ := (slots_split (b := sp - 176) 12 18 (by bv_omega)).1 $$ Hs
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    have fin : ∀ (nc : Nat), bs.length < nc → nc ≤ max 4096 (2 * (bs.length + 1)) →
        ⊢ slots (sp - 272) 12 -∗
          (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 272) 34 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ xjBuf j (bs ++ [y]) -∗
            bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
          (∀ (f' : Regs) (b' : Addr), ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 176) 18 -∗
          slots (sp - 32) 1 -∗ slots (sp - 24) 3 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ bytesQ sp dq' pm' (qword ra) -∗
          ptsN (j + 8#64) (.own 1) rwPerm 8 b' -∗
          ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs.length + 1)) -∗
          ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc (bs ++ [y]) -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) := by
      intro nc hn1 hn2
      iintro Hs K %f' %b' %hret Hs18 Hs1 S3 Hos HS He HA Hra Hpb Hlen Hcap Bc
      ihave Hs := slots_cat 12 18 (by bv_omega) $$ Hs Hs18
      ihave Hs := slots_cat 30 1 (by bv_omega) $$ Hs Hs1
      ihave Hs := slots_cat 31 3 (by bv_omega) $$ Hs S3
      iapply K $$ %f' %hret Hs Hos HS He HA [Hpb Hlen Hcap Bc] Hra
      unfold xjBuf
      iexists b', nc
      isplitr
      · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [show (bs ++ [y]).length = bs.length + 1 by simp]
      iframe Hpb Hlen Hcap Bc
    unfold xjBuf at fin
    by_cases hz : bs.length = 0
    · rw [if_neg (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      ihave K := (fin 4096 (by omega) (by omega)) $$ Hs K
      iapply xa8_grow (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) (y := y) hpr' hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk3])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk5])
        (fun i hi => by
          rw [hgpr]
          simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;>
            exact hkr _ (by decide))
        (by omega) (by omega) $$ Hc HR HΦ Hs18 P2 Hos HS He HA S0 S1 S2 Hra Hpb Hlen Hcap Bc K
    · rw [if_pos (by
        have : BitVec.ofNat 32 bs.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 bs.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; rfl)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * bs.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      ihave K := (fin (2 * bs.length) (by omega) (by omega)) $$ Hs K
      iapply xa8_grow (Gr := Gr) (j := j) (b := b) (nc := 2 * bs.length) (code := bs) (y := y) hpr' hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk3])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk5])
        (fun i hi => by
          rw [hgpr]
          simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;>
            exact hkr _ (by decide))
        (by omega) (by omega) $$ Hc HR HΦ Hs18 P2 Hos HS He HA S0 S1 S2 Hra Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    rw [ptsN_eq_bytes 8 (j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try (rw [h3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xa8_tail (Gr := Gr) (sp := sp) (j := j) (b := b) (cap := cap) (code := bs) (y := y) hpr' hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk3])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk2])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk5])
      (fun i hi => by
        rw [hgpr]
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;>
          exact hkr _ (by decide))
      (by omega) $$ Hc S0 S1 S2 Hra Hlen Bc
    iintro %f' %hret S3 Hra Hlen Bc
    ihave Hs := slots_cat 30 1 (by bv_omega) $$ Hs P2
    ihave Hs := slots_cat 31 3 (by bv_omega) $$ Hs S3
    iapply K $$ %f' %hret Hs Hos HS He HA [Hpb Hlen Hcap Bc] Hra
    iexists b, cap
    isplitr
    · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [show (bs ++ [y]).length = bs.length + 1 by simp]
    iframe Hpb Hlen Hcap Bc

end grow

theorem xa8_emitB_len (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    (SafeJIT.X86.Jit.emitB pfx w opc reg mem rm disp).length ≤ 10 := by
  cases mem <;> simp only [SafeJIT.X86.Jit.emitB, SafeJIT.X86.Jit.memB, List.length_append,
    apply_ite List.length, List.length_cons, List.length_nil, Bool.not_true, Bool.not_false,
    SafeJIT.X86.Jit.le32] <;> (repeat' split) <;> omega

theorem xa8_sw8 (x : BitVec 64) (imm : Int) (h : x.setWidth 32 = BitVec.ofInt 32 imm) :
    ((x.setWidth 32).setWidth 64).setWidth 8 = BitVec.ofInt 8 imm := by
  rw [h]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have : (2 : Nat) ^ 8 ∣ 2 ^ 32 := by decide
  rw [Nat.mod_mod_of_dvd _ (by decide)]
  omega

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds aluI8_os_spec := by
  replace hrip : f .RIP = 0x408d50#64 := hrip
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  iintro #HR #HΦ Hs Hos HS He HA HB Hra K
  ihave #Hc := (rtCtx_text.trans xa8_code) $$ HR
  ihave ⟨Hs, Hs6⟩ := (slots_split (b := sp - 48) 28 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w5, P5⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave Hs6 := slots_mv (b := sp - 40) (by bv_omega) $$ Hs6
  ihave ⟨⟨%w4, P4⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave Hs6 := slots_mv (b := sp - 32) (by bv_omega) $$ Hs6
  ihave ⟨⟨%w3, P3⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave Hs6 := slots_mv (b := sp - 24) (by bv_omega) $$ Hs6
  ihave ⟨⟨%w0, S0⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave Hs6 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs6
  ihave ⟨⟨%w1, S1⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave Hs6 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs6
  ihave ⟨⟨%w2, S2⟩, -⟩ := slots_succ.1 $$ Hs6
  rw [ptsN_eq_bytes 8 (sp - 8) w2]
  xstep Hc with S2 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc
  have hx8 : gpr32 f 8 = Gr[8]!.setWidth 32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [hx8] at hgpr
  have hx6 : gpr32 f 6 = Gr[6]!.setWidth 32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [hx6] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 16) w1]
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  have h4a : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 32) w3]
  xstep Hc with P3 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4a])
  all_goals try (rw [show sp - 8 - 8 - 8#64 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  have h4b : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 40) w4]
  xstep Hc with P4 writes (bytesOf 8 Gr[1]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [h4b])
  all_goals try (rw [show sp - 8 - 8 - 8#64 - 8 - 8 = sp - 40 by bv_omega])
  all_goals try mside
  xstep Hc
  have h4c : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 48) w5]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408d71#64 := ⟨_, rfl⟩
  xstep Hc with P5 writes (bytesOf 8 ra1)
  all_goals try (rw [h4c])
  all_goals try (rw [show sp - 8 - 8 - 8#64 - 8 - 8 - 8 = sp - 48 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hR : ∀ i ∈ calleeSaved, (f .GPR)[i]! = (if i = 3 then j else if i = 5 then
      (Gr[8]!.setWidth 32).setWidth 64 else Gr[i]!) := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7] <;> rfl
  have h4d : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have M := emit_os_spec (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (dqa := .own 1) (pa := rwPerm) (va := Gr[1]!) (vd := 0) (j := j) (bs := bs) (pfx := 0) (w := w)
    (opc := 0x83) (reg := op) (rm := d) (mem := false) (disp := 0) hcfg hrip rfl rfl
    (by rw [h4d]; bv_omega) (by rw [h4d]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [h6]; apply BitVec.eq_of_toNat_eq; simp)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    h1 rfl (by decide) hw (by decide) hop hd (by decide) (by decide) (by omega)
  rw [h4d, show sp - 48 - 224 = sp - 272 by bv_omega, show sp - 48 + 8#64 = sp - 40 by bv_omega,
    show sp - 48 + 16#64 = sp - 32 by bv_omega] at M
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P3 := ptsN_of_bytes $$ P3
  iapply M $$ HR HΦ Hs Hos HS He HA HB P5 P4 P3
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, HS, He, HA, HB, P4, P3⟩ P5
  subst hra1
  ihave P5 := xeb_slot $$ P5
  ihave Hs := slots_cat 28 1 (by bv_omega) $$ Hs P5
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  have hk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = (if i = 3 then j else if i = 5 then
      (Gr[8]!.setWidth 32).setWidth 64 else Gr[i]!) := fun i hi => (hk2 i hi).trans (hR i hi)
  iapply xa8_after (Gr := Gr) (sp := sp) (j := j) (bs := bs ++ SafeJIT.X86.Jit.emitB 0 w 0x83 op false d 0)
    (y := BitVec.ofInt 8 imm) hpr' hcfg2 hrip2 (by rw [h42]; bv_omega) (hk 3 (by decide))
    (by rw [hk 5 (by decide)]; exact xa8_sw8 _ _ h8)
    (fun i hi => by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> exact hk _ (by decide))
    (by have := xa8_emitB_len 0 w 0x83 op false d 0; simp only [List.length_append]; omega)
    $$ Hc HR HΦ Hs P4 P3 Hos HS He HA S0 S1 S2 Hra HB
  iintro %f' %hret Hs Hos HS He HA HB Hra
  iapply K $$ %f' %hret [Hs Hos HS He HA HB] Hra
  simp only []
  iframe Hs; iframe Hos; iframe HS; iframe He; iframe HA
  rw [aluI8B, ← List.append_assoc]
  iexact HB

end main


section rtw
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
spec_holds emit_spec := by
  iintro #HR #HΦ Hs HW HB Hra P1 P2 K
  unfold rtWorld; icases HW with ⟨%os, Hos, HS, He, HA, HW⟩
  iapply emit_os_spec (os := os) hcfg hrip hpr' hpa hal hsl h7 h6 h2 h1 h8 h9 hva hvd hpfx hw hopc hreg hrm
    hd1 hd2 hl $$ HR HΦ Hs Hos HS He HA HB Hra P1 P2
  iintro %f' %hc ⟨Hs, Hos, HS, He, HA, HB, P1, P2⟩ Hr
  iapply K $$ %f' %hc [Hs Hos HS He HA HW HB P1 P2] Hr
  simp only []
  iframe Hs
  isplitl [Hos HS He HA HW]
  · iexists os; iframe Hos; iframe HS; iframe He; iframe HA; iexact HW
  iframe HB; iframe P1; iexact P2

end

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.aluI8_os_spec.Stmt]
spec_holds aluI8_spec := by
  iintro #HR #HΦ Hs HW HB Hra K
  unfold rtWorld; icases HW with ⟨%os, Hos, HS, He, HA, HW⟩
  iapply aluI8_os_spec (os := os) hcfg hrip hpr' hal hsl h7 h6 h2 h1 h8 hop hw hd hi1 hi2 hl
    $$ HR HΦ Hs Hos HS He HA HB Hra
  iintro %f' %hc ⟨Hs, Hos, HS, He, HA, HB⟩ Hr
  iapply K $$ %f' %hc [Hs Hos HS He HA HW HB] Hr
  simp only []
  iframe Hs
  isplitl [Hos HS He HA HW]
  · iexists os; iframe Hos; iframe HS; iframe He; iframe HA; iexact HW
  iexact HB
end

end rtw

end SafeJIT.X86.Sep
