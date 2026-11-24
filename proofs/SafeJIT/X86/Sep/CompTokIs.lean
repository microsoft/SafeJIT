/-
`tok_is` (at `0x401300`, `src/compiler.c`) in the separation logic, on top of
`strlen_spec` and `strncmp_spec`.

    401300: push   %r12
    401302: xor    %r12d,%r12d
    401305: push   %rbp
    401306: push   %rbx
    401307: mov    (%rdi),%eax
    401309: sub    $0x3,%eax
    40130c: cmp    $0x1,%eax
    40130f: jbe    401320
    401311: mov    %r12d,%eax
    401314: pop    %rbx
    401315: pop    %rbp
    401316: pop    %r12
    401318: ret
    401319: nopl   0x0(%rax)
    401320: mov    %rdi,%rbx
    401323: mov    %rsi,%rdi
    401326: mov    %rsi,%rbp
    401329: call   410760 <strlen>
    40132e: movslq 0x10(%rbx),%rdx
    401332: cmp    %eax,%edx
    401334: jne    401311
    401336: mov    0x8(%rbx),%rdi
    40133a: mov    %rbp,%rsi
    40133d: call   4107d0 <strncmp>
    401342: pop    %rbx
    401343: pop    %rbp
    401344: test   %eax,%eax
    401346: sete   %r12b
    40134a: mov    %r12d,%eax
    40134d: pop    %r12
    40134f: ret
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompTokIs
import SafeJIT.X86.Sep.Intf.Strlen
import SafeJIT.X86.Sep.Intf.Strncmp
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `tok_is`, `0x401300`–`0x401350`. -/
def tokIsCode : List Byte :=
  [0x41, 0x54, 0x45, 0x31, 0xe4, 0x55, 0x53, 0x8b, 0x07, 0x83, 0xe8, 0x03, 0x83, 0xf8, 0x01, 0x76,
   0x0f, 0x44, 0x89, 0xe0, 0x5b, 0x5d, 0x41, 0x5c, 0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x89, 0xfb, 0x48, 0x89, 0xf7, 0x48, 0x89, 0xf5, 0xe8, 0x92, 0x9a, 0x00, 0x00, 0x48, 0x63,
   0x53, 0x10, 0x39, 0xc2, 0x75, 0xdb, 0x48, 0x8b, 0x7b, 0x08, 0x48, 0x89, 0xee, 0xe8, 0xee, 0x9a,
   0x00, 0x00, 0x5b, 0x5d, 0x85, 0xc0, 0x41, 0x0f, 0x94, 0xc4, 0x44, 0x89, 0xe0, 0x41, 0x5c, 0xc3]

variable [G : EngineGS] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt]

theorem tok_is_code : textCode ⊢ codeAt 0x401300#64 tokIsCode := textCode_code (by decide +kernel)

/-- Reassemble the token and the frame. -/
theorem ti_close {a src sp : Addr} {bs : List Byte} {t : Tok} {w0 w1 w2 w3 : BitVec 64}
    (ht : t.off + t.len ≤ bs.length ∧ t.sb.length ≤ bs.length) :
    ptsN a (.own 1) rwPerm 4 t.kind ∗
    ptsN (a + 4) (.own 1) rwPerm 4 ((t.kind.setWidth 64).extractLsb' 32 32) ∗
    ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) ∗
    ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.len) ∗
    ptsN (a + 16#64 + 4) (.own 1) rwPerm 4
      (((BitVec.ofNat 32 t.len).setWidth 64 ||| t.line.setWidth 64 <<< 32#6).extractLsb' 32 32) ∗
    ptsN (a + 24#64) (.own 1) rwPerm 8 t.num ∗
    ptsN (a + 32#64) (.own 1) rwPerm 8 t.str ∗
    ptsN (a + 40#64) (.own 1) rwPerm 8 ((BitVec.ofNat 32 t.sb.length).setWidth 64) ∗
    (⌜t.kind ≠ 2#32⌝ ∨ □ bytesQ t.str .discard rwPerm (t.sb ++ [0])) ∗
    sv (sp - 32) w0 ∗ sv (sp - 24) w1 ∗ sv (sp - 16) w2 ∗ sv (sp - 8) w3 ⊢
    tokAt a src bs t ∗ slots (sp - 32) 4 := by
  iintro ⟨K0, K0', K1, K2, K2', K3, K4, K5, KD, S0, S1, S2, S3⟩
  isplitr [S0 S1 S2 S3]
  · iapply tokAt_eq.2
    isplitr; · ipureintro; exact ht
    isplitl [K0 K0']
    · iapply ptsN_join8
      have ek : (t.kind.setWidth 64).extractLsb' 0 32 = t.kind := by
        generalize t.kind = k; bv_decide
      rw [ek]; isplitl [K0]; iexact K0; iexact K0'
    isplitl [K1]; · iexact K1
    isplitl [K2 K2']
    · iapply ptsN_join8
      have el : ∀ a b : BitVec 32, (a.setWidth 64 ||| b.setWidth 64 <<< 32#6).extractLsb' 0 32 = a := by
        intro a b; bv_decide
      rw [el]; isplitl [K2]; iexact K2; iexact K2'
    iframe
  · iapply ti_frame sp w0 w1 w2 w3; iframe

set_option maxHeartbeats 4000000 in
/-- The epilogue at `0x401311`: restore `rbx`, `rbp`, `r12` and return. -/
theorem ti_exit {E : CoPset} {Φ : Byte → IP} {ra sp : Addr} {dq' : DFrac} {pm' : Perm}
    (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x401311#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x401300#64 tokIsCode -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
        ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  simp only [ptsN_eq_bytes]
  iintro #Hc Hb Hc' Hd Hr K
  xstep Hc
  xstep Hc with Hb (v := Gr[3]!)
  all_goals try (rw [h4])
  all_goals try pside
  xstep Hc with Hc' (v := Gr[5]!)
  all_goals try (rw [h4, show sp - 24 + 8 = sp - 16 by bv_omega])
  all_goals try pside
  xstep Hc with Hd (v := Gr[12]!)
  all_goals try (rw [h4, show sp - 24 + 8 + 8 = sp - 8 by bv_omega])
  all_goals try pside
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4, show sp - 24 + 8 + 8 + 8 = sp by bv_omega])
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ Hb Hc' Hd Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
    bv_omega
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      exact hr _ (by decide)

set_option maxHeartbeats 4000000 in
/-- The epilogue at `0x401342`: restore `rbx`, `rbp`, `r12` and return. -/
theorem ti_ret {E : CoPset} {Φ : Byte → IP} {ra sp : Addr} {dq' : DFrac} {pm' : Perm}
    (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x401342#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x401300#64 tokIsCode -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
        ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  simp only [ptsN_eq_bytes]
  iintro #Hc Hb Hc' Hd Hr K
  xstep Hc with Hb (v := Gr[3]!)
  all_goals try (rw [h4])
  all_goals try pside
  xstep Hc with Hc' (v := Gr[5]!)
  all_goals try (rw [h4, show sp - 24 + 8 = sp - 16 by bv_omega])
  all_goals try pside
  xstep Hc; xstep Hc; xstep Hc
  xstep Hc with Hd (v := Gr[12]!)
  all_goals try (rw [h4, show sp - 24 + 8 + 8 = sp - 8 by bv_omega])
  all_goals try pside
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4, show sp - 24 + 8 + 8 + 8 = sp by bv_omega])
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ Hb Hc' Hd Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
    bv_omega
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      exact hr _ (by decide)

set_option maxHeartbeats 8000000 in
/-- From the return of `strlen` (`0x40132e`) to the return of `tok_is`. -/
theorem ti_mid {E : CoPset} {Φ : Byte → IP} {ra sp : Addr} {dq' : DFrac} {pm' : Perm}
    (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {a sa src w : Addr}
    {bs s : List Byte} {t : Tok} {p : Perm} (hcfg : Cfg f) (hrip : f .RIP = 0x40132e#64)
    (hp : p.r = true) (h0d : (0 : Byte) ∉ bs.drop t.off) (h0s : (0 : Byte) ∉ s)
    (h3 : (f .GPR)[3]! = a) (h5 : (f .GPR)[5]! = sa) (h4 : (f .GPR)[4]! = sp - 24)
    (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ textCode -∗ codeAt 0x401300#64 tokIsCode -∗
      □ bytesQ (src + BitVec.ofNat 64 t.off) .discard rwPerm (bs.drop t.off ++ [0]) -∗
      □ bytesQ sa .discard p (s ++ [0]) -∗
      ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) -∗
      ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.len) -∗
      ptsN (sp - 32) (.own 1) rwPerm 8 w -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗
        ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) -∗
        ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.len) -∗
        (∃ w', ptsN (sp - 32) (.own 1) rwPerm 8 w') -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
        ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  subst h3 h5
  simp only [ptsN_eq_bytes]
  iintro #Ht #Hc #Hd #HSb K1 K2 S0 S1 S2 S3 Hr K
  xstep Hc with K2 (v := BitVec.ofNat 32 t.len)
  all_goals try pside
  xstep Hc; xstep Hc
  split at hrip
  · have h4' : (f .GPR)[4]! = sp - 24 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    have hr' : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr, ← hr i hi]; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    have X := ti_exit (E := E) (Φ := Φ) (ra := ra) (sp := sp) (dq' := dq') hpr' (Gr := Gr) hcfg hrip
      h4' hr'
    simp only [ptsN_eq_bytes] at X
    iapply X $$ Hc S1 S2 S3 Hr
    iintro %f' %hret S1 S2 S3 Hr
    iapply K $$ %f' %hret K1 K2 [S0] S1 S2 S3 Hr
    iexists _; iexact S0
  xstep Hc with K1 (v := src + BitVec.ofNat 64 t.off)
  all_goals try pside
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x401342#64 := ⟨_, rfl⟩
  have m4 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]; bv_omega
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (rw [m4])
  all_goals try (rw [h4, show sp - 24 - 8 = sp - 32 by bv_omega])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have M := strncmp_spec (E := E) (Φ := Φ) (sa := bs.drop t.off) (sb := s) (ra := ra2)
    (n := (f .GPR)[2]!.toNat) (dqa := .discard) (dqb := .discard) (dq' := .own 1) (pa := rwPerm)
    (pb := p) (pm' := rwPerm) hcfg hrip h0d h0s rfl rfl hp rfl
  have m4' : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), h4]; bv_omega
  have m7 : (f .GPR)[7]! = src + BitVec.ofNat 64 t.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have m6 : (f .GPR)[6]! = G0[5]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hr2 : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [← hr i hi, hgpr]; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  rw [m4', m7, m6] at M
  iapply M $$ Ht Hd HSb S0
  iintro %f3 %⟨hcfg3, hrip3, r0, r1, r8, hgpr3, -⟩ - - S0
  clear M
  subst hra2
  have h4'' : (f3 .GPR)[4]! = sp - 24 := by
    rw [hgpr3]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have hr3 : ∀ i ∈ [13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr3, ← hr2 i hi]
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have X := ti_ret (E := E) (Φ := Φ) (ra := ra) (sp := sp) (dq' := dq') hpr' (Gr := Gr) hcfg3 hrip3
    h4'' hr3
  simp only [ptsN_eq_bytes] at X
  iapply X $$ Hc S1 S2 S3 Hr
  iintro %f' %hret S1 S2 S3 Hr
  iapply K $$ %f' %hret K1 K2 [S0] S1 S2 S3 Hr
  iexists _; rw [bytesOf_qword]; iexact S0

set_option maxHeartbeats 16000000 in
spec_holds tok_is_spec := by
  replace hrip : f .RIP = 0x401300#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #Hb #HS HT Hsl Hr K
  ihave #Hc := tok_is_code $$ Ht
  ihave ⟨⟨%a0, S0⟩, ⟨%a1, S1⟩, ⟨%a2, S2⟩, ⟨%a3, S3⟩⟩ := ti_unframe sp $$ Hsl
  ihave ⟨%ht, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ HT
  ihave ⟨K0, K0'⟩ := cs_split8 _ _ $$ K0
  ihave ⟨K2, K2'⟩ := cs_split8 _ _ $$ K2
  have ek : (t.kind.setWidth 64).extractLsb' 0 32 = t.kind := by
    generalize t.kind = k; bv_decide
  have el : ∀ a b : BitVec 32, (a.setWidth 64 ||| b.setWidth 64 <<< 32#6).extractLsb' 0 32 = a := by
    intro a b; bv_decide
  rw [ek, el]
  simp only [sv, ptsN_eq_bytes]
  obtain ⟨b12, hb12⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  have hs8 : (f .GPR)[4]! - 8 = sp - 8 := by rw [hG, hsp]
  xstep Hc with S3 writes (bytesOf 8 b12)
  all_goals try (rw [hs8])
  all_goals try (rw [hsp])
  all_goals try (subst hb12; mside)
  rw [hsp] at hgpr
  -- xor %r12d,%r12d; push %rbp; push %rbx
  xstep Hc
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  xstep Hc with S2 writes (bytesOf 8 b5)
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try (subst hb5; mside)
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  xstep Hc with S1 writes (bytesOf 8 b3)
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try (subst hb3; mside)
  xstep Hc with K0 (v := t.kind)
  all_goals try pside
  have hax : gpr32 f 0 = t.kind := by simp [gpr32, hgpr]
  xstep Hc
  have hax2 : gpr32 f 0 = t.kind - 3#32 := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]; rw [← hax]; simp [gpr32]
  xstep Hc; xstep Hc
  rw [hax2] at hrip
  by_cases hk : t.kind = 3#32 ∨ t.kind = 4#32
  rotate_left
  · rw [if_neg (by revert hk; generalize t.kind = k; bv_decide)] at hrip
    have h4 : (f .GPR)[4]! = sp - 24 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      bv_omega
    have hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi; rw [hgpr]
      rcases hi with rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    have X := ti_exit (E := E) (Φ := Φ) (ra := ra) (sp := sp) (dq' := dq') hpr' (Gr := Gr) hcfg hrip
      h4 hr
    simp only [ptsN_eq_bytes] at X
    subst hb3 hb5 hb12
    iapply X $$ Hc S1 S2 S3 Hr
    iintro %f' %hret S1 S2 S3 Hr
    iapply K $$ %f' %hret [-Hr] Hr
    have C := ti_close (a := Gr[7]!) (src := src) (sp := sp) (t := t) ht
      (w0 := a0) (w1 := Gr[3]!) (w2 := Gr[5]!) (w3 := Gr[12]!)
    simp only [sv, ptsN_eq_bytes] at C
    iapply C; iframe
  rw [if_pos (by revert hk; generalize t.kind = k; bv_decide)] at hrip
  xstep Hc; xstep Hc; xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40132e#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  ihave #Hd := cstr_dropQ t.off (by omega) $$ Hb
  unfold cstrQ
  icases Hd with ⟨%h0d, #Hd⟩
  icases HS with ⟨%h0s, #HSb⟩
  have M := strlen_spec (E := E) (Φ := Φ) (s := s) (ra := ra1) (dq := .discard) (dq' := .own 1)
    (pm := p) (pm' := rwPerm) hcfg hrip h0s hp rfl
  have m4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    bv_omega
  have m7 : (f .GPR)[7]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [m4, m7] at M
  iapply M $$ Ht HSb S0
  iintro %f2 %⟨hcfg2, hrip2, hgpr2⟩ - S0
  clear M
  rw [hgpr] at hgpr2
  subst hra1
  have h3 : (f2 .GPR)[3]! = Gr[7]! := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h5 : (f2 .GPR)[5]! = Gr[6]! := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h4 : (f2 .GPR)[4]! = sp - 24 := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have hr : ∀ i ∈ [13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hi; rw [hgpr2]
    rcases hi with rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have X := ti_mid (E := E) (Φ := Φ) (ra := ra) (sp := sp) (dq' := dq') (pm' := pm') hpr' (Gr := Gr)
    (src := src) (bs := bs) (t := t) (s := s) (p := p) (w := 0x40132e#64) hcfg2 hrip2 hp h0d h0s h3 h5 h4 hr
  simp only [ptsN_eq_bytes] at X
  subst hb3 hb5 hb12
  rw [← bytesOf_qword (0x40132e#64)]
  iapply X $$ Ht Hc Hd HSb K1 K2 S0 S1 S2 S3 Hr
  iintro %f' %hret K1 K2 ⟨%w0, S0⟩ S1 S2 S3 Hr
  iapply K $$ %f' %hret [-Hr] Hr
  have C := ti_close (a := Gr[7]!) (src := src) (sp := sp) (t := t) ht
    (w0 := w0) (w1 := Gr[3]!) (w2 := Gr[5]!) (w3 := Gr[12]!)
  simp only [sv, ptsN_eq_bytes] at C
  iapply C; iframe
