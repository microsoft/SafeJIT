/-
`strict_eq` (at `0x405e10`, `src/runtime.c`) in the separation logic, on top of `memcmp_spec`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.Eq
import SafeJIT.X86.Sep.Intf.Memcmp
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `strict_eq`, `0x405e10`–`0x405ee3`. -/
def strictEqCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x48, 0xc1, 0xe8, 0x30, 0x48, 0x3d, 0xf9, 0xff, 0x00, 0x00, 0x77, 0x21, 0x48,
   0x89, 0xf2, 0x48, 0xc1, 0xea, 0x30, 0x48, 0x81, 0xfa, 0xf9, 0xff, 0x00, 0x00, 0x76, 0x59, 0x48,
   0x39, 0xf7, 0x0f, 0x94, 0xc0, 0xc3, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x3d, 0xfc, 0xff, 0x00, 0x00, 0x75, 0xe7, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0x00, 0x00, 0x48, 0x89, 0xf9, 0x48, 0x21, 0xc1, 0x8b, 0x11, 0x85, 0xd2, 0x75, 0xd1, 0x48, 0x89,
   0xf2, 0x48, 0xc1, 0xea, 0x30, 0x48, 0x81, 0xfa, 0xfc, 0xff, 0x00, 0x00, 0x75, 0xc1, 0x48, 0x21,
   0xf0, 0x48, 0x89, 0xc2, 0x8b, 0x00, 0x85, 0xc0, 0x75, 0xb5, 0x8b, 0x71, 0x04, 0x31, 0xc0, 0x3b,
   0x72, 0x04, 0x74, 0x3f, 0xc3, 0x0f, 0x1f, 0x00, 0x66, 0x48, 0x0f, 0x6e, 0xc7, 0x48, 0x3d, 0xf9,
   0xff, 0x00, 0x00, 0x75, 0x08, 0x66, 0x0f, 0xef, 0xc0, 0xf2, 0x0f, 0x2a, 0xc7, 0x66, 0x48, 0x0f,
   0x6e, 0xce, 0x48, 0x81, 0xfa, 0xf9, 0xff, 0x00, 0x00, 0x75, 0x08, 0x66, 0x0f, 0xef, 0xc9, 0xf2,
   0x0f, 0x2a, 0xce, 0x66, 0x0f, 0x2e, 0xc8, 0xba, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x9b, 0xc0, 0x0f,
   0x45, 0xc2, 0xc3, 0x89, 0xf0, 0x48, 0x8d, 0x79, 0x08, 0x48, 0x8d, 0x72, 0x08, 0x48, 0x83, 0xec,
   0x08, 0x48, 0x89, 0xc2, 0xe8, 0xa7, 0x4e, 0x00, 0x00, 0x85, 0xc0, 0x0f, 0x94, 0xc0, 0x48, 0x83,
   0xc4, 0x08, 0xc3]

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds SafeJIT.X86.Sep.memcmp_spec.Stmt]

theorem strict_eq_code : textCode ⊢ codeAt 0x405e10#64 strictEqCode := textCode_code (by decide +kernel)

/-- A boolean in AL. -/
abbrev AL01 (f : Regs) : Prop := (f .GPR)[0]!.setWidth 8 = 0#8 ∨ (f .GPR)[0]!.setWidth 8 = 1#8

/-- The continuation of the exit lemmas. -/
abbrev seK (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) : IP :=
  iprop(∀ f', ⌜XRet Gr sp ra f' ∧ AL01 f'⌝ -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 4000000 in
/-- The generic exit at `0x405e2f`: `cmp %rsi,%rdi; sete %al; ret`. -/
theorem se_gen {E : CoPset} {Φ : Byte → IP} {ra sp : Addr} {dq' : DFrac} {pm' : Perm}
    (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x405e2f#64) (h4 : (f .GPR)[4]! = sp)
    (hr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x405e10#64 strictEqCode -∗ bytesQ sp dq' pm' (qword ra) -∗
      seK E Φ Gr sp ra dq' pm' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hr K
  xstep Hc; xstep Hc
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4])
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  iapply K $$ %f %⟨⟨hcfg, hrip, ?_, ?_⟩, ?_⟩ Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      exact hr _ (by decide)
  · unfold AL01; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    split
    all_goals first | (left; bv_decide) | (right; bv_decide)

set_option maxHeartbeats 4000000 in
/-- The SSE comparison from `0x405eb3`: `ucomisd; mov $0,%edx; setnp %al; cmovne %edx,%eax; ret`. -/
theorem se_num3 {E : CoPset} {Φ : Byte → IP} {ra sp : Addr} {dq' : DFrac} {pm' : Perm}
    (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x405eb3#64) (h4 : (f .GPR)[4]! = sp)
    (hr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x405e10#64 strictEqCode -∗ bytesQ sp dq' pm' (qword ra) -∗
      seK E Φ Gr sp ra dq' pm' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hr K
  xstep Hc; xstep Hc; xstep Hc
  have hd : gpr32 f 2 = 0#32 := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have ha : (gpr32 f 0).setWidth 8 = 0#8 ∨ (gpr32 f 0).setWidth 8 = 1#8 := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    split
    all_goals first | (left; bv_decide) | (right; bv_decide)
  have hr' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide)
  have h4' : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  clear hgpr hr h4
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4'])
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  iapply K $$ %f %⟨⟨hcfg, hrip, ?_, ?_⟩, ?_⟩ Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4']
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      exact hr' _ (by decide)
  · unfold AL01; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hd]
    revert ha; generalize gpr32 _ 0 = z
    split <;> bv_decide

set_option hygiene false in
/-- Continue with the exit lemma `L` (unhygienic: uses `f`, `sp`, `Gr`, `hgpr`, `h4`, `hr`, …). -/
macro "se_into " L:term : tactic => `(tactic| (
  have h4' : (f .GPR)[4]! = sp := by rw [hgpr]; first | exact h4 | (simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4)
  have hr' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]; first | exact hr i hi | (simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  iapply ($L (E := E) (Φ := Φ) hpr' hcfg hrip h4' hr') $$ Hc Hr K))

set_option maxHeartbeats 4000000 in
/-- From `0x405e9d`: `movq %rsi,%xmm1`, and `xmm1 := (double) esi` for an int32. -/
theorem se_num2 {E : CoPset} {Φ : Byte → IP} {ra sp : Addr} {dq' : DFrac} {pm' : Perm}
    (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x405e9d#64) (h4 : (f .GPR)[4]! = sp)
    (hr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x405e10#64 strictEqCode -∗ bytesQ sp dq' pm' (qword ra) -∗
      seK E Φ Gr sp ra dq' pm' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hr K
  xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · se_into se_num3
  xstep Hc; xstep Hc
  se_into se_num3

set_option maxHeartbeats 4000000 in
/-- The comparison of two numbers, from `0x405e88`. -/
theorem se_num {E : CoPset} {Φ : Byte → IP} {ra sp : Addr} {dq' : DFrac} {pm' : Perm}
    (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x405e88#64) (h4 : (f .GPR)[4]! = sp)
    (hr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x405e10#64 strictEqCode -∗ bytesQ sp dq' pm' (qword ra) -∗
      seK E Φ Gr sp ra dq' pm' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hr K
  xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · se_into se_num2
  xstep Hc; xstep Hc
  se_into se_num2

set_option maxHeartbeats 4000000 in
/-- After `memcmp`, from `0x405ed9`: `test %eax,%eax; sete %al; add $8,%rsp; ret`. -/
theorem se_tail {E : CoPset} {Φ : Byte → IP} {ra sp : Addr} {dq' : DFrac} {pm' : Perm}
    (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x405ed9#64) (h4 : (f .GPR)[4]! = sp - 8)
    (hr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x405e10#64 strictEqCode -∗ bytesQ sp dq' pm' (qword ra) -∗
      seK E Φ Gr sp ra dq' pm' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hr K
  xstep Hc; xstep Hc; xstep Hc
  have e4 : G0[4]! + 8#64 = sp := by rw [h4]; bv_omega
  xstep Hc with Hr (v := ra)
  all_goals try (rw [e4])
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  iapply K $$ %f %⟨⟨hcfg, hrip, ?_, ?_⟩, ?_⟩ Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
    bv_omega
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      exact hr _ (by decide)
  · unfold AL01; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    split
    all_goals first | (left; bv_decide) | (right; bv_decide)

set_option maxHeartbeats 8000000 in
/-- Two strings, from `0x405e7a`: compare the lengths, then the bytes with `memcmp`. -/
theorem se_str {E : CoPset} {Φ : Byte → IP} {ra sp : Addr} {dq' : DFrac} {pm' : Perm}
    (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {p q : Addr}
    {cs csb : List Byte} {dqa dqb : DFrac} {w : BitVec 64} (hcfg : Cfg f)
    (hrip : f .RIP = 0x405e7a#64) (h1 : (f .GPR)[1]! = p) (h2 : (f .GPR)[2]! = q)
    (h4 : (f .GPR)[4]! = sp) (hr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!)
    (hla : cs.length ≤ maxStrLen) (hlb : csb.length ≤ maxStrLen) :
    ⊢ textCode -∗ codeAt 0x405e10#64 strictEqCode -∗
      ptsN (p + 4#64) dqa rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      ptsN (q + 4#64) dqb rwPerm 4 (BitVec.ofNat 32 csb.length) -∗
      bytesQ (p + 8#64) dqa rwPerm (cs ++ [0]) -∗ bytesQ (q + 8#64) dqb rwPerm (csb ++ [0]) -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 w -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f' ∧ AL01 f'⌝ -∗
        ptsN (p + 4#64) dqa rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
        ptsN (q + 4#64) dqb rwPerm 4 (BitVec.ofNat 32 csb.length) -∗
        bytesQ (p + 8#64) dqa rwPerm (cs ++ [0]) -∗ bytesQ (q + 8#64) dqb rwPerm (csb ++ [0]) -∗
        (∃ w', ptsN (sp - 16) (.own 1) rwPerm 8 w') -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  subst h1 h2
  simp only [ptsN_eq_bytes]
  iintro #Ht #Hc La Lb Ba Bb S Hr K
  xstep Hc with La (v := BitVec.ofNat 32 cs.length)
  all_goals try pside
  xstep Hc
  have h6 : gpr32 f 6 = BitVec.ofNat 32 cs.length := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne]
    bv_decide
  xstep Hc with Lb (v := BitVec.ofNat 32 csb.length)
  all_goals try pside
  xstep Hc
  split at hrip
  · rename_i hc
    rw [h6] at hc
    have hlen : cs.length = csb.length := by
      have e : BitVec.ofNat 32 cs.length = BitVec.ofNat 32 csb.length := by
        revert hc; generalize BitVec.ofNat 32 cs.length = a; generalize BitVec.ofNat 32 csb.length = b
        bv_decide
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this; unfold maxStrLen at hla hlb; omega
    have h6' : gpr32 f 6 = BitVec.ofNat 32 cs.length := by
      simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self, vector_set!_getElem!_ne]
      bv_decide
    xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have m4 : (f .GPR)[4]! = sp - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      rw [h4]; bv_omega
    have m7 : (f .GPR)[7]! = G0[1]! + 8#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    have m6 : (f .GPR)[6]! = G0[2]! + 8#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    have m2 : (f .GPR)[2]!.toNat = cs.length := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h6',
        BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      unfold maxStrLen at hla; omega
    have hr1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr, ← hr i hi]
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    clear hgpr hr
    generalize hG1 : f .GPR = G1 at *
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x405ed9#64 := ⟨_, rfl⟩
    xstep Hc with S writes (bytesOf 8 ra1)
    all_goals try (rw [m4])
    all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    replace m4 : (f .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [m4]; bv_omega
    replace m7 : (f .GPR)[7]! = G0[1]! + 8#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m7
    replace m6 : (f .GPR)[6]! = G0[2]! + 8#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m6
    replace m2 : (f .GPR)[2]!.toNat = cs.length := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m2
    have M := memcmp_spec (E := E) (Φ := Φ) (sa := cs ++ [0]) (sb := csb ++ [0]) (ra := ra1)
      (dqa := dqa) (dqb := dqb) (dq' := .own 1) (pa := rwPerm) (pb := rwPerm) (pm' := rwPerm)
      hcfg hrip (by rw [m2]; simp) (by rw [m2, hlen]; simp) rfl rfl rfl
    rw [m4, m7, m6] at M
    iapply M $$ Ht Ba Bb S
    iintro %f2 %⟨hcfg2, hrip2, r0, r1, hgpr2, -⟩ Ba Bb S
    clear M
    rw [m7, m6]
    subst hra1
    have h4' : (f2 .GPR)[4]! = sp - 8 := by
      rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
    have hr' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr2, hgpr, ← hr1 i hi]
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    iapply (se_tail (E := E) (Φ := Φ) hpr' hcfg2 hrip2 h4' hr') $$ Hc Hr
    iintro %f' %hret Hr
    iapply K $$ %f' %hret La Lb Ba Bb [S] Hr
    iexists _; rw [bytesOf_qword]; iexact S
  · xstep Hc with Hr (v := ra)
    all_goals try (rw [h4])
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply K $$ %f %⟨⟨hcfg, hrip, ?_, ?_⟩, ?_⟩ La Lb Ba Bb [S] Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact hr _ (by decide)
    · unfold AL01; rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      left; rfl
    · iexists _; iexact S

/-- The continuation of `strict_eq_spec`. -/
abbrev seKF (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun f' => iprop(⌜AL01 f'⌝ ∗ heapInv ∗ slots (sp - 16) 2))

theorem seK_of {E : CoPset} {Φ : Byte → IP} {Gr : Vector (BitVec 64) 16} {sp ra : Addr}
    {dq' : DFrac} {pm' : Perm} :
    ⊢ heapInv -∗ slots (sp - 16) 2 -∗ seKF E Φ Gr sp ra dq' pm' -∗ seK E Φ Gr sp ra dq' pm' := by
  iintro HH Hs K %f' %⟨hx, ha⟩ Hr
  iapply K $$ %f' %hx [HH Hs] Hr
  isplitl []
  · ipureintro; exact ha
  iframe

set_option hygiene false in
/-- Continue with the exit lemma `L`, giving back the heap and the slots. -/
macro "se_exitH " L:term : tactic => `(tactic| (
  have h4' : (f .GPR)[4]! = sp := by rw [hgpr]; first | exact h4 | (simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4)
  have hr' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]; first | exact hr i hi | (simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  ihave K := seK_of $$ HH Hs K
  iapply ($L (E := E) (Φ := Φ) hpr' hcfg hrip h4' hr') $$ Hc Hr K))

theorem se_tag_aux (v : BitVec 64)
    (hc : ¬BitVec.ofBool (v >>> (48#8 &&& 63#8) - 65532#64 == 0) = 0#1) : v >>> 48 = 0xFFFC#64 := by
  revert hc; bv_decide

set_option maxHeartbeats 8000000 in
/-- From `0x405e5e`: the first value is a string at `p`; check the second. -/
theorem se_obj2 {E : CoPset} {Φ : Byte → IP} {ra sp : Addr} {dq' : DFrac} {pm' : Perm}
    (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {p y : Addr} {cs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x405e5e#64) (h0 : (f .GPR)[0]! = 0xffffffffffff#64)
    (h1 : (f .GPR)[1]! = p) (h6 : (f .GPR)[6]! = y)
    (h4 : (f .GPR)[4]! = sp) (hr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ textCode -∗ codeAt 0x405e10#64 strictEqCode -∗ □ objAt p (.str cs) -∗ □ valOk y -∗
      heapInv -∗ slots (sp - 16) 2 -∗ bytesQ sp dq' pm' (qword ra) -∗
      seKF E Φ Gr sp ra dq' pm' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Ht #Hc #Ho #Hb HH Hs Hr K
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · se_exitH se_gen
  rename_i hc
  have hy : y >>> 48 = 0xFFFC#64 := by
    rw [h6] at hc; exact se_tag_aux y hc
  unfold valOk
  icases Hb with (%hn | %hs | ⟨%k', %ht', #Ho'⟩)
  · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
  · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
  xstep Hc; xstep Hc
  have m0 : (f .GPR)[0]! = y &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0, h6]; unfold ptrMask; bv_decide
  have m1 : (f .GPR)[1]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h1
  have m2 : (f .GPR)[2]! = y &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact m0 ▸ (by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  have h4' : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have hr' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide)
  clear hgpr hr h0 h1 h6 h4 hc
  have h4 := h4'; have hr := hr'; clear h4' hr'
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%dq, V, Hret⟩ := heap_view $$ HH Ho'
  ihave ⟨T, Tr⟩ := objView_ty $$ V
  simp only [ptsN_eq_bytes]
  xstep Hc with T (v := k'.code)
  all_goals try (rw [m0])
  all_goals try pside
  have hc0 : gpr32 f 0 = k'.code := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp
  xstep Hc; xstep Hc
  ihave V := Tr $$ T
  ihave HH := Hret $$ V
  split at hrip
  · se_exitH se_gen
  rename_i hc
  rw [hc0] at hc
  cases k' <;> try (exfalso; simp [Kind.code] at hc; done)
  rename_i csb
  ihave %hla := objAt_str_len $$ Ho
  ihave %hlb := objAt_str_len $$ Ho'
  ihave ⟨%dqa, HH, Ta, La, Ba, RA⟩ := heap_borrow_str (LS := []) $$ HH Ho
  ihave ⟨%dqb, HH, Tb, Lb, Bb, RB⟩ := heap_borrow_str $$ HH Ho'
  ihave ⟨⟨%w, S0⟩, S1⟩ := slots_succ.1 $$ Hs
  have q1 : (f .GPR)[1]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m1
  have q2 : (f .GPR)[2]! = y &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m2
  have q4 : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have qr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide)
  iapply (se_str (E := E) (Φ := Φ) hpr' hcfg hrip q1 q2 q4 qr hla hlb) $$ Ht Hc La Lb Ba Bb S0 Hr
  iintro %f' %hf La Lb Ba Bb S0 Hr
  ihave HH := RB $$ Tb Lb Bb HH
  ihave HH := RA $$ Ta La Ba HH
  iapply K $$ %f' %hf.1 [HH S0 S1] Hr
  isplitl []
  · ipureintro; exact hf.2
  isplitl [HH]
  · iexact HH
  iapply slots_succ.2
  isplitl [S0]
  · iexact S0
  iexact S1

theorem se_tag_not_num {x : BitVec 64} (hx : x >>> 48 = 0xFFFC#64) (hn : IsNum x) : False := by
  unfold IsNum at hn; rcases hn with h | h <;> bv_decide

theorem se_tag_not_special {x : BitVec 64} (hx : x >>> 48 = 0xFFFC#64) (hs : IsSpecial x) :
    False := by
  obtain ⟨h1, -⟩ := hs; bv_decide

theorem se_valOk {v : BitVec 64} : valOk v ⊢
    iprop(⌜IsNum v⌝ ∨ ⌜IsSpecial v⌝ ∨ ∃ k, ⌜v >>> 48 = 0xFFFC#64⌝ ∗ objAt (v &&& ptrMask) k) := by
  unfold valOk; iintro H; iexact H

theorem se_cmp_aux (v : BitVec 64) (hc : ¬BitVec.ofBool (v - 65532#64 == 0) = 0#1) :
    v = 0xFFFC#64 := by
  revert hc; bv_decide

set_option maxHeartbeats 8000000 in
/-- From `0x405e40`: the first value has a tag above the number range. -/
theorem se_obj {E : CoPset} {Φ : Byte → IP} {ra sp : Addr} {dq' : DFrac} {pm' : Perm}
    (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {x y : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x405e40#64) (h0 : (f .GPR)[0]! = x >>> 48)
    (h7 : (f .GPR)[7]! = x) (h6 : (f .GPR)[6]! = y)
    (h4 : (f .GPR)[4]! = sp) (hr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ textCode -∗ codeAt 0x405e10#64 strictEqCode -∗ □ valOk x -∗ □ valOk y -∗
      heapInv -∗ slots (sp - 16) 2 -∗ bytesQ sp dq' pm' (qword ra) -∗
      seKF E Φ Gr sp ra dq' pm' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Ht #Hc #Ha #Hb HH Hs Hr K
  xstep Hc; xstep Hc
  split at hrip
  · se_exitH se_gen
  rename_i hc
  have hx : x >>> 48 = 0xFFFC#64 := by rw [← h0]; exact se_cmp_aux _ hc
  ihave #Ha' := se_valOk $$ Ha
  icases Ha' with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
  · exact (se_tag_not_num hx hn).elim
  · exact (se_tag_not_special hx hs).elim
  xstep Hc; xstep Hc; xstep Hc
  have m0 : (f .GPR)[0]! = 0xffffffffffff#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have m1 : (f .GPR)[1]! = x &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h7]; rfl
  have h6' : (f .GPR)[6]! = y := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  have h4' : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have hr' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide)
  clear hgpr hr h0 h7 h6 h4 hc
  have h4 := h4'; have hr := hr'; clear h4' hr'
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%dq, V, Hret⟩ := heap_view $$ HH Ho
  ihave ⟨T, Tr⟩ := objView_ty $$ V
  simp only [ptsN_eq_bytes]
  xstep Hc with T (v := k.code)
  all_goals try (rw [m1])
  all_goals try pside
  have hc0 : gpr32 f 2 = k.code := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp
  xstep Hc; xstep Hc
  ihave V := Tr $$ T
  ihave HH := Hret $$ V
  split at hrip
  · se_exitH se_gen
  rename_i hc
  rw [hc0] at hc
  cases k <;> try (exfalso; simp [Kind.code] at hc; done)
  have q0 : (f .GPR)[0]! = 0xffffffffffff#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m0
  have q1 : (f .GPR)[1]! = x &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m1
  have q6 : (f .GPR)[6]! = y := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6'
  have q4 : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have qr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide)
  iapply (se_obj2 (E := E) (Φ := Φ) hpr' hcfg hrip q0 q1 q6 q4 qr) $$ Ht Hc Ho Hb HH Hs Hr K

set_option maxHeartbeats 8000000 in
spec_holds strict_eq_spec := by
  replace hrip : f .RIP = 0x405e10#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #Ha #Hb HH Hs Hr K
  ihave #Hc := strict_eq_code $$ Ht
  have h4 := hsp
  have hr : ∀ i ∈ calleeSaved, Gr[i]! = Gr[i]! := fun _ _ => rfl
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · have h0 : (f .GPR)[0]! = Gr[7]! >>> 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide
    have h7 : (f .GPR)[7]! = Gr[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    have h6 : (f .GPR)[6]! = Gr[6]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    have h4' : (f .GPR)[4]! = sp := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    have hr' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi; rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    iapply (se_obj (E := E) (Φ := Φ) hpr' hcfg hrip h0 h7 h6 h4' hr') $$ Ht Hc Ha Hb HH Hs Hr K
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · se_exitH se_num
  · se_exitH se_gen

end SafeJIT.X86.Sep
