import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.Put8
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `elem_addr` (`src/x86_64/jit.c`), the `put8` site: five `emit` calls with a `deopt_if`, an
inlined `put8` (fast path `xea_tail`, grow path `xea_grow`), a sixth `emit` and `ret`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `elem_addr`, `0x40d400`–`0x40d52e`. -/
def xeaCode : List Byte :=
  [0x53, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x6a,
   0x04, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xfb, 0x6a, 0x00, 0xe8, 0xfe, 0xee,
   0xff, 0xff, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x01, 0xb9,
   0x89, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0xe0, 0xee, 0xff, 0xff,
   0x48, 0x83, 0xc4, 0x20, 0x45, 0x31, 0xc9, 0x31, 0xf6, 0x6a, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00,
   0x00, 0xb9, 0x39, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0x6a, 0x01, 0xba, 0x01, 0x00, 0x00, 0x00,
   0xe8, 0xbb, 0xee, 0xff, 0xff, 0xbe, 0x03, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x2e, 0xed,
   0xff, 0xff, 0x6a, 0x10, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x6a, 0x00, 0x41, 0xb8,
   0x0b, 0x00, 0x00, 0x00, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xba, 0x01, 0x00, 0x00,
   0x00, 0xe8, 0x8a, 0xee, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x20, 0xb9, 0xc1, 0x00, 0x00, 0x00, 0x31,
   0xf6, 0x6a, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x04, 0x00, 0x00,
   0x00, 0x6a, 0x01, 0x48, 0x89, 0xdf, 0xe8, 0x65, 0xee, 0xff, 0xff, 0x59, 0x48, 0x63, 0x53, 0x10,
   0x5e, 0x3b, 0x53, 0x14, 0x74, 0x3a, 0x48, 0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x48, 0x89, 0xdf,
   0x45, 0x31, 0xc9, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x89, 0x4b, 0x10, 0x31, 0xf6, 0xb9, 0x01,
   0x00, 0x00, 0x00, 0xc6, 0x04, 0x10, 0x03, 0xba, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x00, 0x6a, 0x0b,
   0xe8, 0x2b, 0xee, 0xff, 0xff, 0x58, 0x5a, 0x5b, 0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xd2, 0x75, 0x24, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53,
   0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0x96, 0x8c, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89,
   0x43, 0x08, 0xeb, 0xa6, 0x0f, 0x1f, 0x40, 0x00, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xdf]

variable [G : EngineGS]

theorem xeaCode_code : textCode ⊢ codeAt 0x40d400#64 xeaCode := textCode_code (by decide +kernel)

/-- The closure of `xg8_open` at `sp - 8`. -/
abbrev xeaCl (e : XGEnv) (n : Nat) (sp : Addr) (s : Jit.JS) : IP :=
  iprop(∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (sp - 160) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
    xgW e (n - 1) (sp - 8) { s with buf := bs })

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The fast path of the `put8` from `0x40d4ca` (`rax` the buffer, `rdx` its length), the last
`emit` and `ret`. -/
theorem xea_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {b : Addr} {cap : Nat}
    (hn : 38 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d4ca#64) (h4 : (f .GPR)[4]! = sp - 8)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 32 < 2 ^ 29)
    (hks : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40d400#64 xeaCode -∗ gP e Φ -∗ slots (sp - 160) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xeaCl e n sp s -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[3]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.emit 0 1 1 1 false 11 0) e.i { s with buf := s.buf ++ [3#8] }).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl P1 Hr Hk
  generalize hG : f .GPR = G0 at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%ecx; mov %rbx,%rdi; xor %r9d,%r9d; mov $6,%r8d
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov %ecx,0x10(%rbx)
  rw [ptsN_eq_bytes 4 (e.j + 16#64) _]
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try (rw [hl])
  all_goals try pside
  -- xor %esi,%esi; mov $1,%ecx
  xstep Hc
  xstep Hc
  -- movb $3,(%rax,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (3#8 : BitVec 8))
  all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xg8_byte]
  subst hl1
  ihave Hbuf := xg8_close_buf (j := e.j) (b := b) (bs := s.buf ++ [3#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [3#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [3#8]) %(by simp) Hs Hos Hbuf
  -- mov $1,%edx; push $0; push $0xb; call emit
  xstep Hc
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 1 - 2 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%a1, S1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a2, S2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 8 - BitVec.ofNat 64 (8 * 2) = sp - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 + 8 = sp - 8 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 8 - 8) a2]
  xstep Hc with S2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8) a1]
  xstep Hc with S1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d4f5#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 8 - 8 - 8 - 8 := by xreg; rw [h4]
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3'
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by
      simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hks i hi h3'
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (s := { s with buf := s.buf ++ [3#8] })
    (va := 11#64) (vd := 0#64)
    (pfx := 0) (w := 1) (opc := 1) (reg := 1) (rm := 11) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp; omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [S1 S2] Q0
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 8 - 8 - 8 - 8 + 8#64 = sp - 8 - 8 - 8 by bv_omega,
      show sp - 8 - 8 - 8 - 8 + 16#64 = sp - 8 - 8 by bv_omega]
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    iframe S1 S2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨S1, S2⟩ HW
  try rw [h4d]
  rw [show sp - 8 - 8 - 8 - 8 + 8#64 = sp - 24 by bv_omega,
    show sp - 8 - 8 - 8 - 8 + 16#64 = sp - 16 by bv_omega, show n - 4 + 1 = n - 3 by omega]
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; (try rw [h4d]); bv_omega
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3' => by
    rw [hk2 i hi]; exact hfk i hi h3'
  clear hgpr hk2 hcfg hrip hce h4d hfk M
  subst hra1
  generalize hG2 : f2 .GPR = G2 at *
  -- pop %rax; pop %rdx; pop %rbx; ret
  rw [ptsN_eq_bytes 8 (sp - 24) 11#64]
  xstep Hc with S1 (v := 11#64)
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try mside
  have hq1 : G2[4]! + 8 = sp - 16 := by rw [h42]; bv_omega
  have hq1' : G2[4]! + 8#64 = sp - 16 := by rw [h42]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 16) 0#64]
  xstep Hc with S2 (v := 0#64)
  all_goals try (first | rw [hq1] | rw [hq1'] | (xreg; rw [hq1]) | (xreg; rw [hq1']))
  all_goals try mside
  have hq2 : G2[4]! + 8 + 8 = sp - 8 := by rw [h42]; bv_omega
  have hq2' : G2[4]! + 8#64 + 8 = sp - 8 := by rw [h42]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[3]!]
  xstep Hc with P1 (v := Gr[3]!)
  all_goals try (first | rw [hq2] | rw [hq2'] | (xreg; rw [hq2]) | (xreg; rw [hq2']))
  all_goals try mside
  have h4e : (f2 .GPR)[4]! = sp := by xreg; rw [h42]; bv_omega
  have hke : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      first | rfl | exact gk _ (by decide) (by decide)
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4e])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4e]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), hke i hi]
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave P1 := ptsN_of_bytes $$ P1
  iapply Hk $$ %f2 %hret [HW S1 S2 P1] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 3 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl, show n - 3 = n - 3 from rfl]
  rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega]
  iframe HW
  iapply slots_succ.2
  isplitl [S1]
  · iexists _; iexact S1
  rw [show sp - 24 + 8 = sp - 16 by bv_omega]
  iapply slots_succ.2
  isplitl [S2]
  · iexists _; iexact S2
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  iapply slots_succ.2
  isplitl [P1]
  · iexists _; iexact P1
  iapply slots_zero

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The grow path of the `put8` from `0x40d50e` (`edx = esi = nc` the new capacity): store the
capacity, `xrealloc`, reload, and back to `xea_tail`. -/
theorem xea_grow {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {b : Addr} {nc : Nat}
    {wc : BitVec 32}
    (hn : 38 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d50e#64) (h4 : (f .GPR)[4]! = sp - 8)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hlt : s.buf.length < nc)
    (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 32 < 2 ^ 29)
    (hks : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40d400#64 xeaCode -∗ gP e Φ -∗ slots (sp - 160) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xeaCl e n sp s -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[3]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.emit 0 1 1 1 false 11 0) e.i { s with buf := s.buf ++ [3#8] }).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl P1 Hr Hk
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := sp - 16) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (e.j + 8#64) b,
    show sp - 16 = sp - 8 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 8 - 8) w1]
  -- mov %edx,0x14(%rbx)
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx2])
  all_goals try pside
  -- mov 0x8(%rbx),%rdi
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h3])
  all_goals try mside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  -- call xrealloc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d51a#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 8 - 8 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := xg8_xrealloc (os := e.os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
    (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 8 - 8 - 144 = sp - 160 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  rw [show sp - 8 - 8 = sp - 16 by bv_omega]
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = e.j := by rw [hk2 3 (by decide), hk1 3 (by decide), h3]
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h32])
  all_goals try pside
  -- mov %rax,0x8(%rbx)
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  -- jmp 0x40d4ca
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xea_tail (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := G2[0]!) (cap := nc)
    hn hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    hsp hal hs8
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h32)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hlt hcap hl
    (fun i hi h3' => by
      have hx : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      rw [hk2 i hi, hk1 i hi]; exact hks i hi h3')
    hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl P1 Hr Hk

end SafeJIT.X86.Sep
