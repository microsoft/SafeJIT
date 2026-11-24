import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.Put8
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `guard_bool` (`src/x86_64/jit.c`), the `put8` site: unless the slot is known to be
a boolean, an `LI` and two `emit` calls, an inlined `put8` (fast path `xgb_tail`, grow path `xgb_grow`),
a call to `deopt_if` and a tail call to `refine`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `guard_bool`, `0x40d590`–`0x40d676`. -/
def xgbCode : List Byte :=
  [0x48, 0x63, 0xc2, 0x48, 0x8b, 0x97, 0x40, 0x01, 0x00, 0x00, 0x80, 0x3c, 0x02, 0x03, 0x0f, 0x84,
   0xc4, 0x00, 0x00, 0x00, 0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0x41, 0x54,
   0x41, 0x89, 0xf4, 0xbe, 0x0b, 0x00, 0x00, 0x00, 0x55, 0x48, 0x89, 0xc5, 0x53, 0x48, 0x89, 0xfb,
   0xe8, 0xeb, 0xf1, 0xff, 0xff, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x45, 0x89, 0xe0, 0x6a, 0x0b, 0xb9,
   0x31, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x3d,
   0xed, 0xff, 0xff, 0x6a, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc9, 0x6a, 0x0b, 0x41,
   0xb8, 0x07, 0x00, 0x00, 0x00, 0xb9, 0x83, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8,
   0x1c, 0xed, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x83, 0xc4, 0x20, 0x3b, 0x53, 0x14, 0x74,
   0x2f, 0x48, 0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x48, 0x89, 0xdf, 0xbe, 0x03, 0x00, 0x00, 0x00,
   0x89, 0x4b, 0x10, 0xc6, 0x04, 0x10, 0x02, 0xe8, 0x74, 0xeb, 0xff, 0xff, 0x89, 0xee, 0x48, 0x89,
   0xdf, 0xba, 0x03, 0x00, 0x00, 0x00, 0x5b, 0x5d, 0x41, 0x5c, 0xe9, 0x91, 0xe3, 0xff, 0xff, 0x90,
   0x85, 0xd2, 0x75, 0x2c, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53,
   0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0x56, 0x8b, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89,
   0x43, 0x08, 0xeb, 0xb1, 0x0f, 0x1f, 0x40, 0x00, 0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xd7]

variable [G : EngineGS]

theorem xgbCode_code : textCode ⊢ codeAt 0x40d590#64 xgbCode := textCode_code (by decide +kernel)

/-- The state after the `LI`, the two `emit`s and the `put8`, before `deopt_if`. -/
abbrev xgbS4 (s : Jit.JS) : Jit.JS := { s with buf := s.buf ++ [2#8] }

/-- The closure of `xg8_open` at `sp - 24`. -/
abbrev xgbCl (e : XGEnv) (n : Nat) (sp : Addr) (s : Jit.JS) : IP :=
  iprop(∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (sp - 176) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
    xgW e (n - 3) (sp - 24) { s with buf := bs })

variable [SafeJIT.Holds deopt_if_spec.Stmt] [SafeJIT.Holds refine_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The fast path of the `put8` from `0x40d615` (`rax` the buffer, `rdx` its length), then
`deopt_if` and the tail call to `refine`. -/
theorem xgb_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {b : Addr} {cap : Nat} {k : Int}
    (hn : 40 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d615#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k) (h0 : (f .GPR)[0]! = b)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hlt : s.buf.length < cap)
    (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 160 < 2 ^ 29)
    (hks : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40d590#64 xgbCode -∗ gP e Φ -∗ slots (sp - 176) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xgbCl e n sp s -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.refine k 3) e.i (Jit.jexec (Jit.deoptIf (some 3)) e.i (xgbS4 s)).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl P0 P1 P2 Hr Hk
  generalize hG : f .GPR = G0 at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%ecx; mov %rbx,%rdi; mov $3,%esi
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
  -- movb $2,(%rax,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (2#8 : BitVec 8))
  all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xg8_byte]
  subst hl1
  ihave Hbuf := xg8_close_buf (j := e.j) (b := b) (bs := s.buf ++ [2#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [2#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [2#8]) %(by simp) Hs Hos Hbuf
  -- call deopt_if
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d62c#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4]
  have hce : XGC e f &deopt_if#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := xgbS4 s)
    (cc := some 3) hce (by omega) (by xreg; rfl) (by intro c hc; cases hc; omega) (by simp; omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h3
  have g5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 5 (by decide)]; xreg; exact h5
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 1 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hks i hi h3' h5' h12'
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.deoptIf (some 3)) e.i (xgbS4 s)).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- mov %ebp,%esi; mov %rbx,%rdi; mov $3,%edx
  have e5 : gpr32 f2 5 = BitVec.ofInt 32 k := by unfold gpr32; rw [hG2]; exact g5
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  -- pop rbx; pop rbp; pop r12
  have hpa : sp - 24 + 8 = sp - 16 := by bv_omega
  have hpb : sp - 16 + 8 = sp - 8 := by bv_omega
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[3]!, ptsN_eq_bytes 8 (sp - 16) Gr[5]!, ptsN_eq_bytes 8 (sp - 8) Gr[12]!]
  xstep Hc with P0 (v := Gr[3]!)
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try mside
  have hq1 : G2[4]! + 8 = sp - 16 := by rw [h42]; bv_omega
  xstep Hc with P1 (v := Gr[5]!)
  all_goals try (first | rw [hq1] | (xreg; rw [hq1]))
  all_goals try mside
  have hq2 : G2[4]! + 8 + 8 = sp - 8 := by rw [h42]; bv_omega
  xstep Hc with P2 (v := Gr[12]!)
  all_goals try (first | rw [hq2] | (xreg; rw [hq2]))
  all_goals try mside
  -- jmp refine
  xstep Hc
  have hsp4 : (f2 .GPR)[4]! = Gr[4]! := by xreg; rw [h42, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      first | rfl | exact gk _ (by decide) (by decide) (by decide) (by decide)
  have hcs' : XGC e f2 &refine#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact g3⟩
  ihave P0 := ptsN_of_bytes $$ P0
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  rw [show n - 4 + 1 = n - 3 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s1) 3 (by omega) (by omega) $$ [HW P0 P1 P2]
  · rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [P0]
    · iexists _; iexact P0
    rw [hpa]
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    rw [hpb]
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    iapply slots_zero
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s1) (G0 := Gr)
    (m := Jit.refine k 3) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.refine k 3) e.i s1).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := refine_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f2) (s := s1) (k := k) (t := 3)
    hcs' (by omega) (by xreg; generalize BitVec.ofInt 32 k = x; bv_omega) (by xreg; rfl) hk0 hk (by decide)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The grow path of the `put8` from `0x40d64e` (`edx = esi = nc` the new capacity): store the
capacity, `xrealloc`, reload, and back to `xgb_tail`. -/
theorem xgb_grow {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {b : Addr} {nc : Nat} {k : Int}
    {wc : BitVec 32}
    (hn : 40 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d64e#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hlt : s.buf.length < nc)
    (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 160 < 2 ^ 29)
    (hks : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40d590#64 xgbCode -∗ gP e Φ -∗ slots (sp - 176) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xgbCl e n sp s -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.refine k 3) e.i (Jit.jexec (Jit.deoptIf (some 3)) e.i (xgbS4 s)).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl P0 P1 P2 Hr Hk
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := sp - 32) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (e.j + 8#64) b, show sp - 32 = sp - 24 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 24 - 8) w1]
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d65a#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 24 - 8 := by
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
  rw [h4c, h7c, show sp - 24 - 8 - 144 = sp - 176 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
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
  -- jmp 0x40d615
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xgb_tail (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := G2[0]!) (cap := nc) (k := k)
    hn hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    hsp hal hs8
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h32)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [hk2 5 (by decide), hk1 5 (by decide)]; exact h5)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hk0 hk hlt hcap hl
    (fun i hi h3' h5' h12' => by
      have hx : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      rw [hk2 i hi, hk1 i hi]; exact hks i hi h3' h5' h12')
    hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl P0 P1 P2 Hr Hk

end SafeJIT.X86.Sep
