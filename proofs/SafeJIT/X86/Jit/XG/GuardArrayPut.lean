import SafeJIT.X86.Jit.XG.GuardArrayLoop
import SafeJIT.X86.Jit.XG.GuardInt

/-! `guard_array` (`src/x86_64/jit.c`), the end: the epilogue (`xga_fin`), the second stype check
with its two `emit`s, the inlined `put8` (`xga_tail3`/`xga_grow3`), `deopt_if` and the tail call to
`refine`. The frame is that of `guard_int` (`xgiFr`) with three scratch slots at `sp - 72`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The return continuation of `guard_array` with final state `s`. -/
abbrev xgaRK (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (n : Nat) (sp ra : Addr) (dq : DFrac) (pm : Perm)
    (Gr : Vector (BitVec 64) 16) (s : Jit.JS) : IP :=
  retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp s))

/-- The frame below the saved registers: three scratch slots and the six saved registers. -/
theorem xga_frame {sp : Addr} {Gr : Vector (BitVec 64) 16} (hs : 72 ≤ sp.toNat) :
    ⊢ slots (sp - 72) 3 -∗ xgiFr Gr sp -∗ slots (sp - 72) 9 := by
  iintro Sc ⟨P3, P5, P12, P13, P14, P15⟩
  iapply (slots_cat (b := sp - 48) 3 6 (by bv_omega)) $$ Sc
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [show sp - 48 + 8 = sp - 40 by bv_omega]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  rw [show sp - 40 + 8 = sp - 32 by bv_omega]
  iapply slots_succ.2
  isplitl [P12]
  · iexists _; iexact P12
  rw [show sp - 32 + 8 = sp - 24 by bv_omega]
  iapply slots_succ.2
  isplitl [P13]
  · iexists _; iexact P13
  rw [show sp - 24 + 8 = sp - 16 by bv_omega]
  iapply slots_succ.2
  isplitl [P14]
  · iexists _; iexact P14
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  iapply slots_succ.2
  isplitl [P15]
  · iexists _; iexact P15
  iapply slots_zero

set_option maxHeartbeats 32000000 in
/-- From `0x40e477`: restore and return. -/
theorem xga_fin {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e477#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e3c0#64 xgaCode -∗ xgW e (n - 9) (sp - 72) s -∗ slots (sp - 72) 3 -∗ xgiFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗ xgaRK e Φ E n sp ra dq pm Gr s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Sc ⟨P3, P5, P12, P13, P14, P15⟩ Hr Hk
  generalize hG2 : f .GPR = G2 at *
  -- add $0x18,%rsp
  xstep Hc
  have hq0 : (f .GPR)[4]! = sp - 48 := by xreg; rw [h4]; bv_omega
  generalize hG3 : f .GPR = G3 at *
  have a1 : sp - 48 + 8 = sp - 40 := by bv_omega
  have a2 : sp - 40 + 8 = sp - 32 := by bv_omega
  have a3 : sp - 32 + 8 = sp - 24 := by bv_omega
  have a4 : sp - 24 + 8 = sp - 16 := by bv_omega
  have a5 : sp - 16 + 8 = sp - 8 := by bv_omega
  have a6 : sp - 8 + 8 = sp := by bv_omega
  have a1' : sp - 48 + 8#64 = sp - 40 := a1
  have a2' : sp - 40 + 8#64 = sp - 32 := a2
  have a3' : sp - 32 + 8#64 = sp - 24 := a3
  have a4' : sp - 24 + 8#64 = sp - 16 := a4
  have a5' : sp - 16 + 8#64 = sp - 8 := a5
  have a6' : sp - 8 + 8#64 = sp := a6
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [hq0])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 40) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (first | simp only [hq0, a1, a1'] | (xreg; simp only [hq0, a1, a1']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2'] | (xreg; simp only [hq0, a1, a1', a2, a2']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[13]!]
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[14]!]
  xstep Hc with P14 (v := Gr[14]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
  xstep Hc with P15 (v := Gr[15]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5']))
  all_goals try mside
  have h4e : (f .GPR)[4]! = sp := by xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5', a6, a6']
  have hke : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  generalize hG4 : f .GPR = G4 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4e])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4e]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), hke i hi]
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave P14 := ptsN_of_bytes $$ P14
  ihave P15 := ptsN_of_bytes $$ P15
  iapply Hk $$ %f %hret [HW Sc P3 P5 P12 P13 P14 P15] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 9 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 9) = sp - 72 from rfl]
  iframe HW
  iapply (xga_frame (by omega)) $$ Sc [P3 P5 P12 P13 P14 P15]
  isplitl [P3]
  · iexact P3
  isplitl [P5]
  · iexact P5
  isplitl [P12]
  · iexact P12
  isplitl [P13]
  · iexact P13
  isplitl [P14]
  · iexact P14
  iexact P15

/-- The closure of `xg8_open` at `sp - 72`. -/
abbrev xgaCl (e : XGEnv) (n : Nat) (sp : Addr) (s : Jit.JS) : IP :=
  iprop(∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (sp - 224) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
    xgW e (n - 9) (sp - 72) { s with buf := bs })

variable [SafeJIT.Holds deopt_if_spec.Stmt] [SafeJIT.Holds refine_spec.Stmt]

/-- The state after the `put8` of the final check (before `deopt_if`). -/
abbrev xgaS1 (s : Jit.JS) : Jit.JS := { s with buf := s.buf ++ [1#8] }

set_option maxHeartbeats 32000000 in
/-- The fast path of the final `put8` from `0x40e583` (`rax` the buffer, `rdx` its length), then
`deopt_if`, restore and the tail call to `refine`. -/
theorem xga_tail3 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {b : Addr} {cap k : Nat}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e583#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 k) (h0 : (f .GPR)[0]! = b)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hk : (k : Int) < e.fi.fc.maxStack) (hlt : s.buf.length < cap)
    (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 160 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e3c0#64 xgaCode -∗ gP e Φ -∗ slots (sp - 224) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xgaCl e n sp s -∗ slots (sp - 72) 3 -∗ xgiFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      xgaRK e Φ E n sp ra dq pm Gr
        (Jit.jexec (Jit.refine k 4) e.i (Jit.jexec (Jit.deoptIf (some 5)) e.i (xgaS1 s)).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl Sc ⟨P3, P5, P12, P13, P14, P15⟩ Hr Hk
  have hms := e.hms
  generalize hG : f .GPR = G0 at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%ecx; mov %rbx,%rdi; mov $5,%esi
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
  -- movb $1,(%rax,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (1#8 : BitVec 8))
  all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xg8_byte]
  subst hl1
  ihave Hbuf := xg8_close_buf (j := e.j) (b := b) (bs := s.buf ++ [1#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [1#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [1#8]) %(by simp) Hs Hos Hbuf
  -- call deopt_if
  rw [show n - 9 = n - 10 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e59a#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [h4]
  have hce : XGC e f &deopt_if#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f) (s := xgaS1 s)
    (cc := some 5) hce (by omega) (by xreg; rfl) (by intro c hc; cases hc; omega) (by simp; omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h3
  have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 k := by rw [hk2 12 (by decide)]; xreg; exact h12
  replace h42 : (f2 .GPR)[4]! = sp - 72 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.deoptIf (some 5)) e.i (xgaS1 s)).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 10 + 1 = n - 9 by omega]
  -- add $0x18,%rsp; mov %r12d,%esi; mov %rbx,%rdi; mov $4,%edx
  xstep Hc
  have e12 : gpr32 f2 12 = BitVec.ofNat 32 k := by
    unfold gpr32; xreg; rw [g12]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [e12] at hgpr
  xstep Hc
  xstep Hc
  have hq0 : (f2 .GPR)[4]! = sp - 48 := by xreg; rw [h42]; bv_omega
  have q6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 (k : Int) := by
    xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q7 : (f2 .GPR)[7]! = e.j := by xreg; exact g3
  have q2 : (f2 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 4 := by xreg; rfl
  generalize hG3 : f2 .GPR = G3 at *
  clear hgpr
  -- pops
  have a1 : sp - 48 + 8 = sp - 40 := by bv_omega
  have a2 : sp - 40 + 8 = sp - 32 := by bv_omega
  have a3 : sp - 32 + 8 = sp - 24 := by bv_omega
  have a4 : sp - 24 + 8 = sp - 16 := by bv_omega
  have a5 : sp - 16 + 8 = sp - 8 := by bv_omega
  have a6 : sp - 8 + 8 = sp := by bv_omega
  have a1' : sp - 48 + 8#64 = sp - 40 := a1
  have a2' : sp - 40 + 8#64 = sp - 32 := a2
  have a3' : sp - 32 + 8#64 = sp - 24 := a3
  have a4' : sp - 24 + 8#64 = sp - 16 := a4
  have a5' : sp - 16 + 8#64 = sp - 8 := a5
  have a6' : sp - 8 + 8#64 = sp := a6
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [hq0])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 40) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (first | simp only [hq0, a1, a1'] | (xreg; simp only [hq0, a1, a1']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2'] | (xreg; simp only [hq0, a1, a1', a2, a2']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[13]!]
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[14]!]
  xstep Hc with P14 (v := Gr[14]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
  xstep Hc with P15 (v := Gr[15]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5']))
  all_goals try mside
  -- jmp refine
  xstep Hc
  have hsp4 : (f2 .GPR)[4]! = Gr[4]! := by
    xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5', a6, a6', hsp]
  have hcs : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hcs' : XGC e f2 &refine#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact q7⟩
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave P14 := ptsN_of_bytes $$ P14
  ihave P15 := ptsN_of_bytes $$ P15
  ihave Fr := (xga_frame (Gr := Gr) (by omega)) $$ Sc [P3 P5 P12 P13 P14 P15]
  · isplitl [P3]
    · iexact P3
    isplitl [P5]
    · iexact P5
    isplitl [P12]
    · iexact P12
    isplitl [P13]
    · iexact P13
    isplitl [P14]
    · iexact P14
    iexact P15
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s1) 9 (by omega) (by omega) $$ [HW Fr]
  · rw [show sp - BitVec.ofNat 64 (8 * 9) = sp - 72 from rfl]
    iframe HW; iexact Fr
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s1) (G0 := Gr)
    (m := Jit.refine k 4) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.refine k 4) e.i s1).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := refine_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f2) (s := s1) (k := k) (t := 4)
    hcs' (by omega) (by xreg; exact q6) (by xreg; exact q2) (by omega) hk (by decide)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The grow path of the final `put8` from `0x40e659` (`edx = esi = nc` the new capacity): store
the capacity, `xrealloc`, reload, and back to `xga_tail3`. -/
theorem xga_grow3 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {b : Addr} {nc k : Nat}
    {wc : BitVec 32}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e659#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 k)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hk : (k : Int) < e.fi.fc.maxStack) (hlt : s.buf.length < nc)
    (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 160 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e3c0#64 xgaCode -∗ gP e Φ -∗ slots (sp - 224) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xgaCl e n sp s -∗ slots (sp - 72) 3 -∗ xgiFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      xgaRK e Φ E n sp ra dq pm Gr
        (Jit.jexec (Jit.refine k 4) e.i (Jit.jexec (Jit.deoptIf (some 5)) e.i (xgaS1 s)).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl Sc Fr Hr Hk
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := sp - 80) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (e.j + 8#64) b, show sp - 80 = sp - 72 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 72 - 8) w1]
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e665#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 72 - 8 := by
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
  rw [h4c, h7c, show sp - 72 - 8 - 144 = sp - 224 by bv_omega] at M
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
  -- jmp 0x40e583
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xga_tail3 (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := G2[0]!) (cap := nc) (k := k)
    hn hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    hsp hal hs8
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h32)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [hk2 12 (by decide), hk1 12 (by decide)]; exact h12)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hk hlt hcap hl hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc Fr Hr Hk

end SafeJIT.X86.Sep
