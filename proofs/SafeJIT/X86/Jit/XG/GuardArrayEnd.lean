import SafeJIT.X86.Jit.XG.GuardArrayChk

/-! `guard_array` (`src/x86_64/jit.c`), the end of the fast path: the second stype check
(`xga_end`), the `put8` after the second shift (`xga_t2`/`xga_g2`) and the site after the second
shift's `emit` (`xga_site2`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt]
variable [SafeJIT.Holds deopt_if_spec.Stmt] [SafeJIT.Holds refine_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

/-- The state after the second stype check. -/
abbrev xgaE (i : Jit.JIn) (r k : Nat) (s : Jit.JS) : Jit.JS :=
  if s.stype.getD k 0 = 4 then s else
    (Jit.jexec (Jit.refine k 4) i (Jit.jexec (Jit.deoptIf (some 5)) i (xgaS1 (xgaC i r s))).2).2

/-- `put8(16)`. -/
abbrev xga16 (s : Jit.JS) : Jit.JS := { s with buf := s.buf ++ [16#8] }

set_option maxHeartbeats 32000000 in
/-- From `0x40e465`: the second stype check, then `xga_fin` or `xga_chk`. -/
theorem xga_end {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {r k : Nat}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e465#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 r) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 k)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 k) (hr : r < 16)
    (hk : (k : Int) < e.fi.fc.maxStack) (hl : s.buf.length + 200 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e3c0#64 xgaCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗
      slots (sp - 72) 3 -∗ xgiFr Gr sp -∗ bytesQ sp dq pm (qword ra) -∗
      xgaRK e Φ E n sp ra dq pm Gr (xgaE e.i r k s) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Sc Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  ihave ⟨%ps, %ht8, Pps, Pk, Cl⟩ := xg_stype_rd (k := k) (by omega) $$ HW
  -- mov 0x140(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  -- cmpb $4,(%rax,%r13,1)
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) _]
  xstep Hc with Pk (v := ((BitVec.ofNat 8 (s.stype.getD k 0) : BitVec 8) : BitVec (8 * 1)))
  all_goals try (xreg; rw [h13]; done)
  all_goals try (xreg; rw [h13, BitVec.add_comm]; done)
  all_goals try (xreg; done)
  all_goals try (xreg; rw [BitVec.add_comm]; done)
  all_goals try (rw [h13])
  all_goals try pside
  -- jne
  xstep Hc
  have d4 : (f .GPR)[4]! = sp - 72 := by xreg; exact h4
  have d3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have d5 : (f .GPR)[5]! = BitVec.ofNat 64 r := by xreg; exact h5
  have d12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact h12
  ihave HW := Cl $$ Pps Pk
  by_cases ht : s.stype.getD k 0 = 4
  · simp only [xgaE, if_pos ht]
    rw [ht] at hrip
    simp at hrip
    iapply (xga_fin (s := s) hn hcfg hrip d4 hsp hs8 hpm) $$ Hc HW Sc Fr Hr Hk
  · simp only [xgaE, if_neg ht]
    have hne : (BitVec.ofNat 8 (s.stype.getD k 0) - 4#8 == 0) = false := by
      rw [beq_eq_false_iff_ne]; bv_omega
    rw [hne] at hrip
    simp at hrip
    iapply (xga_chk (s := s) hn hcfg hrip d4 hsp hal hs8 d3 d5 d12 hr hk hl hpm) $$ Hc HP HW Sc Fr Hr Hk

set_option maxHeartbeats 32000000 in
/-- The fast path of the `put8` from `0x40e45b` (`rax` the buffer, `rdx` its length), then
`xga_end`. -/
theorem xga_t2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {b : Addr} {cap r k : Nat}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e45b#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 r) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 k)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 k) (h0 : (f .GPR)[0]! = b)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length) (hr : r < 16)
    (hk : (k : Int) < e.fi.fc.maxStack) (hlt : s.buf.length < cap)
    (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 210 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e3c0#64 xgaCode -∗ gP e Φ -∗ slots (sp - 224) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xgaCl e n sp s -∗ slots (sp - 72) 3 -∗ xgiFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      xgaRK e Φ E n sp ra dq pm Gr (xgaE e.i r k (xga16 s)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl Sc Fr Hr Hk
  have hms := e.hms
  generalize hG : f .GPR = G0 at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%ecx
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl' : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov %ecx,0x10(%rbx)
  rw [ptsN_eq_bytes 4 (e.j + 16#64) _]
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try (rw [hl'])
  all_goals try pside
  -- movb $0x10,(%rax,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (16#8 : BitVec 8))
  all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xg8_byte]
  subst hl1
  ihave Hbuf := xg8_close_buf (j := e.j) (b := b) (bs := s.buf ++ [16#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [16#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [16#8]) %(by simp) Hs Hos Hbuf
  iapply (xga_end (s := xga16 s) hn hcfg hrip (by xreg; exact h4) hsp hal hs8 (by xreg; exact h3)
    (by xreg; exact h5) (by xreg; exact h12) (by xreg; exact h13) hr hk (by simp; omega) hpm)
    $$ Hc HP HW Sc Fr Hr Hk

set_option maxHeartbeats 16000000 in
/-- The grow path of the `put8` from `0x40e5ce` (`edx = esi = nc` the new capacity), then
`xga_t2`. -/
theorem xga_g2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {b : Addr} {nc r k : Nat}
    {wc : BitVec 32}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e5ce#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 r) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 k)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 k)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc) (hr : r < 16)
    (hk : (k : Int) < e.fi.fc.maxStack) (hlt : s.buf.length < nc)
    (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 210 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e3c0#64 xgaCode -∗ gP e Φ -∗ slots (sp - 224) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xgaCl e n sp s -∗ slots (sp - 72) 3 -∗ xgiFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      xgaRK e Φ E n sp ra dq pm Gr (xgaE e.i r k (xga16 s)) -∗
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e5da#64 := ⟨_, rfl⟩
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
  have h52 : G2[5]! = BitVec.ofNat 64 r := by rw [hk2 5 (by decide), hk1 5 (by decide), h5]
  have h122 : G2[12]! = BitVec.ofNat 64 k := by rw [hk2 12 (by decide), hk1 12 (by decide), h12]
  have h132 : G2[13]! = BitVec.ofNat 64 k := by rw [hk2 13 (by decide), hk1 13 (by decide), h13]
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
  -- jmp 0x40e45b
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xga_t2 (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := G2[0]!) (cap := nc) (r := r) (k := k)
    hn hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    hsp hal hs8
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h32)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h52)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h122)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h132)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hr hk hlt hcap hl hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc Fr Hr Hk

set_option maxHeartbeats 16000000 in
/-- After the second shift's `emit` (`0x40e448`): pop its arguments, read the buffer length and
capacity, and go to the fast or grow path of the `put8`. -/
theorem xga_site2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {r k : Nat}
    {v1 v2 : BitVec 64}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e448#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 r) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 k)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 k) (hr : r < 16)
    (hk : (k : Int) < e.fi.fc.maxStack) (hl : s.buf.length + 210 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e3c0#64 xgaCode -∗ gP e Φ -∗ xgW e (n - 11) (sp - 88) s -∗
      ptsN (sp - 88) (.own 1) rwPerm 8 v1 -∗ ptsN (sp - 80) (.own 1) rwPerm 8 v2 -∗
      slots (sp - 72) 3 -∗ xgiFr Gr sp -∗ bytesQ sp dq pm (qword ra) -∗
      xgaRK e Φ E n sp ra dq pm Gr (xgaE e.i r k (xga16 s)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW A1 A2 Sc Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  -- pop %rax
  rw [ptsN_eq_bytes 8 (sp - 88) v1]
  xstep Hc with A1 (v := v1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  -- movslq 0x10(%rbx),%rdx
  ihave ⟨Hs', Hos', HB, Cl'⟩ := xg8_open (n := n - 11) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HB := xg8_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl' $$ %s.buf %(le_refl _) Hs' Hos' HB
  -- pop %rcx
  have hq : G0[4]! + 8 = sp - 80 := by rw [h4]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 80) v2]
  xstep Hc with A2 (v := v2)
  all_goals try (first | rw [hq] | (xreg; rw [hq]))
  all_goals try mside
  ihave A1 := ptsN_of_bytes $$ A1
  ihave A2 := ptsN_of_bytes $$ A2
  ihave HW := xgW_pop (e := e) (sp := sp - 72) (n := n - 9) (s := s) 2 (by omega) (by bv_omega) $$ [HW A1 A2]
  · rw [show sp - 72 - BitVec.ofNat 64 (8 * 2) = sp - 88 by bv_omega, show n - 9 - 2 = n - 11 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [A1]
    · iexists _; iexact A1
    rw [show sp - 88 + 8 = sp - 80 by bv_omega]
    iapply slots_succ.2
    isplitl [A2]
    · iexists _; iexact A2
    iapply slots_zero
  -- the `put8` site
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := n - 9) (by omega) $$ HW
  rw [show sp - 72 - 152 = sp - 224 by bv_omega]
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  -- cmp 0x14(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  rw [hx2] at hzf
  -- je
  xstep Hc
  have hk4 : (f .GPR)[4]! = sp - 72 := by xreg; rw [hq]; bv_omega
  have hk3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have hk5 : (f .GPR)[5]! = BitVec.ofNat 64 r := by xreg; exact h5
  have hk12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact h12
  have hk13 : (f .GPR)[13]! = BitVec.ofNat 64 k := by xreg; exact h13
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  clear hgpr
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    -- test %edx,%edx; jne
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    by_cases hz : s.buf.length = 0
    · rw [if_neg (by rw [hz]; decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx
      xstep Hc
      xstep Hc
      iapply xga_g2 (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096) (r := r) (k := k)
        hn hcfg hrip (by xreg; exact hk4) hsp hal hs8 (by xreg; exact hk3) (by xreg; exact hk5)
        (by xreg; exact hk12) (by xreg; exact hk13)
        (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) hr hk (by omega) (by omega) (by omega)
        hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc Fr Hr Hk
    · rw [if_pos (by
        have : BitVec.ofNat 32 s.buf.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 s.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- add %edx,%edx; movslq %edx,%rsi; jmp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp <;> omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      iapply xga_g2 (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        (r := r) (k := k)
        hn hcfg hrip (by xreg; exact hk4) hsp hal hs8 (by xreg; exact hk3) (by xreg; exact hk5)
        (by xreg; exact hk12) (by xreg; exact hk13)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by xreg; exact cs_sext_ofNat (by omega)) hr hk (by omega) (by omega) (by omega)
        hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc Fr Hr Hk
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    -- mov 0x8(%rbx),%rax
    rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xga_t2 (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap) (r := r) (k := k)
      hn hcfg hrip (by xreg; exact hk4) hsp hal hs8 (by xreg; exact hk3) (by xreg; exact hk5)
      (by xreg; exact hk12) (by xreg; exact hk13)
      (by xreg) (by xreg; exact hk2) hr hk (by omega) hc1 (by omega)
      hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc Fr Hr Hk

end SafeJIT.X86.Sep
