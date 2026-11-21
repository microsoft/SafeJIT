import SafeJITX86.Jit.XG.Dup2B

/-! `gen_dup2` (`src/x86_64/jit.c`), part C: the grow paths of site D (`disp8`) and of the `disp32`
loop, shared as `xd2_grm`/`xd2_gr`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The continuation of a grow path: back at the fast path `r1` with a grown buffer `b'` (in
`rdi`), `rdx` the length, and (in the loop, `lp`) `ecx = w1` preserved. -/
abbrev xd2Kt (E : CoPset) (Φ : Byte → IP) (e : XGEnv) (Gr : Vector (BitVec 64) 16) (sp : Addr)
    (D : Nat) (o m : BitVec 64) (lp : Bool) (w1 : BitVec 32) (r1 : BitVec 64) (s : Jit.JS) : IP :=
  iprop(∀ f' b' nc, ⌜Cfg f' ∧ f' .RIP = r1 ∧ xd2V e Gr sp D o m (f' .GPR) ∧
      (lp = true → (f' .GPR)[1]!.setWidth 32 = w1) ∧
      (f' .GPR)[7]! = b' ∧ (f' .GPR)[2]! = BitVec.ofNat 64 s.buf.length ∧
      s.buf.length < nc ∧ nc ≤ max 4096 (2 * s.buf.length)⌝ -∗
    slots (sp - 224) 21 -∗ xjOs e.os -∗ ptsN (e.j + 8#64) (.own 1) rwPerm 8 b' -∗
    ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
    ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc s.buf -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The grow tail of site D from `0x40d5e9` (`edx = esi = nc`, `rdi` the buffer): store the
capacity, `xrealloc`, reload, and jump to `0x40d445`. -/
theorem xd2_grmD {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o m : BitVec 64} {b : Addr} {nc : Nat}
    {wc w1' : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d5e9#64) (hV : xd2V e Gr sp D o m (f .GPR))
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h7 : (f .GPR)[7]! = b)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xd2Kt E Φ e Gr sp D o m false w1' 0x40d445#64 s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h4 := hV.1
  ihave ⟨Hs, ⟨%w1, H0⟩, Hs2⟩ := xd2_split $$ Hs
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (e.j + 8#64) b, show sp - 80 = sp - 72 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 72 - 8) w1]
  -- mov %edx,0x14(%rbx)
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx2])
  all_goals try pside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  -- call xrealloc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d5f1#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [e1, h4] | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 72 - 8 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := w7_xrealloc (os := e.os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
    (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 72 - 8 - 144 = sp - 224 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hV2 : xd2V e Gr sp D o m G2 :=
    xd2V_cs hV (by rw [h42]; bv_omega) (fun i hi => (hk2 i hi).trans (hk1 i hi))
  clear hV
  have h32 : G2[3]! = e.j := hV2.2.1
  have h42' : G2[4]! = sp - 72 := hV2.1
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h32])
  all_goals try pside
  ihave Hs := xd2_cat $$ Hs H0 Hs2
  -- mov %rax,0x8(%rbx)
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (first | rw [h32] | (xreg; rw [h32]))
  all_goals try (subst hb2; mside)
  -- mov %rax,%rdi; jmp
  xstep Hc
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply K $$ %f2 %(G2[0]!) %nc
    %⟨hcfg, hrip, by xd2v, by simp, by xreg, by xreg; exact cs_sext_ofNat (by omega), hlt, hcap⟩
    Hs Hos Hpb Hlen Hcap Bc

set_option maxHeartbeats 16000000 in
/-- The grow tail of the loop from `0x40d559` (`edx = esi = nc`, `rdi` the buffer, `ecx = w1`):
store the capacity, `xrealloc` (with `w1` saved at `0xc(%rsp)`), reload, and jump to `0x40d4b0`. -/
theorem xd2_grmL {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o m : BitVec 64} {b : Addr} {nc : Nat}
    {wc w1' : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d559#64) (hV : xd2V e Gr sp D o m (f .GPR))
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h7 : (f .GPR)[7]! = b) (hx1 : gpr32 f 1 = w1')
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xd2Kt E Φ e Gr sp D o m true w1' 0x40d4b0#64 s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  have hx1G : (f .GPR)[1]!.setWidth 32 = w1' := hx1
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h4 := hV.1
  ihave ⟨Hs, ⟨%w1, H0⟩, Hs2⟩ := xd2_split $$ Hs
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (e.j + 8#64) b, show sp - 80 = sp - 72 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 72 - 8) w1]
  -- mov %edx,0x14(%rbx)
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx2])
  all_goals try pside
  ihave ⟨%w2, %x3, %y3, H2, H3a, H3b⟩ := xd2_pad4_open $$ Hs2
  rw [ptsN_eq_bytes 4 (sp - 72 + 12#64) y3]
  have hx1' : gpr32 f 1 = w1' := by first | (simp only [gpr32, hgpr]; exact hx1G) | (unfold gpr32; xreg; exact hx1G)
  -- mov %ecx,0xc(%rsp)
  xstep Hc with H3b writes (bytesOf 4 w1')
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (rw [hx1'])
  all_goals try pside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  -- call xrealloc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d565#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [e1, h4] | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 72 - 8 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := w7_xrealloc (os := e.os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
    (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 72 - 8 - 144 = sp - 224 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hV2 : xd2V e Gr sp D o m G2 :=
    xd2V_cs hV (by rw [h42]; bv_omega) (fun i hi => (hk2 i hi).trans (hk1 i hi))
  clear hV
  have h32 : G2[3]! = e.j := hV2.2.1
  have h42' : G2[4]! = sp - 72 := hV2.1
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h32])
  all_goals try pside
  -- mov 0xc(%rsp),%ecx
  xstep Hc with H3b (v := w1')
  all_goals try (first | rw [h42'] | (xreg; rw [h42']))
  all_goals try pside
  ihave H3b := ptsN_of_bytes $$ H3b
  ihave Hs2 := xd2_pad4_close $$ H2 H3a H3b
  ihave Hs := xd2_cat $$ Hs H0 Hs2
  -- mov %rax,0x8(%rbx)
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (first | rw [h32] | (xreg; rw [h32]))
  all_goals try (subst hb2; mside)
  -- mov %rax,%rdi; jmp
  xstep Hc
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply K $$ %f2 %(G2[0]!) %nc
    %⟨hcfg, hrip, by xd2v, fun _ => by xreg; apply BitVec.eq_of_toNat_eq; simp, by xreg,
      by xreg; exact cs_sext_ofNat (by omega), hlt, hcap⟩
    Hs Hos Hpb Hlen Hcap Bc

set_option maxHeartbeats 16000000 in
/-- The grow path from `0x40d5e0` (site D) or `0x40d550` (the loop) (`edx = len = cap`). -/
theorem xd2_gr {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o m : BitVec 64} {b : Addr} {r0 r1 : BitVec 64}
    {lp : Bool} {w1' : BitVec 32}
    (hw : (r0 = 0x40d5e0#64 ∧ r1 = 0x40d445#64 ∧ lp = false) ∨ (r0 = 0x40d550#64 ∧ r1 = 0x40d4b0#64 ∧ lp = true))
    (hcfg : Cfg f) (hrip : f .RIP = r0) (hV : xd2V e Gr sp D o m (f .GPR))
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length) (hx1 : lp = true → gpr32 f 1 = w1')
    (h7 : (f .GPR)[7]! = b) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ gbuf b s.buf.length s.buf -∗
      xd2Kt E Φ e Gr sp D o m lp w1' r1 s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc K
  have hx2G : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 s.buf.length := hx2
  have hx1G : lp = true → (f .GPR)[1]!.setWidth 32 = w1' := hx1
  generalize hG : f .GPR = G0 at *
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := hw <;> (
  -- test %edx,%edx; je
  xstep Hc
  rw [hx2] at hzf
  xstep Hc
  by_cases hz : s.buf.length = 0
  · rw [if_pos (by rw [hz]; decide)] at hrip
    -- mov $0x1000,%esi; mov $0x1000,%edx; jmp
    xstep Hc
    xstep Hc
    xstep Hc
    first
    | iapply xd2_grmD (e := e) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096)
        hcfg hrip (by xd2v) (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl)
        (by xreg; exact h7) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc K
    | iapply xd2_grmL (e := e) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096)
        hcfg hrip (by xd2v) (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl)
        (by xreg; exact h7) (by simp only [gpr32]; xreg; exact hx1G rfl) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc K
  · rw [if_neg (by
      have : BitVec.ofNat 32 s.buf.length ≠ 0 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have h' : (BitVec.ofNat 32 s.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
      rw [h']; decide)] at hrip
    have hx2' : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      first | (simp only [gpr32, hgpr]; exact hx2G) | (simp only [gpr32]; xreg; exact hx2G)
    -- add %edx,%edx; movslq %edx,%rsi
    xstep Hc
    rw [hx2'] at hgpr
    have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp; omega
    xstep Hc
    rw [hy] at hgpr
    first
    | iapply xd2_grmD (e := e) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        hcfg hrip (by xd2v)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by xreg; exact h7)
        (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc K
    | iapply xd2_grmL (e := e) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        hcfg hrip (by xd2v)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by xreg; exact h7) (by simp only [gpr32]; xreg; exact hx1G rfl)
        (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc K)

set_option maxHeartbeats 16000000 in
/-- Site D, fast path from `0x40d445` (`rdi` the buffer, `rdx` its length): `buf[len++] = o`. -/
theorem xd2_tD {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o : Nat} {m : BitVec 64} {b : Addr} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d445#64) (hV : xd2V e Gr sp D (BitVec.ofNat 64 o) m (f .GPR))
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xd2Cl e n sp s -∗ xd2KA E Φ e n Gr sp D (BitVec.ofNat 64 o) 0x40d3c7#64 (xdpP s (BitVec.ofNat 8 o)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h14 := hV.2.2.2.1
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%eax
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov %eax,0x10(%rbx)
  rw [ptsN_eq_bytes 4 (e.j + 16#64) _]
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try (rw [hl])
  all_goals try pside
  -- mov %r14b,(%rdi,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (BitVec.ofNat 8 o))
  all_goals try (first | rw [h7, h2] | (xreg; rw [h7, h2]))
  all_goals try (first | rw [h14] | (xreg; rw [h14]))
  all_goals try (rw [show BitVec.setWidth 8 (BitVec.ofNat 64 o) = BitVec.ofNat 8 o by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd]; try omega])
  all_goals try pside
  -- jmp
  xstep Hc
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← w7_byte]
  subst hl1
  ihave Hbuf := w7_close_buf (j := e.j) (b := b) (bs := s.buf ++ [BitVec.ofNat 8 o]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [BitVec.ofNat 8 o]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [BitVec.ofNat 8 o]) %(by simp) Hs Hos Hbuf
  iapply K $$ %f %m %⟨hcfg, hrip, by xd2v⟩ HW

set_option maxHeartbeats 16000000 in
/-- Site D from `0x40d434` (`r12 = o < 128`): the `disp8` byte. -/
theorem xd2_sD {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o : Nat} {m : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d434#64) (hV : xd2V e Gr sp D (BitVec.ofNat 64 o) m (f .GPR))
    (hn : 28 ≤ n) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xd2KA E Φ e n Gr sp D (BitVec.ofNat 64 o) 0x40d3c7#64 (xdpP s (BitVec.ofNat 8 o)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  ihave ⟨Hs, Hos, HB, Cl⟩ := xd2_open (c := sp - 56) (by omega) $$ HW
  rw [show sp - 56 - 168 = sp - 224 by bv_omega]
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := w7_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := w7_gbuf_len $$ Bc
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h3])
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  -- mov 0x8(%rbx),%rdi
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try mside
  ihave Hpb := ptsN_of_bytes $$ Hpb
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  -- cmp 0x14(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  rw [hx2] at hzf
  ihave Hcap := ptsN_of_bytes $$ Hcap
  -- je
  xstep Hc
  have hV' : xd2V e Gr sp D (BitVec.ofNat 64 o) m (f .GPR) := by xd2v
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hk7 : (f .GPR)[7]! = b := by xreg
  have hx2' : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    iapply xd2_gr (e := e) (s := s) (Gr := Gr) (sp := sp) (b := b) (w1' := 0)
      (Or.inl ⟨rfl, rfl, rfl⟩) hcfg hrip hV' hx2' (by simp) hk7 hl
      $$ Hc HP Hs Hos Hpb Hlen Hcap Bc [Cl K]
    iintro %f' %b' %nc %⟨hcfg', hrip', hV2, -, h7', h2', hlt, hcap⟩ Hs Hos Hpb Hlen Hcap Bc
    iapply xd2_tD (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b') (cap := nc)
      hcfg' hrip' hV2 h7' h2' hlt hcap hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    iapply xd2_tD (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap)
      hcfg hrip hV' hk7 hk2 (by omega) hc1 hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

end SafeJIT.X86.Sep
