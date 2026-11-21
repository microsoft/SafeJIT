import SafeJITX86.Jit.XG.DupB

/-! `gen_dup` (`src/x86_64/jit.c`), part C: the grow paths of site D (`disp8`) and of the `disp32`
loop, shared as `xdp_grm`/`xdp_gr`. -/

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
`rdi`), `rdx` the length, and `r14` preserved. -/
abbrev xdpKt (E : CoPset) (Φ : Byte → IP) (e : XGEnv) (Gr : Vector (BitVec 64) 16) (sp : Addr)
    (D : Nat) (r12v m w14 : BitVec 64) (r1 : BitVec 64) (s : Jit.JS) : IP :=
  iprop(∀ f' b' nc, ⌜Cfg f' ∧ f' .RIP = r1 ∧ xdpV e Gr sp D r12v m (f' .GPR) ∧ (f' .GPR)[14]! = w14 ∧
      (f' .GPR)[7]! = b' ∧ (f' .GPR)[2]! = BitVec.ofNat 64 s.buf.length ∧
      s.buf.length < nc ∧ nc ≤ max 4096 (2 * s.buf.length)⌝ -∗
    slots (sp - 192) 19 -∗ xjOs e.os -∗ ptsN (e.j + 8#64) (.own 1) rwPerm 8 b' -∗
    ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
    ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗ gbuf b' nc s.buf -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The grow tail from `r0` (`0x40d282` for site D, `0x40d1de` for the loop; `edx = esi = nc`,
`rdi` the buffer): store the capacity, `xrealloc`, reload, and jump to `r1`. -/
theorem xdp_grm {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m w14 : BitVec 64} {b : Addr} {nc : Nat}
    {wc : BitVec 32} {r0 ra r1 : BitVec 64}
    (hw : (r0 = 0x40d282#64 ∧ ra = 0x40d28a#64 ∧ r1 = 0x40d193#64) ∨
      (r0 = 0x40d1de#64 ∧ ra = 0x40d1e6#64 ∧ r1 = 0x40d153#64))
    (hcfg : Cfg f) (hrip : f .RIP = r0) (hV : xdpV e Gr sp D r12v m (f .GPR))
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h7 : (f .GPR)[7]! = b) (h14 : (f .GPR)[14]! = w14)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d060#64 xdpCode -∗ gP e Φ -∗ slots (sp - 192) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xdpKt E Φ e Gr sp D r12v m w14 r1 s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h4 := hV.1
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := sp - 48) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (e.j + 8#64) b, show sp - 48 = sp - 40 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 40 - 8) w1]
  obtain ⟨rfl, hra, rfl⟩ | ⟨rfl, hra, rfl⟩ := hw <;> (
  -- mov %edx,0x14(%rbx)
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx2])
  all_goals try pside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  -- call xrealloc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = ra := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [e1, h4] | rw [h4])
  all_goals try (subst hra1; (try rw [hra]); mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 40 - 8 := by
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
  rw [h4c, h7c, show sp - 40 - 8 - 144 = sp - 192 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  rw [hra] at hrip2
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hV2 : xdpV e Gr sp D r12v m G2 := by
    obtain ⟨v4, v3, v5, v12, v13, v15⟩ := hV
    refine ⟨by rw [h42]; bv_omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hk2 3 (by decide), hk1 3 (by decide)]; assumption)
      | (rw [hk2 5 (by decide), hk1 5 (by decide)]; assumption)
      | (rw [hk2 12 (by decide), hk1 12 (by decide)]; assumption)
      | (rw [hk2 13 (by decide), hk1 13 (by decide)]; assumption)
      | (rw [hk2 15 (by decide), hk1 15 (by decide)]; assumption)
  have h142 : G2[14]! = w14 := by rw [hk2 14 (by decide), hk1 14 (by decide)]; exact h14
  clear hV
  have h32 : G2[3]! = e.j := hV2.2.1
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
  -- mov %rax,%rdi; jmp
  xstep Hc
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply K $$ %f2 %(G2[0]!) %nc
    %⟨hcfg, hrip, by xdpv, by xreg; exact h142, by xreg, by xreg; exact cs_sext_ofNat (by omega), hlt, hcap⟩
    Hs Hos Hpb Hlen Hcap Bc)

set_option maxHeartbeats 16000000 in
/-- The grow path from `r0` (`0x40d270` for site D, `0x40d1d0` for the loop; `edx = len = cap`). -/
theorem xdp_gr {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m w14 : BitVec 64} {b : Addr} {r0 r1 : BitVec 64}
    (hw : (r0 = 0x40d270#64 ∧ r1 = 0x40d193#64) ∨ (r0 = 0x40d1d0#64 ∧ r1 = 0x40d153#64))
    (hcfg : Cfg f) (hrip : f .RIP = r0) (hV : xdpV e Gr sp D r12v m (f .GPR))
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length)
    (h7 : (f .GPR)[7]! = b) (h14 : (f .GPR)[14]! = w14) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d060#64 xdpCode -∗ gP e Φ -∗ slots (sp - 192) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ gbuf b s.buf.length s.buf -∗
      xdpKt E Φ e Gr sp D r12v m w14 r1 s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc K
  have hx2G : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 s.buf.length := hx2
  generalize hG : f .GPR = G0 at *
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hw <;> (
  -- test %edx,%edx; jne
  xstep Hc
  rw [hx2] at hzf
  xstep Hc
  by_cases hz : s.buf.length = 0
  · rw [if_neg (by rw [hz]; decide)] at hrip
    -- mov $0x1000,%esi; mov $0x1000,%edx
    xstep Hc
    xstep Hc
    first
    | iapply xdp_grm (e := e) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096)
        (Or.inl ⟨rfl, rfl, rfl⟩) hcfg hrip (by xdpv) (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl)
        (by xreg; exact h7) (by xreg; exact h14) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc K
    | iapply xdp_grm (e := e) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096)
        (Or.inr ⟨rfl, rfl, rfl⟩) hcfg hrip (by xdpv) (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl)
        (by xreg; exact h7) (by xreg; exact h14) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc K
  · rw [if_pos (by
      have : BitVec.ofNat 32 s.buf.length ≠ 0 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have h' : (BitVec.ofNat 32 s.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
      rw [h']; decide)] at hrip
    have hx2' : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hgpr]; exact hx2G
    -- add %edx,%edx; movslq %edx,%rsi; jmp
    xstep Hc
    rw [hx2'] at hgpr
    have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp; omega
    xstep Hc
    rw [hy] at hgpr
    xstep Hc
    first
    | iapply xdp_grm (e := e) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        (Or.inl ⟨rfl, rfl, rfl⟩) hcfg hrip (by xdpv)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by xreg; exact h7) (by xreg; exact h14)
        (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc K
    | iapply xdp_grm (e := e) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        (Or.inr ⟨rfl, rfl, rfl⟩) hcfg hrip (by xdpv)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by xreg; exact h7) (by xreg; exact h14)
        (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc K)

end SafeJIT.X86.Sep
