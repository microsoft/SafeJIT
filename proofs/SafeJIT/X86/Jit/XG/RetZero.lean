import SafeJIT.X86.Jit.XG.RetPut

/-! `gen_return` (`src/x86_64/jit.c`): the inlined `put32(j, 0)` loop of `jump_back`
(`0x40f205`, `ebp` counting down from 4); a copy of the one of `canon_nan`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The registers `gen_return` keeps across its inlined `put8`s: the stack, `j`, and
`r12`–`r15` (from `V`). -/
def xgrR (c j : Addr) (V : Vector (BitVec 64) 16) (f : Regs) : Prop :=
  Cfg f ∧ (f .GPR)[4]! = c ∧ (f .GPR)[3]! = j ∧ (f .GPR)[12]! = V[12]! ∧ (f .GPR)[13]! = V[13]! ∧
    (f .GPR)[14]! = V[14]! ∧ (f .GPR)[15]! = V[15]!

/-- A continuation. -/
abbrev xgrK (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (m : Nat) (c : Addr) (P : Regs → Prop) (s : Jit.JS) : IP :=
  iprop(∀ f', ⌜P f'⌝ -∗ xgW e m c s -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option hygiene false in
/-- Close `xgrR` after a run of steps that keep the registers. -/
macro "xgrr" : tactic => `(tactic| (refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try assumption)))

/-- The registers at the head of iteration `i` of the loop (after the loop: `0x40f221`). -/
def xgrZ (c j : Addr) (V : Vector (BitVec 64) 16) (i : Nat) (f : Regs) : Prop :=
  xgrR c j V f ∧ f .RIP = (if i < 4 then 0x40f205#64 else 0x40f221#64) ∧
    (f .GPR)[5]! = BitVec.ofNat 64 (4 - i)

set_option maxHeartbeats 16000000 in
/-- `0x40f212`: the store of `put8(j, 0)` (`rdi` the buffer, `rdx` its length). -/
theorem xgr_stZ {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {V : Vector (BitVec 64) 16} {cap i : Nat}
    (hR : xgrR c e.j V f) (hrip : f .RIP = 0x40f212#64)
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (4 - i)) (hi : i < 4)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40f190#64 xgrCode -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      (∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
        xgW e m c { s with buf := bs }) -∗
      xgrK e Φ E m c (xgrZ c e.j V (i + 1)) { s with buf := s.buf ++ [0#8] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3, h12, h13, h14, h15⟩ := hR
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  generalize hG : f .GPR = G0 at *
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
  -- movb $0x0,(%rdi,%rdx,1)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (0#8))
  all_goals try (first | rw [h7, h2] | (xreg; rw [h7, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← q5p_byte]
  subst hl1
  ihave Hbuf := q5p_close_buf (j := e.j) (b := b) (bs := s.buf ++ [0#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [0#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [0#8]) %(by simp) Hs Hos Hbuf
  -- sub $0x1,%ebp; jne
  have hr5 : gpr32 f 5 = BitVec.ofNat 32 (4 - i) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [h5]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hr5] at hgpr
  rw [hr5] at hzf
  xstep Hc
  have hr : f .RIP = if i + 1 < 4 then 0x40f205#64 else 0x40f221#64 := by
    rw [hrip]; obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  iapply K $$ %f %⟨by xgrr, hr, ?_⟩ HW
  rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  obtain _ | _ | _ | _ | i := i <;> first | decide | omega

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40f259`: the grow path of `put8(j, 0)` (`edx = esi = nc`, `rdi` the old buffer). -/
theorem xgr_grZ {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {V : Vector (BitVec 64) 16} {nc i : Nat} {wc : BitVec 32}
    (hR : xgrR c e.j V f) (hrip : f .RIP = 0x40f259#64) (h7 : (f .GPR)[7]! = b)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (4 - i)) (hi : i < 4)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40f190#64 xgrCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      (∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
        xgW e m c { s with buf := bs }) -∗
      xgrK e Φ E m c (xgrZ c e.j V (i + 1)) { s with buf := s.buf ++ [0#8] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3, h12, h13, h14, h15⟩ := hR
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := c - 8) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (c - 8) w1]
  -- mov %edx,0x14(%rbx)
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx2])
  all_goals try pside
  -- call xrealloc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f261#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [hgpr]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = c - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := q5p_xrealloc (os := e.os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
    (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show c - 8 - 144 = c - 152 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hkk : ∀ i ∈ calleeSaved, G2[i]! = G0[i]! := fun i hi => by rw [hk2 i hi, hk1 i hi]
  have h32 : G2[3]! = e.j := by rw [hkk 3 (by decide), h3]
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h32])
  all_goals try pside
  -- mov %rax,0x8(%rbx)
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  -- mov %rax,%rdi; jmp 0x40f212
  xstep Hc
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xgr_stZ (e := e) (m := m) (s := s) (b := G2[0]!) (cap := nc) (V := V) (i := i)
    ⟨hcfg, ?_, ?_, ?_, ?_, ?_, ?_⟩ hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 5 (by decide)]; exact h5)
    hi hlt hcap hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  all_goals rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  · rw [h42]; bv_omega
  · exact h32
  · rw [hkk 12 (by decide)]; exact h12
  · rw [hkk 13 (by decide)]; exact h13
  · rw [hkk 14 (by decide)]; exact h14
  · rw [hkk 15 (by decide)]; exact h15

set_option maxHeartbeats 16000000 in
/-- One iteration of the loop from `0x40f205`: `put8(j, 0)`. -/
theorem xgr_itZ {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {V : Vector (BitVec 64) 16} {i : Nat} (hm : 19 ≤ m) (hi : i < 4) (hL : xgrZ c e.j V i f)
    (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40f190#64 xgrCode -∗ gP e Φ -∗ xgW e m c s -∗
      xgrK e Φ E m c (xgrZ c e.j V (i + 1)) { s with buf := s.buf ++ [0#8] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨⟨hcfg, h4, h3, h12, h13, h14, h15⟩, hrip, h5⟩ := hL
  iintro #Hc #HP HW K
  rw [if_pos hi] at hrip
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := q5p_open (n := m) hm $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := q5p_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := q5p_gbuf_len $$ Bc
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  -- mov 0x8(%rbx),%rdi
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try mside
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
  have hR : xgrR c e.j V f := by xgrr
  have hk7 : (f .GPR)[7]! = b := by xreg
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hk5 : (f .GPR)[5]! = BitVec.ofNat 64 (4 - i) := by xreg; exact h5
  clear hgpr
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    obtain ⟨hcfg, h4, h3, h12, h13, h14, h15⟩ := hR
    -- test %edx,%edx; je
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    by_cases hz : s.buf.length = 0
    · rw [if_pos (by rw [hz]; decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx; jmp
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xgr_grZ (e := e) (m := m) (s := s) (b := b) (nc := 4096) (V := V) (i := i)
        (by xgrr) hrip (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; rfl) (by xreg) (by xreg; exact hk5) hi (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · rw [if_neg (by
        have : BitVec.ofNat 32 s.buf.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 s.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- add %edx,%edx; movslq %edx,%rsi
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp <;> omega
      xstep Hc
      rw [hy] at hgpr
      iapply xgr_grZ (e := e) (m := m) (s := s) (b := b) (nc := 2 * s.buf.length) (V := V) (i := i)
        (by xgrr) hrip (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by xreg; exact hk5) hi (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    iapply xgr_stZ (e := e) (m := m) (s := s) (b := b) (cap := cap) (V := V) (i := i)
      hR hrip hk7 hk2 hk5 hi (by omega) hc1 hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

/-- The loop, from iteration `i` (`k = 4 - i` iterations left) to `0x40f221`. -/
theorem xgr_loopZ {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {c : Addr} {V : Vector (BitVec 64) 16}
    (hm : 19 ≤ m) :
    ∀ (k i : Nat) (s : Jit.JS) (f : Regs), i + k = 4 → xgrZ c e.j V i f →
      s.buf.length + k < 2 ^ 29 →
      ⊢ codeAt 0x40f190#64 xgrCode -∗ gP e Φ -∗ xgW e m c s -∗
        xgrK e Φ E m c (xgrZ c e.j V 4) { s with buf := s.buf ++ List.replicate k 0#8 } -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i s f hik hL _
    obtain rfl : i = 4 := by omega
    iintro #Hc #HP HW K
    have h0 : s.buf ++ List.replicate 0 0#8 = s.buf := by simp
    rw [h0]
    iapply K $$ %f %hL HW
  | succ k ih =>
    intro i s f hik hL hl
    have hi : i < 4 := by omega
    iintro #Hc #HP HW K
    iapply xgr_itZ (s := s) hm hi hL (by omega) $$ Hc HP HW
    iintro %f' %hL' HW
    iapply ih (i + 1) { s with buf := s.buf ++ [0#8] } f' (by omega) hL' (by simp; omega) $$ Hc HP HW
    iintro %f'' %hL'' HW
    have h1 : s.buf ++ List.replicate (k + 1) 0#8 = s.buf ++ [0#8] ++ List.replicate k 0#8 := by
      simp [List.replicate_succ]
    rw [h1]
    iapply K $$ %f'' %hL'' HW

end SafeJIT.X86.Sep
