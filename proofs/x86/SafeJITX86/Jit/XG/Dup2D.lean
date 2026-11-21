import SafeJITX86.Jit.XG.Dup2C
import SafeJITX86.Jit.XG.DupD

/-! `gen_dup2` (`src/x86_64/jit.c`), part D: the `put32` loop of the `disp32` displacement. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xd2_sw8 {x : BitVec 64} {w : BitVec 32} (h : x.setWidth 32 = w) : x.setWidth 8 = w.setWidth 8 := by
  subst h; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd]

set_option maxHeartbeats 16000000 in
/-- The loop's fast path from `0x40d4b0` (`rdi` the buffer, `rdx` its length, `cl` the byte,
`r15 = 8 i`): `buf[len++] = cl`, `r15 += 8`, and loop while `r15 ≠ 32`. -/
theorem xd2_tL {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o : BitVec 64} {b : Addr} {cap i : Nat}
    {v : Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d4b0#64)
    (hV : xd2V e Gr sp D o (BitVec.ofNat 64 (8 * i)) (f .GPR)) (hi : i < 4)
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (h1 : (f .GPR)[1]!.setWidth 8 = v)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xd2Cl e n sp s -∗
      xd2K E Φ e n Gr sp D o (BitVec.ofNat 64 (8 * (i + 1)))
        (if i = 3 then 0x40d3c7#64 else 0x40d495#64) (xdpP s v) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%eax
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- add $0x8,%r15d
  have e15 : gpr32 f 15 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hV.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [e15] at hgpr
  have h15 : BitVec.setWidth 64 (BitVec.ofNat 32 (8 * i) + 8#32) = BitVec.ofNat 64 (8 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [h15] at hgpr
  have hl' : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov %eax,0x10(%rbx)
  rw [ptsN_eq_bytes 4 (e.j + 16#64) _]
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try (rw [hl'])
  all_goals try pside
  -- mov %cl,(%rdi,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 v)
  all_goals try (first | rw [h7, h2] | (xreg; rw [h7, h2]))
  all_goals try (first | rw [h1] | (xreg; rw [h1]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← w7_byte]
  subst hl1
  ihave Hbuf := w7_close_buf (j := e.j) (b := b) (bs := s.buf ++ [v]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [v]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [v]) %(by simp) Hs Hos Hbuf
  have hV' : xd2V e Gr sp D o (BitVec.ofNat 64 (8 * (i + 1))) (f .GPR) := by
    obtain ⟨_v4, _v3, _v5, _v14, _v15, _v12, _v13⟩ := hV
    exact ⟨by xreg; exact _v4, by xreg; exact _v3, by xreg; exact _v5, by xreg; exact _v14,
      by xreg, by xreg; exact _v12, by xreg; exact _v13⟩
  have e15' : gpr32 f 15 = BitVec.ofNat 32 (8 * (i + 1)) := by
    unfold gpr32; rw [hV'.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  -- cmp $0x20,%r15d; jne
  xstep Hc
  rw [e15'] at hzf
  xstep Hc
  by_cases h3i : i = 3
  · subst h3i
    rw [if_neg (by decide)] at hrip
    -- jmp
    xstep Hc
    iapply K $$ %f %⟨hcfg, by rw [hrip]; rfl, by rw [hgpr]; exact hV'⟩ HW
  · rw [if_pos (by
      have : BitVec.ofNat 32 (8 * (i + 1)) - 32#32 ≠ 0 := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
      have h' : (BitVec.ofNat 32 (8 * (i + 1)) - 32#32 == 0) = false := beq_eq_false_iff_ne.mpr this
      rw [h']; decide)] at hrip
    iapply K $$ %f %⟨hcfg, by rw [hrip, if_neg h3i], by rw [hgpr]; exact hV'⟩ HW

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

theorem xd2_shr (x : BitVec 32) (i : Nat) (hi : i < 4) :
    x >>> (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 (8 * i))) &&& 31#8) = x >>> (8 * i) := by
  have hs : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 (8 * i))) &&& 31#8 = BitVec.ofNat 8 (8 * i) := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (show 8 * i < 2 ^ 8 by omega)]

theorem xd2_nat (o i : Nat) :
    (o % 4294967296 % 18446744073709551616) >>> (8 * i) % 4294967296 = (o % 4294967296) >>> (8 * i) := by
  rw [Nat.mod_eq_of_lt (show o % 4294967296 < 18446744073709551616 by omega), Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide)))

theorem xd2_byte (o i : Nat) :
    (BitVec.ofNat 32 o >>> (8 * i)).setWidth 8 = (BitVec.ofNat 32 o).extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]

set_option maxHeartbeats 16000000 in
/-- One iteration of the loop from its head `0x40d495` (`r15 = 8 i`, `r14 = o`): put byte `i` of
`o`. -/
theorem xd2_hL {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o i : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d495#64)
    (hV : xd2V e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 (8 * i)) (f .GPR)) (hi : i < 4)
    (hn : 28 ≤ n) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xd2K E Φ e n Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 (8 * (i + 1)))
        (if i = 3 then 0x40d3c7#64 else 0x40d495#64) (xdpP s ((BitVec.ofNat 32 o).extractLsb' (8 * i) 8)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  ihave ⟨Hs, Hos, HB, Cl⟩ := xd2_open (c := sp - 56) (by omega) $$ HW
  rw [show sp - 56 - 168 = sp - 224 by bv_omega]
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := w7_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := w7_gbuf_len $$ Bc
  -- mov %r15d,%ecx; mov %r14d,%eax
  have e15 : gpr32 f 15 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hG]; rw [hV.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [e15] at hgpr
  have e14 : gpr32 f 14 = BitVec.ofNat 32 o := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hV.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [e14] at hgpr
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  -- mov 0x8(%rbx),%rdi
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try mside
  ihave Hpb := ptsN_of_bytes $$ Hpb
  -- shr %cl,%eax
  have e0 : gpr32 f 0 = BitVec.ofNat 32 o := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [e0] at hgpr
  -- mov %eax,%ecx
  have e0' : gpr32 f 0 = BitVec.ofNat 32 o >>> (8 * i) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [xd2_shr _ i hi]; apply BitVec.eq_of_toNat_eq; simp; exact xd2_nat o i
  xstep Hc
  rw [e0'] at hgpr
  have hx1G : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 o >>> (8 * i) := by
    xreg; apply BitVec.eq_of_toNat_eq; simp; exact xd2_nat o i
  have hV' : xd2V e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 (8 * i)) (f .GPR) := by xd2v
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hk7 : (f .GPR)[7]! = b := by xreg
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
  clear hgpr hV
  generalize hG1 : f .GPR = G1 at *
  have h3 := hV'.2.1
  -- cmp 0x14(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  rw [hx2] at hzf
  ihave Hcap := ptsN_of_bytes $$ Hcap
  -- je
  xstep Hc
  have hx2' : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr, hG1, hk2]; apply BitVec.eq_of_toNat_eq; simp
  have hx1' : gpr32 f 1 = BitVec.ofNat 32 o >>> (8 * i) := by
    simp only [gpr32, hgpr, hG1]; exact hx1G
  have hby : ∀ x : BitVec 64, x.setWidth 32 = BitVec.ofNat 32 o >>> (8 * i) →
      x.setWidth 8 = (BitVec.ofNat 32 o).extractLsb' (8 * i) 8 := fun x hx => by
    rw [xd2_sw8 hx, xd2_byte]
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    iapply xd2_gr (e := e) (s := s) (Gr := Gr) (sp := sp) (b := b) (lp := true)
      (w1' := BitVec.ofNat 32 o >>> (8 * i))
      (Or.inr ⟨rfl, rfl, rfl⟩) hcfg hrip (by rw [hgpr]; exact hV') hx2' (fun _ => hx1')
      (by rw [hgpr]; exact hk7) hl
      $$ Hc HP Hs Hos Hpb Hlen Hcap Bc [Cl K]
    iintro %f' %b' %nc %⟨hcfg', hrip', hV2, h1', h7', h2', hlt, hcap⟩ Hs Hos Hpb Hlen Hcap Bc
    iapply xd2_tL (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b') (cap := nc)
      hcfg' hrip' hV2 hi h7' h2' (hby _ (h1' rfl)) hlt hcap hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    iapply xd2_tL (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap)
      hcfg hrip (by rw [hgpr]; exact hV') hi (by rw [hgpr]; exact hk7) (by rw [hgpr]; exact hk2)
      (hby _ (by rw [hgpr]; exact hx1G)) (by omega) hc1 hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

/-- The loop from its head `0x40d495` with `r15 = 8 i`: put bytes `i, …, 3` of `o`. -/
theorem xd2_L {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o : Nat} (hn : 28 ≤ n) :
    ∀ k i (s : Jit.JS) (f : Regs), i + k + 1 = 4 → Cfg f → f .RIP = 0x40d495#64 →
      xd2V e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 (8 * i)) (f .GPR) →
      s.buf.length + 16 + k < 2 ^ 29 →
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xd2KA E Φ e n Gr sp D (BitVec.ofNat 64 o) 0x40d3c7#64
        { s with buf := s.buf ++ (Jit.le32 (BitVec.ofNat 32 o)).drop i } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i s f hik hcfg hrip hV hl
    obtain rfl : i = 3 := by omega
    rw [show (Jit.le32 (BitVec.ofNat 32 o)).drop 3 = [(BitVec.ofNat 32 o).extractLsb' (8 * 3) 8] from rfl]
    iintro #Hc #HP HW K
    iapply xd2_hL hcfg hrip hV (by omega) hn (by omega) $$ Hc HP HW
    iintro %f' %⟨hcfg', hrip', hV'⟩ HW
    iapply K $$ %f' %(BitVec.ofNat 64 (8 * (3 + 1))) %⟨hcfg', by rw [hrip']; rfl, hV'⟩ HW
  | succ k ih =>
    intro i s f hik hcfg hrip hV hl
    rw [xdp_le32_drop _ (by omega : i < 4)]
    iintro #Hc #HP HW K
    iapply xd2_hL hcfg hrip hV (by omega) hn (by omega) $$ Hc HP HW
    iintro %f' %⟨hcfg', hrip', hV'⟩ HW
    rw [if_neg (by omega)] at hrip'
    iapply ih (i + 1) _ f' (by omega) hcfg' hrip' hV' (by simp [xdpP]; omega) $$ Hc HP HW
    simp only [xdpP, List.append_assoc, List.singleton_append]
    iexact K

set_option maxHeartbeats 16000000 in
/-- From `0x40d492` (`xor %r15d,%r15d`): the `put32` loop. -/
theorem xd2_E {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o : Nat} {m : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d492#64) (hV : xd2V e Gr sp D (BitVec.ofNat 64 o) m (f .GPR))
    (hn : 28 ≤ n) (hl : s.buf.length + 19 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xd2KA E Φ e n Gr sp D (BitVec.ofNat 64 o) 0x40d3c7#64
        { s with buf := s.buf ++ Jit.le32 (BitVec.ofNat 32 o) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have hV' : xd2V e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 (8 * 0)) (f .GPR) := by
    obtain ⟨v4, v3, v5, v14, v15, v12, v13⟩ := hV
    exact ⟨by xreg; exact v4, by xreg; exact v3, by xreg; exact v5, by xreg; exact v14,
      by xreg; try decide, by xreg; exact v12, by xreg; exact v13⟩
  have L := xd2_L (e := e) (Φ := Φ) (E := E) (Gr := Gr) (sp := sp) (D := D) (o := o) hn 3 0 s f (by omega)
    hcfg hrip hV' (by omega)
  rw [List.drop_zero] at L
  iapply L $$ Hc HP HW K

end SafeJIT.X86.Sep
