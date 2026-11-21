import SafeJITX86.Jit.XG.GetLocalC

/-! `gen_get_local` (`src/x86_64/jit.c`), part D: the `put32` loop of the `disp32` displacement. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option maxHeartbeats 16000000 in
/-- The loop's fast path from `0x40daf2` (`rdi` the buffer, `rdx` its length, `r14b` the byte,
`r13 = 8 i`): `buf[len++] = r14b`, `r13 += 8`, and loop while `r13 ≠ 32`. -/
theorem xgl_tL {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v : BitVec 64} {b : Addr} {cap i : Nat}
    {v : Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40daf2#64)
    (hV : xglV e Gr sp D r12v (BitVec.ofNat 64 (8 * i)) (f .GPR)) (hi : i < 4)
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (h14 : (f .GPR)[15]!.setWidth 8 = v)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ slots (sp - 208) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xglCl e n sp s -∗
      xglK E Φ e n Gr sp D r12v (BitVec.ofNat 64 (8 * (i + 1)))
        (if i = 3 then 0x40da7a#64 else 0x40dad8#64) (xglP s v) -∗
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
  -- add $0x8,%r13d
  have e13 : gpr32 f 14 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hV.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [e13] at hgpr
  have h13 : BitVec.setWidth 64 (BitVec.ofNat 32 (8 * i) + 8#32) = BitVec.ofNat 64 (8 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [h13] at hgpr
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
  -- mov %r14b,(%rdi,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 v)
  all_goals try (first | rw [h7, h2] | (xreg; rw [h7, h2]))
  all_goals try (first | rw [h14] | (xreg; rw [h14]))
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
  have hV' : xglV e Gr sp D r12v (BitVec.ofNat 64 (8 * (i + 1))) (f .GPR) := by
    obtain ⟨_v4, _v3, _v5, _v12, _v13, _v15⟩ := hV
    exact ⟨by xreg; exact _v4, by xreg; exact _v3, by xreg; exact _v5, by xreg; exact _v12,
      by xreg, by xreg; exact _v15⟩
  have e13' : gpr32 f 14 = BitVec.ofNat 32 (8 * (i + 1)) := by
    unfold gpr32; rw [hV'.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  -- cmp $0x20,%r13d; jne
  xstep Hc
  rw [e13'] at hzf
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

theorem xgl_byte (x : BitVec 32) (i : Nat) (hi : i < 4) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (x >>> (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 (8 * i))) &&& 31#8)))
      = x.extractLsb' (8 * i) 8 := by
  have hs : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 (8 * i))) &&& 31#8 = BitVec.ofNat 8 (8 * i) := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt (show 8 * i < 2 ^ 8 by omega)]
  rw [Nat.mod_eq_of_lt (show x.toNat < 18446744073709551616 by have := x.isLt; omega)]

set_option maxHeartbeats 16000000 in
/-- One iteration of the loop from its head `0x40dad8` (`r13 = 8 i`, `r12 = o`): put byte `i` of
`o`. -/
theorem xgl_hL {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o i : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dad8#64)
    (hV : xglV e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 (8 * i)) (f .GPR)) (hi : i < 4)
    (hn : 26 ≤ n) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xglK E Φ e n Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 (8 * (i + 1)))
        (if i = 3 then 0x40da7a#64 else 0x40dad8#64) (xglP s ((BitVec.ofNat 32 o).extractLsb' (8 * i) 8)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  ihave ⟨Hs, Hos, HB, Cl⟩ := w7_open (c := sp - 56) (by omega) $$ HW
  rw [show sp - 56 - 152 = sp - 208 by bv_omega]
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := w7_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := w7_gbuf_len $$ Bc
  -- mov %r12d,%r14d; mov %r13d,%ecx
  have e12 : gpr32 f 13 = BitVec.ofNat 32 o := by
    simp only [gpr32, hG]; rw [hV.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [e12] at hgpr
  have e13 : gpr32 f 14 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hV.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [e13] at hgpr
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
  -- shr %cl,%r14d
  have e14 : gpr32 f 15 = BitVec.ofNat 32 o := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [e14] at hgpr
  have h14 : (f .GPR)[15]!.setWidth 8 = (BitVec.ofNat 32 o).extractLsb' (8 * i) 8 := by
    xreg; exact xgl_byte _ i hi
  have hV' : xglV e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 (8 * i)) (f .GPR) := by xglv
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
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    iapply xgl_gr (e := e) (s := s) (Gr := Gr) (sp := sp) (b := b) (w14 := G1[15]!)
      (Or.inr ⟨rfl, rfl⟩) hcfg hrip (by rw [hgpr]; exact hV') hx2' (by rw [hgpr]; exact hk7)
      (by rw [hgpr]) hl
      $$ Hc HP Hs Hos Hpb Hlen Hcap Bc [Cl K]
    iintro %f' %b' %nc %⟨hcfg', hrip', hV2, h14', h7', h2', hlt, hcap⟩ Hs Hos Hpb Hlen Hcap Bc
    iapply xgl_tL (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b') (cap := nc)
      hcfg' hrip' hV2 hi h7' h2' (by rw [h14']; exact h14) hlt hcap hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    iapply xgl_tL (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap)
      hcfg hrip (by rw [hgpr]; exact hV') hi (by rw [hgpr]; exact hk7) (by rw [hgpr]; exact hk2)
      (by rw [hgpr]; exact h14) (by omega) hc1 hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

theorem xgl_le32_drop (x : BitVec 32) {i : Nat} (hi : i < 4) :
    (Jit.le32 x).drop i = x.extractLsb' (8 * i) 8 :: (Jit.le32 x).drop (i + 1) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- The loop from its head `0x40dad8` with `r13 = 8 i`: put bytes `i, …, 3` of `o`. -/
theorem xgl_L {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o : Nat} (hn : 26 ≤ n) :
    ∀ k i (s : Jit.JS) (f : Regs), i + k + 1 = 4 → Cfg f → f .RIP = 0x40dad8#64 →
      xglV e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 (8 * i)) (f .GPR) →
      s.buf.length + 16 + k < 2 ^ 29 →
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xglKA E Φ e n Gr sp D (BitVec.ofNat 64 o) 0x40da7a#64
        { s with buf := s.buf ++ (Jit.le32 (BitVec.ofNat 32 o)).drop i } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i s f hik hcfg hrip hV hl
    obtain rfl : i = 3 := by omega
    rw [show (Jit.le32 (BitVec.ofNat 32 o)).drop 3 = [(BitVec.ofNat 32 o).extractLsb' (8 * 3) 8] from rfl]
    iintro #Hc #HP HW K
    iapply xgl_hL hcfg hrip hV (by omega) hn (by omega) $$ Hc HP HW
    iintro %f' %⟨hcfg', hrip', hV'⟩ HW
    iapply K $$ %f' %(BitVec.ofNat 64 (8 * (3 + 1))) %⟨hcfg', by rw [hrip']; rfl, hV'⟩ HW
  | succ k ih =>
    intro i s f hik hcfg hrip hV hl
    rw [xgl_le32_drop _ (by omega : i < 4)]
    iintro #Hc #HP HW K
    iapply xgl_hL hcfg hrip hV (by omega) hn (by omega) $$ Hc HP HW
    iintro %f' %⟨hcfg', hrip', hV'⟩ HW
    rw [if_neg (by omega)] at hrip'
    iapply ih (i + 1) _ f' (by omega) hcfg' hrip' hV' (by simp [xglP]; omega) $$ Hc HP HW
    simp only [xglP, List.append_assoc, List.singleton_append]
    iexact K

end SafeJIT.X86.Sep
