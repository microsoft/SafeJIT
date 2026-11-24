import SafeJIT.X86.Jit.XG.NewArrayF
import SafeJIT.X86.Jit.XG.NewArrayD

/-! `gen_new_array` (`src/x86_64/jit.c`), part G: the dispatch on the `LEA` displacement. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers at `0x40da62`, after the `LEA` instruction is emitted. -/
def xnaW (c j a5 a12 : Addr) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = 0x40da62#64 ∧ (f .GPR)[4]! = c ∧ (f .GPR)[3]! = j ∧ (f .GPR)[5]! = a5 ∧
    (f .GPR)[12]! = a12

theorem xb_one (b : Bool) : BitVec.ofBool b = 1#1 ↔ b = true := by cases b <;> decide
theorem xna_jbe {x : Nat} (hx : x < 2 ^ 32) :
    (BitVec.ofBool ((BitVec.ofNat 32 x).usubOverflow 255#32) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 x - 255#32 == 0) = 1#1) ↔ x ≤ 255 := by
  simp only [xb_one, BitVec.usubOverflow, decide_eq_true_eq, beq_iff_eq]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  constructor
  · rintro (h | h)
    · omega
    · have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
  · intro h
    by_cases h' : x = 255
    · right; subst h'; decide
    · left; omega

/-- The `ModRM` byte and displacement of `lea off(%rsp),%rdi`, `off = 8 * q`. -/
def xnaLea (q : Nat) : List Byte :=
  if q = 0 then [0x3b#8] else if 8 * q < 128 then [0x7b#8, BitVec.ofNat 8 (8 * q)]
  else 0xbb#8 :: Jit.le32 (BitVec.ofNat 32 (8 * q))

variable [G : EngineGS] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

abbrev xnaWK (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (m : Nat) (c a5 a12 : Addr) (s : Jit.JS) : IP :=
  iprop(∀ f', ⌜xnaW c e.j a5 a12 f'⌝ -∗ xgW e m c s -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 16000000 in
/-- The shared grow path from `0x40dbba` (the full buffer's capacity in `eax`). -/
theorem xna_eG {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {G0 : Vector (BitVec 64) 16} {y : Byte} {t : Nat} {rip : BitVec 64} (hT : xnaT t = rip)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dbba#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h7 : (f .GPR)[7]! = b) (hx0 : gpr32 f 0 = BitVec.ofNat 32 s.buf.length)
    (hy : G0[15]!.setWidth 8 = y) (ht : G0[14]! = BitVec.ofNat 64 t) (ht2 : t ≤ 2)
    (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ gbuf b s.buf.length s.buf -∗
      xq6Cl e m c s -∗ xq6K e Φ E m c G0 rip { s with buf := s.buf ++ [y] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hT
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  generalize hG : f .GPR = Gi at *
  have hx0g : Gi[0]!.setWidth 32 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hG] at hx0; exact hx0
  -- test %eax,%eax; je
  xstep Hc
  rw [hx0] at hzf
  xstep Hc
  rw [xq6_zf0 (by omega)] at hrip
  by_cases hz : s.buf.length = 0
  · rw [if_pos hz] at hrip
    rw [if_pos (by decide)] at hrip
    -- mov $0x1000,%esi; mov $0x1000,%eax; jmp
    xstep Hc
    xstep Hc
    xstep Hc
    iapply xna_gG (e := e) (m := m) (s := s) (b := b) (nc := 4096) (G0 := G0)
      hcfg hrip (by xreg; exact h4) (by xq6_ck) h3 (by xreg; exact h7)
      (by simp only [gpr32]; xreg; rfl) (by xreg) hy ht ht2 (by omega) (by omega) hl
      $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · rw [if_neg hz] at hrip
    rw [if_neg (by decide)] at hrip
    have hx0' : gpr32 f 0 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hgpr]; exact hx0g
    -- add %eax,%eax; movslq %eax,%rsi
    xstep Hc
    rw [hx0'] at hgpr
    have hdbl : gpr32 f 0 = BitVec.ofNat 32 (2 * s.buf.length) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    xstep Hc
    rw [hdbl] at hgpr
    iapply xna_gG (e := e) (m := m) (s := s) (b := b) (nc := 2 * s.buf.length) (G0 := G0)
      hcfg hrip (by xreg; exact h4) (by xq6_ck) h3 (by xreg; exact h7)
      (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
      (by xreg; exact cs_sext_ofNat (by omega)) hy ht ht2 (by omega) (by omega) hl
      $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- After the `disp8` `ModRM` byte: emit the displacement (`r13b`). -/
theorem xna_t1 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c a5 a12 : Addr} {G0 : Vector (BitVec 64) 16} {y : Byte} (hm : 19 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40db12#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h5 : G0[5]! = a5) (h12 : G0[12]! = a12)
    (hy : G0[13]!.setWidth 8 = y) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ xgW e m c s -∗
      xnaWK e Φ E m c a5 a12 { s with buf := s.buf ++ [y] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  iapply xna_s5 (s := s) hm hcfg hrip h4 hk h3 hy hl $$ Hc HP HW
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ HW
  iapply K $$ %f' %⟨hcfg', hrip', h4', by rw [hk' 3 (by decide), h3], by rw [hk' 5 (by decide), h5],
    by rw [hk' 12 (by decide), h12]⟩ HW

set_option maxHeartbeats 16000000 in
/-- After the `disp32` `ModRM` byte: the `put32` loop (`r13d`), then `jmp 0x40da62`. -/
theorem xna_t2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c a5 a12 : Addr} {G0 : Vector (BitVec 64) 16} {v : BitVec 32} (hm : 19 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dac5#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h5 : G0[5]! = a5) (h12 : G0[12]! = a12)
    (hv : G0[13]! = v.setWidth 64) (hl : s.buf.length + 4 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ xgW e m c s -∗
      xnaWK e Φ E m c a5 a12 { s with buf := s.buf ++ Jit.le32 v } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG : f .GPR = Gi at *
  -- xor %r14d,%r14d
  xstep Hc
  iapply xna_loop (e := e) (v := v) (a5 := a5) (a12 := a12) hm 4 0 s f (by omega)
    ⟨hcfg, by rw [hrip]; rfl, by xreg; exact h4, by xreg; rw [hk 3 (by decide), h3],
      by xreg; rw [hk 5 (by decide), h5], by xreg; rw [hk 12 (by decide), h12], by xreg,
      by xreg; rw [hk 13 (by decide), hv]⟩ hl $$ Hc HP HW
  iintro %f' %⟨hcfg', hrip', h4', h3', h5', h12', -⟩ HW
  rw [xnaBs_zero]
  rw [if_neg (by omega)] at hrip'
  clear hgpr hcfg hrip
  generalize hG' : f' .GPR = G1 at *
  -- jmp 0x40da62
  xstep Hc
  iapply K $$ %f' %⟨hcfg, hrip, by rw [hgpr]; exact h4', by rw [hgpr]; exact h3',
    by rw [hgpr]; exact h5', by rw [hgpr]; exact h12'⟩ HW

theorem xna_KW {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {s : Jit.JS} {c a5 a12 : Addr}
    {G0 : Vector (BitVec 64) 16} (h3 : G0[3]! = e.j) (h5 : G0[5]! = a5) (h12 : G0[12]! = a12) :
    xnaWK e Φ E m c a5 a12 s ⊢ xq6K e Φ E m c G0 0x40da62#64 s := by
  iintro K %f' %⟨hcfg', hrip', h4', hk'⟩ HW
  iapply K $$ %f' %⟨hcfg', hrip', h4', by rw [hk' 3 (by decide), h3], by rw [hk' 5 (by decide), h5],
    by rw [hk' 12 (by decide), h12]⟩ HW

set_option maxHeartbeats 16000000 in
/-- From `0x40da4c` (`off = 0`). -/
theorem xna_L3z {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {cap q : Nat} {G0 : Vector (BitVec 64) 16} (hm : 19 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40da4c#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length) (hx0 : gpr32 f 0 = BitVec.ofNat 32 cap)
    (h14 : G0[14]! = 0#64)
    (hle : s.buf.length ≤ cap) (hc1 : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 5 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xq6Cl e m c s -∗ xnaWK e Φ E m c G0[5]! G0[12]! { s with buf := s.buf ++ [0x3b#8] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, h2]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  generalize hG : f .GPR = Gi at *
  have hx0g : Gi[0]!.setWidth 32 = BitVec.ofNat 32 cap := by simp only [gpr32, hG] at hx0; exact hx0
  -- cmp %eax,%edx; je
  xstep Hc
  rw [hx2, hx0] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = c := by rw [hgpr]; exact h4
  have hkk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by rw [hgpr]; exact hk
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by rw [hgpr]; exact h2
  have hx0k : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 cap := by rw [hgpr]; exact hx0g
  
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  clear hk
  have hk := hkk
  clear hkk
  have h3' : G1[3]! = e.j := by rw [hk 3 (by decide), h3]
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    -- mov 0x8(%rbx),%rdi; mov $0x3b,%r15d
    rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (first | rw [h3'] | (xreg; rw [h3']))
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    xstep Hc
    ihave K := xna_KW (m := m) (s := { s with buf := s.buf ++ [0x3b#8] }) (G0 := f .GPR)
      (by xreg <;> (exact h3')) (by xreg <;> (exact hk 5 (by decide))) (by xreg <;> (exact hk 12 (by decide))) $$ K
    iapply xna_eG (e := e) (m := m) (s := s) (b := b) (G0 := f .GPR) (t := 0) (y := 0x3b#8) (rip := 0x40da62#64) rfl
      hcfg hrip (by xreg <;> (exact hk4)) (fun _ _ => rfl) (by xreg <;> (exact h3')) (by xreg)
      (by simp only [gpr32]; xreg; exact hx0k) (by xreg <;> (rfl))
      (by xreg <;> (rw [hk 14 (by decide), h14])) (by omega) (by omega)
      $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · rw [if_neg (by rw [xq6_zfne (by omega) (by omega) hc]; decide)] at hrip
    -- mov 0x8(%rbx),%rax
    rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (first | rw [h3'] | (xreg; rw [h3']))
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave K := xna_KW (m := m) (s := { s with buf := s.buf ++ [0x3b#8] }) (G0 := G0) h3 rfl rfl $$ K
    iapply xna_st3 (e := e) (m := m) (s := s) (b := b) (cap := cap) (G0 := G0)
      hcfg hrip (by xreg <;> (exact hk4)) (by xq6_ck) h3 (by xreg) (by xreg <;> (exact hk2))
      (by omega) hc1 (by omega) $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- From `0x40db00` (`0 < off < 128`). -/
theorem xna_L3a {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {cap q : Nat} {G0 : Vector (BitVec 64) 16} (hm : 19 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40db00#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length) (hx0 : gpr32 f 0 = BitVec.ofNat 32 cap)
    (h7 : (f .GPR)[7]! = b) (h13 : G0[13]! = BitVec.ofNat 64 (8 * q)) (hq : 8 * q < 128)
    (hle : s.buf.length ≤ cap) (hc1 : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 5 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xq6Cl e m c s -∗ xnaWK e Φ E m c G0[5]! G0[12]! { s with buf := s.buf ++ [0x7b#8, BitVec.ofNat 8 (8 * q)] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, h2]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  generalize hG : f .GPR = Gi at *
  have hx0g : Gi[0]!.setWidth 32 = BitVec.ofNat 32 cap := by simp only [gpr32, hG] at hx0; exact hx0
  -- cmp %eax,%edx; je
  xstep Hc
  rw [hx2, hx0] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = c := by rw [hgpr]; exact h4
  have hkk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by rw [hgpr]; exact hk
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by rw [hgpr]; exact h2
  have hx0k : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 cap := by rw [hgpr]; exact hx0g
  have hk7 : (f .GPR)[7]! = b := by rw [hgpr]; exact h7
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  clear hk
  have hk := hkk
  clear hkk
  have h3' : G1[3]! = e.j := by rw [hk 3 (by decide), h3]
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    -- mov $0x7b,%r15d; mov $0x1,%r14d; jmp
    xstep Hc
    xstep Hc
    xstep Hc
    have hb : { s with buf := s.buf ++ [0x7b#8, BitVec.ofNat 8 (8 * q)] } =
        { { s with buf := s.buf ++ [0x7b#8] } with
          buf := { s with buf := s.buf ++ [0x7b#8] }.buf ++ [BitVec.ofNat 8 (8 * q)] } := by
      simp
    rw [hb]
    iapply xna_eG (e := e) (m := m) (s := s) (b := b) (G0 := f .GPR) (t := 1) (y := 0x7b#8) (rip := 0x40db12#64) rfl
      hcfg hrip (by xreg <;> (exact hk4)) (fun _ _ => rfl) (by xreg <;> (exact h3')) (by xreg <;> (exact hk7))
      (by simp only [gpr32]; xreg; exact hx0k) (by xreg <;> (rfl))
      (by xreg) (by omega) (by omega)
      $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl
    iintro %f' %⟨hcfg', hrip', h4', hk'⟩ HW
    iapply xna_t1 (y := BitVec.ofNat 8 (8 * q)) (a5 := G0[5]!) (a12 := G0[12]!) (G0 := f .GPR) (s := { s with buf := s.buf ++ [0x7b#8] }) hm hcfg' hrip' h4' hk'
      (by xreg <;> (exact h3')) (by xreg <;> (exact hk 5 (by decide))) (by xreg <;> (exact hk 12 (by decide)))
      (by xreg <;> (rw [hk 13 (by decide), h13]; apply BitVec.eq_of_toNat_eq; simp <;> omega)) (by simp <;> omega)
      $$ Hc HP HW K
  · rw [if_neg (by rw [xq6_zfne (by omega) (by omega) hc]; decide)] at hrip
    have hb : { s with buf := s.buf ++ [0x7b#8, BitVec.ofNat 8 (8 * q)] } =
        { { s with buf := s.buf ++ [0x7b#8] } with
          buf := { s with buf := s.buf ++ [0x7b#8] }.buf ++ [BitVec.ofNat 8 (8 * q)] } := by
      simp
    rw [hb]
    iapply xna_st4 (e := e) (m := m) (s := s) (b := b) (cap := cap) (G0 := G0)
      hcfg hrip (by rw [hG1]; exact hk4) (by rw [hG1]; exact hk) h3 (by rw [hG1]; exact hk7)
      (by rw [hG1]; exact hk2) (by omega) hc1 (by omega) $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl
    iintro %f' %⟨hcfg', hrip', h4', hk'⟩ HW
    iapply xna_t1 (y := BitVec.ofNat 8 (8 * q)) (G0 := G0) (s := { s with buf := s.buf ++ [0x7b#8] }) hm hcfg' hrip' h4' hk' h3 rfl rfl
      (by rw [h13]; apply BitVec.eq_of_toNat_eq; simp <;> omega) (by simp <;> omega)
      $$ Hc HP HW K

set_option maxHeartbeats 16000000 in
/-- From `0x40dab3` (`off ≥ 128`). -/
theorem xna_L3b {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {cap q : Nat} {G0 : Vector (BitVec 64) 16} (hm : 19 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dab3#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length) (hx0 : gpr32 f 0 = BitVec.ofNat 32 cap)
    (h7 : (f .GPR)[7]! = b) (h13 : G0[13]! = BitVec.ofNat 64 (8 * q)) (hq : 8 * q < 2 ^ 31)
    (hle : s.buf.length ≤ cap) (hc1 : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 5 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xq6Cl e m c s -∗ xnaWK e Φ E m c G0[5]! G0[12]! { s with buf := s.buf ++ 0xbb#8 :: Jit.le32 (BitVec.ofNat 32 (8 * q)) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, h2]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  generalize hG : f .GPR = Gi at *
  have hx0g : Gi[0]!.setWidth 32 = BitVec.ofNat 32 cap := by simp only [gpr32, hG] at hx0; exact hx0
  -- cmp %eax,%edx; je
  xstep Hc
  rw [hx2, hx0] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = c := by rw [hgpr]; exact h4
  have hkk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by rw [hgpr]; exact hk
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by rw [hgpr]; exact h2
  have hx0k : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 cap := by rw [hgpr]; exact hx0g
  have hk7 : (f .GPR)[7]! = b := by rw [hgpr]; exact h7
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  clear hk
  have hk := hkk
  clear hkk
  have h3' : G1[3]! = e.j := by rw [hk 3 (by decide), h3]
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    -- mov $0xffffffbb,%r15d; mov $0x2,%r14d; jmp
    xstep Hc
    xstep Hc
    xstep Hc
    have hb : { s with buf := s.buf ++ 0xbb#8 :: Jit.le32 (BitVec.ofNat 32 (8 * q)) } =
        { { s with buf := s.buf ++ [0xbb#8] } with
          buf := { s with buf := s.buf ++ [0xbb#8] }.buf ++ Jit.le32 (BitVec.ofNat 32 (8 * q)) } := by
      simp
    rw [hb]
    iapply xna_eG (e := e) (m := m) (s := s) (b := b) (G0 := f .GPR) (t := 2) (y := 0xbb#8) (rip := 0x40dac5#64) rfl
      hcfg hrip (by xreg <;> (exact hk4)) (fun _ _ => rfl) (by xreg <;> (exact h3')) (by xreg <;> (exact hk7))
      (by simp only [gpr32]; xreg; exact hx0k) (by xreg <;> (rfl))
      (by xreg) (by omega) (by omega)
      $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl
    iintro %f' %⟨hcfg', hrip', h4', hk'⟩ HW
    iapply xna_t2 (v := BitVec.ofNat 32 (8 * q)) (a5 := G0[5]!) (a12 := G0[12]!) (G0 := f .GPR) (s := { s with buf := s.buf ++ [0xbb#8] }) hm hcfg' hrip' h4' hk'
      (by xreg <;> (exact h3')) (by xreg <;> (exact hk 5 (by decide))) (by xreg <;> (exact hk 12 (by decide)))
      (by xreg <;> (rw [hk 13 (by decide), h13]; apply BitVec.eq_of_toNat_eq; simp <;> omega)) (by simp <;> omega)
      $$ Hc HP HW K
  · rw [if_neg (by rw [xq6_zfne (by omega) (by omega) hc]; decide)] at hrip
    have hb : { s with buf := s.buf ++ 0xbb#8 :: Jit.le32 (BitVec.ofNat 32 (8 * q)) } =
        { { s with buf := s.buf ++ [0xbb#8] } with
          buf := { s with buf := s.buf ++ [0xbb#8] }.buf ++ Jit.le32 (BitVec.ofNat 32 (8 * q)) } := by
      simp
    rw [hb]
    iapply xna_st6 (e := e) (m := m) (s := s) (b := b) (cap := cap) (G0 := G0)
      hcfg hrip (by rw [hG1]; exact hk4) (by rw [hG1]; exact hk) h3 (by rw [hG1]; exact hk7)
      (by rw [hG1]; exact hk2) (by omega) hc1 (by omega) $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl
    iintro %f' %⟨hcfg', hrip', h4', hk'⟩ HW
    iapply xna_t2 (v := BitVec.ofNat 32 (8 * q)) (G0 := G0) (s := { s with buf := s.buf ++ [0xbb#8] }) hm hcfg' hrip' h4' hk' h3 rfl rfl
      (by rw [h13]; apply BitVec.eq_of_toNat_eq; simp <;> omega) (by simp <;> omega)
      $$ Hc HP HW K

set_option maxHeartbeats 16000000 in
/-- From `0x40da40`: emit the `ModRM` byte and the displacement of the `LEA`. -/
theorem xna_L3 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} {q : Nat} (hm : 19 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40da40#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h14 : G0[14]! = BitVec.ofNat 64 q) (h13 : G0[13]! = BitVec.ofNat 64 (8 * q)) (hq : 8 * q + 128 < 2 ^ 31)
    (hl : s.buf.length + 5 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ xgW e m c s -∗
      xnaWK e Φ E m c G0[5]! G0[12]! { s with buf := s.buf ++ xnaLea q } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := xq6p_open (n := m) hm $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xq6p_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xq6p_gbuf_len $$ Bc
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try pside
  -- mov 0x14(%rbx),%eax
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try pside
  have hr14 : gpr32 f 14 = BitVec.ofNat 32 q := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk 14 (by decide), h14]; apply BitVec.eq_of_toNat_eq; simp
  -- test %r14d,%r14d; jne
  xstep Hc
  rw [hr14] at hzf
  xstep Hc
  rw [xq6_zf0 (by omega)] at hrip
  have hk4 : (f .GPR)[4]! = c := by xreg; exact h4
  have hkk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by xreg; exact cs_sext_ofNat (by omega)
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 cap := by
    simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp
  by_cases hq0 : q = 0
  · rw [if_pos hq0, if_neg (by decide)] at hrip
    ihave Hlen := ptsN_of_bytes $$ Hlen
    ihave Hcap := ptsN_of_bytes $$ Hcap
    rw [show xnaLea q = [0x3b#8] by simp [xnaLea, hq0]]
    iapply xna_L3z (e := e) (m := m) (s := s) (b := b) (cap := cap) (q := q) (G0 := G0) hm hcfg hrip hk4 hkk h3
      hk2 hx0 (by rw [h14, hq0] <;> rfl) (by omega) hc1 (by omega) $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  rw [if_neg hq0, if_pos (by decide)] at hrip
  have hr13 : Gi[13]! = BitVec.ofNat 64 (8 * q) := by rw [hk 13 (by decide), h13]
  clear hk4 hkk hk2 hx0
  -- lea 0x80(%r13),%ecx
  xstep Hc
  rw [hr13] at hgpr
  have hx1 : gpr32 f 1 = BitVec.ofNat 32 (8 * q + 128) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  -- mov 0x8(%rbx),%rdi
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try mside
  have hx1' : gpr32 f 1 = BitVec.ofNat 32 (8 * q + 128) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  -- cmp $0xff,%ecx; jbe
  xstep Hc
  rw [hx1'] at hzf hcf
  have hk4 : (f .GPR)[4]! = c := by xreg; exact h4
  have hkk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by xreg; exact cs_sext_ofNat (by omega)
  have hk7 : (f .GPR)[7]! = b := by xreg
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 cap := by
    simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  have hx0' : gpr32 f 0 = BitVec.ofNat 32 cap := by simp only [gpr32, hgpr]; simp only [gpr32, hG1] at hx0; exact hx0
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hpb := ptsN_of_bytes $$ Hpb
  by_cases ha : 8 * q < 128
  · rw [if_pos ((xna_jbe (by omega)).2 (by omega))] at hrip
    rw [show xnaLea q = [0x7b#8, BitVec.ofNat 8 (8 * q)] by simp [xnaLea, hq0, ha]]
    iapply xna_L3a (e := e) (m := m) (s := s) (b := b) (cap := cap) (q := q) (G0 := G0) hm hcfg hrip
      (by rw [hgpr]; exact hk4) (by rw [hgpr]; exact hkk) h3 (by rw [hgpr]; exact hk2) hx0'
      (by rw [hgpr]; exact hk7) h13 ha (by omega) hc1 (by omega) $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · rw [if_neg (fun h => by have := (xna_jbe (by omega)).1 h; omega)] at hrip
    rw [show xnaLea q = 0xbb#8 :: Jit.le32 (BitVec.ofNat 32 (8 * q)) by simp [xnaLea, hq0, ha]]
    iapply xna_L3b (e := e) (m := m) (s := s) (b := b) (cap := cap) (q := q) (G0 := G0) hm hcfg hrip
      (by rw [hgpr]; exact hk4) (by rw [hgpr]; exact hkk) h3 (by rw [hgpr]; exact hk2) hx0'
      (by rw [hgpr]; exact hk7) h13 (by omega) (by omega) hc1 (by omega) $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K

end SafeJIT.X86.Sep
