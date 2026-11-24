import SafeJIT.X86.Jit.XG.SetLocalA
import SafeJIT.X86.BridgeVsl

/-! `gen_set_local`: one iteration of the `convLocal` loop. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers `gen_set_local` keeps (after its prologue). -/
def vslSlR (e : XGEnv) (sp : Addr) (l D : Nat) (G : Vector (BitVec 64) 16) : Prop :=
  G[4]! = sp - 72 ∧ G[13]! = e.j ∧ G[3]! = BitVec.ofNat 64 l ∧ G[12]! = BitVec.ofNat 64 l ∧
    G[5]! = BitVec.ofNat 64 (D + 1) ∧ G[14]! = BitVec.ofNat 64 D

theorem vsl_le32 {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ a ≤ b := by
  have key : ∀ x y : BitVec 32, x < 0x80000000#32 → y < 0x80000000#32 →
      ((BitVec.ofBool (x - y == 0) = 1#1 ∨ BitVec.ofBool (x - y).msb ≠ BitVec.ofBool (x.ssubOverflow y)) ↔
        x ≤ y) := by
    intro x y; bv_decide
  rw [key _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.le_def]
  simp; omega

theorem vsl_eq8 {x : Nat} (hx : x < 4) :
    (BitVec.ofBool (BitVec.ofNat 8 x - 2#8 == 0) = 1#1) ↔ x = Jit.P_LOCAL := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> decide

theorem vsl_R_of {e : XGEnv} {sp : Addr} {l D : Nat} {G G' : Vector (BitVec 64) 16}
    (h : vslSlR e sp l D G) (h' : ∀ j, j ≠ 15 → G'[j]! = G[j]!) : vslSlR e sp l D G' := by
  obtain ⟨a, b, c, d, f, g⟩ := h
  exact ⟨by rw [h' 4 (by decide), a], by rw [h' 13 (by decide), b], by rw [h' 3 (by decide), c],
    by rw [h' 12 (by decide), d], by rw [h' 5 (by decide), f], by rw [h' 14 (by decide), g]⟩

theorem vsl_ne64 (x y : BitVec 64) : (BitVec.ofBool (x - y == 0) = 0#1) ↔ x ≠ y := by
  bv_decide

theorem vsl_inv_reg {i : Jit.JIn} {s : Jit.JS} (k : Nat) (h : XVInv i s) :
    XVInv i { s with pkind := s.pkind.set k Jit.P_REG } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, by simp [h3], h4, h5, h6, ?_, h8, ?_, h10⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h7 x hx
    · decide
  · intro j hj
    simp only [vsl_getD_set] at hj
    split at hj
    · exact absurd hj (by decide)
    · exact h9 j hj

theorem vsl_cltd0 {d : Nat} (hd : d < 2 ^ 31) :
    (((BitVec.ofNat 32 d).extractLsb' 31 1).signExtend 32).setWidth 64 = 0#64 := by
  have key : ∀ x : BitVec 32, x < 0x80000000#32 → ((x.extractLsb' 31 1).signExtend 32).setWidth 64 = 0#64 := by
    intro x; bv_decide
  exact key _ (by rw [BitVec.lt_def]; simp; omega)

theorem vsl_gt32 {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb =
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ b < a := by
  have key : ∀ x y : BitVec 32, x < 0x80000000#32 → y < 0x80000000#32 →
      ((BitVec.ofBool (x - y == 0) = 0#1 ∧ BitVec.ofBool (x - y).msb = BitVec.ofBool (x.ssubOverflow y)) ↔
        y < x) := by
    intro x y; bv_decide
  rw [key _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.lt_def]
  simp; omega

theorem vsl_add32 (a b : Nat) : BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp

variable [G : EngineGS]

set_option hygiene false in
/-- `vslSlR` survives a step that writes none of its registers. -/
local macro "vsl_keep" : tactic => `(tactic|
  (rw [hgpr]; simp (disch := decide) only [vslSlR, vector_set!_getElem!_ne]; exact hR))


set_option maxHeartbeats 4000000 in
/-- The end of an iteration that converts nothing (`0x40ecb4`). -/
theorem vsl_cl_skip {E : CoPset} {Φ : Byte → IP} {f : Regs} {c i : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ecb4#64) (h15 : gpr32 f 15 = BitVec.ofNat 32 i)
    (h1 : gpr32 f 1 = BitVec.ofNat 32 c) (hic : i < c) (hc4 : c ≤ 4) :
    ⊢ codeAt 0x40ec60#64 vslSlCode -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if i + 1 < c then 0x40ecbd#64 else 0x40ed20#64) ∧
          (∀ j, j ≠ 15 → (f' .GPR)[j]! = (f .GPR)[j]!) ∧ gpr32 f' 15 = BitVec.ofNat 32 (i + 1)⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  rw [h15, vsl_add32] at hgpr
  have a1 : gpr32 f 1 = BitVec.ofNat 32 c := by simp only [gpr32]; xreg; rw [← hG]; exact h1
  have a15 : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; xreg; simp
  xstep Hc
  rw [a1, a15] at hzf hsf hof
  xstep Hc
  have hr : f .RIP = (if i + 1 < c then 0x40ecbd#64 else 0x40ed20#64) := by
    rw [hrip]; simp only [vsl_le32 (show c < 2 ^ 31 by omega) (show i + 1 < 2 ^ 31 by omega)]
    by_cases h : c ≤ i + 1
    · simp [h, show ¬ (i + 1 < c) by omega]
    · simp [h, show i + 1 < c by omega]
  have b15 : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by
    simp only [gpr32]; rw [hgpr]; simp
  iapply K $$ %f %⟨hcfg, hr, fun j hj => by rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne], b15⟩

variable [SafeJIT.Holds load_local_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- One iteration of the `convLocal` loop, from its head `0x40eca0`. -/
theorem vsl_cl_it {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {l D pb c i : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40eca0#64) (hR : vslSlR e sp l D (f .GPR))
    (h0 : gpr32 f 0 = BitVec.ofNat 32 pb) (h15 : gpr32 f 15 = BitVec.ofNat 32 i)
    (h1 : gpr32 f 1 = BitVec.ofNat 32 c)
    (hpb : s.pb = pb) (hic : i < c) (hc4 : c ≤ 4) (hpc : pb + c ≤ D) (hD : D < e.fi.fc.maxStack)
    (hl16 : l < 2 ^ 16) (hm : 40 ≤ m) (hal : (sp - 72 - 8).toNat % 16 = 8) (h8 : 8 ≤ (sp - 72).toNat)
    (hb : s.buf.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40ec60#64 vslSlCode -∗ gP e Φ -∗ xgW e (m + 1) (sp - 72) s -∗ slots (sp - 72) 2 -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if i + 1 < c then 0x40ecbd#64 else 0x40ed20#64) ∧
          vslSlR e sp l D (f' .GPR) ∧ gpr32 f' 15 = BitVec.ofNat 32 (i + 1) ∧
          gpr32 f' 1 = BitVec.ofNat 32 c⌝ -∗
        xgW e (m + 1) (sp - 72) (vslClStep e.i l s (pb + i)) -∗ slots (sp - 72) 2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hs K
  have hms := e.hms
  have hfc := e.hfc
  have hD31 : D < 2 ^ 30 := by omega
  generalize hG : f .GPR = G0 at *
  -- add %r15d,%eax
  xstep Hc
  rw [h0, h15, vsl_add32] at hgpr
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have a0 : gpr32 f 0 = BitVec.ofNat 32 (pb + i) := by simp only [gpr32]; xreg; simp
  have a1 : gpr32 f 1 = BitVec.ofNat 32 c := by simp only [gpr32]; xreg; rw [← hG]; exact h1
  have a15 : gpr32 f 15 = BitVec.ofNat 32 i := by simp only [gpr32]; xreg; rw [← hG]; exact h15
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%htl, HV, KV⟩ := xgW_virt $$ HW
  unfold xjVirt
  ihave ⟨%pk, %pa, %hvi, Vv, Vpb, Ppk, Mk, Ppa, Ma, Vspb, Vspk, Vspa⟩ := HV
  have hvi' := hvi
  obtain ⟨hv1, hv2, hv3, hv4, -, -, hv7, -, hv9, -⟩ := hvi'
  have hk : pb + i < s.pkind.length := by rw [hv3, hfc]; omega
  have hka : pb + i < s.parg.length := by rw [hv4, hfc]; omega
  -- mov 0x180(%r13),%rdx
  rw [ptsN_eq_bytes 8 (e.j + 384#64) pk]
  xstep Hc with Ppk (v := pk)
  all_goals try (rw [hR.2.1])
  all_goals try pside
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have b2 : (f .GPR)[2]! = pk := by xreg
  have b0 : gpr32 f 0 = BitVec.ofNat 32 (pb + i) := by simp only [gpr32]; xreg; rw [← hG1]; exact a0
  have b1 : gpr32 f 1 = BitVec.ofNat 32 c := by simp only [gpr32]; xreg; rw [← hG1]; exact a1
  have b15 : gpr32 f 15 = BitVec.ofNat 32 i := by simp only [gpr32]; xreg; rw [← hG1]; exact a15
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  -- movslq %eax,%r8
  xstep Hc
  rw [b0, cs_sext_ofNat (by omega)] at hgpr
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have c2 : (f .GPR)[2]! = pk := by xreg; exact b2
  have c8 : (f .GPR)[8]! = BitVec.ofNat 64 (pb + i) := by xreg
  have c1 : gpr32 f 1 = BitVec.ofNat 32 c := by simp only [gpr32]; xreg; rw [← hG2]; exact b1
  have c0 : gpr32 f 0 = BitVec.ofNat 32 (pb + i) := by simp only [gpr32]; xreg; rw [← hG2]; exact b0
  have c15 : gpr32 f 15 = BitVec.ofNat 32 i := by simp only [gpr32]; xreg; rw [← hG2]; exact b15
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  -- cmpb $2,(%rdx,%r8,1)
  ihave ⟨Pk, Mk⟩ := xg_mset8 (k := pb + i) (by simp; omega) $$ Mk
  rw [ptsN_eq_bytes 1 (pk + BitVec.ofNat 64 (pb + i)) _]
  xstep Hc with Pk (v := ((s.pkind.map (BitVec.ofNat 8))[pb + i]'(by simp; omega) : BitVec (8 * 1)))
  all_goals try (rw [c2, c8])
  all_goals try pside
  xstep Hc
  have hpk4 : s.pkind[pb + i] < 4 := hv7 _ (List.getElem_mem _)
  simp only [List.getElem_map, vsl_eq8 hpk4] at hrip
  have d15 : gpr32 f 15 = BitVec.ofNat 32 (i + 0) := by simp only [gpr32]; rw [hgpr, ← hG3]; exact c15
  have d1 : gpr32 f 1 = BitVec.ofNat 32 c := by simp only [gpr32]; rw [hgpr, ← hG3]; exact c1
  have hR : vslSlR e sp l D (f .GPR) := by rw [hgpr]; exact hR
  have d8 : (f .GPR)[8]! = BitVec.ofNat 64 (pb + i) := by rw [hgpr]; exact c8
  have d0 : gpr32 f 0 = BitVec.ofNat 32 (pb + i) := by simp only [gpr32]; rw [hgpr, ← hG3]; exact c0
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Mk := Mk $$ Pk
  rw [List.set_getElem_self]
  by_cases hpl : ¬ s.pkind[pb + i] = Jit.P_LOCAL
  · rw [if_neg hpl] at hrip
    have hst : vslClStep e.i l s (pb + i) = s := by
      unfold vslClStep; rw [if_neg]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact fun h => hpl h.1
    rw [hst]
    ihave Ppk := ptsN_of_bytes $$ Ppk
    ihave HW := KV $$ %s.virt %s.pb %s.pkind %s.parg %s.spb %s.spk %s.spa [Vv Vpb Ppk Mk Ppa Ma Vspb Vspk Vspa]
    · iexists pk, pa
      isplitr
      · ipureintro; exact hvi
      iframe
    iapply (vsl_cl_skip hcfg hrip d15 d1 hic hc4) $$ Hc
    iintro %f' %⟨hc', hr', hk', h15'⟩
    iapply K $$ %f' %⟨hc', hr', vsl_R_of hR hk', h15', by simp only [gpr32]; rw [hk' 1 (by decide)]; exact d1⟩ HW Hs
  rw [if_pos (Decidable.of_not_not hpl)] at hrip
  have hpl := Decidable.of_not_not hpl
  clear hgpr
  generalize hG4 : f .GPR = G4 at *
  -- mov 0x188(%r13),%rdx
  rw [ptsN_eq_bytes 8 (e.j + 392#64) pa]
  xstep Hc with Ppa (v := pa)
  all_goals try (rw [hR.2.1])
  all_goals try pside
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have e2 : (f .GPR)[2]! = pa := by xreg
  have e8 : (f .GPR)[8]! = BitVec.ofNat 64 (pb + i) := by xreg; exact d8
  have e1 : gpr32 f 1 = BitVec.ofNat 32 c := by simp only [gpr32]; xreg; rw [← hG4]; exact d1
  have e15 : gpr32 f 15 = BitVec.ofNat 32 (i + 0) := by simp only [gpr32]; xreg; rw [← hG4]; exact d15
  have e0 : gpr32 f 0 = BitVec.ofNat 32 (pb + i) := by simp only [gpr32]; xreg; rw [← hG4]; exact d0
  clear hgpr
  generalize hG5 : f .GPR = G5 at *
  -- cmp %r12,(%rdx,%r8,8)
  ihave ⟨Pa, Ma⟩ := xgl_mset64 (vs := s.parg) (k := pb + i) hka $$ Ma
  rw [ptsN_eq_bytes 8 (pa + BitVec.ofNat 64 (8 * (pb + i))) _]
  have hadr : pa + BitVec.ofNat 64 (pb + i) <<< 3#2 = pa + BitVec.ofNat 64 (8 * (pb + i)) :=
    vsl_sh pa (pb + i) 3 (by decide)
  xstep Hc with Pa (v := s.parg[pb + i])
  all_goals try (rw [e2, e8, hadr])
  all_goals try mside
  rw [hR.2.2.2.1] at hzf
  xstep Hc
  have hpa : s.parg.getD (pb + i) 0 = s.parg[pb + i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka, Option.getD_some]
  have hpk : s.pkind.getD (pb + i) 0 = s.pkind[pb + i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have hf1 : gpr32 f 1 = BitVec.ofNat 32 c := by simp only [gpr32]; rw [hgpr, ← hG5]; exact e1
  have hf15 : gpr32 f 15 = BitVec.ofNat 32 (i + 0) := by simp only [gpr32]; rw [hgpr, ← hG5]; exact e15
  have hR : vslSlR e sp l D (f .GPR) := by rw [hgpr]; exact hR
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Ma := Ma $$ Pa
  ihave Ppa := ptsN_of_bytes $$ Ppa
  ihave Ppk := ptsN_of_bytes $$ Ppk
  rw [List.set_getElem_self]
  by_cases hpe : ¬ s.parg[pb + i] = BitVec.ofNat 64 l
  · rw [if_pos ((vsl_ne64 _ _).2 hpe)] at hrip
    have hst : vslClStep e.i l s (pb + i) = s := by
      unfold vslClStep; rw [if_neg]
      rw [hpa]; exact fun h => hpe h.2
    rw [hst]
    ihave HW := KV $$ %s.virt %s.pb %s.pkind %s.parg %s.spb %s.spk %s.spa [Vv Vpb Ppk Mk Ppa Ma Vspb Vspk Vspa]
    · iexists pk, pa
      isplitr
      · ipureintro; exact hvi
      iframe
    iapply (vsl_cl_skip hcfg hrip hf15 hf1 hic hc4) $$ Hc
    iintro %f' %⟨hc', hr', hk', h15'⟩
    iapply K $$ %f' %⟨hc', hr', vsl_R_of hR hk', h15', by simp only [gpr32]; rw [hk' 1 (by decide)]; exact hf1⟩ HW Hs
  have hpe := Decidable.of_not_not hpe
  rw [if_neg (fun h => (vsl_ne64 _ _).1 h hpe)] at hrip
  have hst : vslClStep e.i l s (pb + i) =
      { (Jit.jexec (Jit.loadLocal (Jit.preg (pb + i)) l) e.i s).2 with
        pkind := (Jit.jexec (Jit.loadLocal (Jit.preg (pb + i)) l) e.i s).2.pkind.set (pb + i) Jit.P_REG } := by
    unfold vslClStep; rw [if_pos ⟨by rw [hpk]; exact hpl, by rw [hpa]; exact hpe⟩]
  rw [hst]
  ihave HW := KV $$ %s.virt %s.pb %s.pkind %s.parg %s.spb %s.spk %s.spa [Vv Vpb Ppk Mk Ppa Ma Vspb Vspk Vspa]
  · iexists pk, pa
    isplitr
    · ipureintro; exact hvi
    iframe
  have hf0 : gpr32 f 0 = BitVec.ofNat 32 (pb + i) := by simp only [gpr32]; rw [hgpr, ← hG5]; exact e0
  have hf8 : (f .GPR)[8]! = BitVec.ofNat 64 (pb + i) := by rw [hgpr]; exact e8
  clear hgpr
  generalize hG6 : f .GPR = G6 at *
  have hR0 := hR
  -- cltd
  xstep Hc
  rw [hf0, vsl_cltd0 (show pb + i < 2 ^ 31 by omega)] at hgpr
  -- mov %r13,%rdi
  xstep Hc
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (pb + i) := by simp only [gpr32]; xreg; rw [← hG6]; exact hf0
  have g1 : gpr32 f 1 = BitVec.ofNat 32 c := by simp only [gpr32]; xreg; rw [← hG6]; exact hf1
  have g15 : gpr32 f 15 = BitVec.ofNat 32 (i + 0) := by simp only [gpr32]; xreg; rw [← hG6]; exact hf15
  have g8 : (f .GPR)[8]! = BitVec.ofNat 64 (pb + i) := by xreg; exact hf8
  have g2 : gpr32 f 2 = 0 := by simp only [gpr32]; xreg; rfl
  have g7 : (f .GPR)[7]! = e.j := by xreg; first | exact hR0.2.1 | (rw [hG6]; exact hR0.2.1)
  clear hgpr
  generalize hG7 : f .GPR = G7 at *
  ihave ⟨⟨%w0, S0⟩, Hs1⟩ := slots_succ.1 $$ Hs
  ihave ⟨%lo, %hi, Sl, Sh⟩ := vsl_spill_open $$ Hs1
  rw [ptsN_eq_bytes 8 (sp - 72) w0, show sp - 72 + 8 + 4#64 = sp - 72 + 12#64 by bv_omega]
  -- mov %ecx,0xc(%rsp)
  obtain ⟨v1, hv0⟩ : ∃ v : BitVec 32, v = gpr32 f 1 := ⟨_, rfl⟩
  have hv1 : v1 = BitVec.ofNat 32 c := by rw [hv0]; exact g1
  xstep Hc with Sh writes (bytesOf 4 v1)
  all_goals try (rw [hR.1])
  all_goals try (subst hv0; pside)
  all_goals try pside
  -- add $1,%r15d
  have k15 : gpr32 f 15 = BitVec.ofNat 32 (i + 0) := by simp only [gpr32]; rw [hgpr, ← hG7]; exact g15
  have k0 : gpr32 f 0 = BitVec.ofNat 32 (pb + i) := by simp only [gpr32]; rw [hgpr, ← hG7]; exact g0
  have k2 : gpr32 f 2 = 0 := by simp only [gpr32]; rw [hgpr, ← hG7]; exact g2
  have k8 : (f .GPR)[8]! = BitVec.ofNat 64 (pb + i) := by rw [hgpr]; exact g8
  have k7 : (f .GPR)[7]! = e.j := by rw [hgpr]; exact g7
  have hR : vslSlR e sp l D (f .GPR) := by rw [hgpr]; exact hR
  clear hgpr
  generalize hG8 : f .GPR = G8 at *
  xstep Hc
  rw [k15, vsl_add32] at hgpr
  -- shr $30,%edx
  have q2 : gpr32 f 2 = 0 := by simp only [gpr32]; xreg; rw [← hG8]; exact k2
  xstep Hc
  rw [q2] at hgpr
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have q8 : (f .GPR)[8]! = BitVec.ofNat 64 (pb + i) := by xreg; exact k8
  have q2a : gpr32 f 2 = 0 := by simp only [gpr32]; xreg; rfl
  have q0 : gpr32 f 0 = BitVec.ofNat 32 (pb + i) := by simp only [gpr32]; xreg; rw [← hG8]; exact k0
  have q7 : (f .GPR)[7]! = e.j := by xreg; exact k7
  have q15 : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; xreg; simp
  clear hgpr
  generalize hG9 : f .GPR = G9 at *
  -- mov %r8,(%rsp)
  obtain ⟨w8, hw8⟩ : ∃ v : BitVec 64, v = G9[8]! := ⟨_, rfl⟩
  have hw8' : w8 = BitVec.ofNat 64 (pb + i) := by rw [hw8]; exact q8
  xstep Hc with S0 writes (bytesOf 8 w8)
  all_goals try (rw [hR.1])
  all_goals try (subst hw8; mside)
  all_goals try mside
  -- add %edx,%eax
  have r0 : gpr32 f 0 = BitVec.ofNat 32 (pb + i) := by simp only [gpr32]; rw [hgpr, ← hG9]; exact q0
  have r2 : gpr32 f 2 = 0 := by simp only [gpr32]; rw [hgpr, ← hG9]; exact q2a
  have r7 : (f .GPR)[7]! = e.j := by rw [hgpr]; exact q7
  have r15 : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; rw [hgpr, ← hG9]; exact q15
  have hR : vslSlR e sp l D (f .GPR) := by rw [hgpr]; exact hR
  clear hgpr
  generalize hGa : f .GPR = Ga at *
  xstep Hc
  rw [r0, r2] at hgpr
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have r0a : gpr32 f 0 = BitVec.ofNat 32 (pb + i) := by simp only [gpr32]; xreg; simp
  have r2a : gpr32 f 2 = 0 := by simp only [gpr32]; xreg; rw [← hGa]; exact r2
  have r7a : (f .GPR)[7]! = e.j := by xreg; exact r7
  have r15a : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; xreg; rw [← hGa]; exact r15
  clear hgpr
  generalize hGb : f .GPR = Gb at *
  -- and $3,%eax
  xstep Hc
  rw [r0a, vsl_and3] at hgpr
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have r0b : gpr32 f 0 = BitVec.ofNat 32 ((pb + i) % 4) := by simp only [gpr32]; xreg; simp
  have r2b : gpr32 f 2 = 0 := by simp only [gpr32]; xreg; rw [← hGb]; exact r2a
  have r7b : (f .GPR)[7]! = e.j := by xreg; exact r7a
  have r15b : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; xreg; rw [← hGb]; exact r15a
  clear hgpr
  generalize hGc : f .GPR = Gc at *
  -- sub %edx,%eax
  xstep Hc
  rw [r0b, r2b] at hgpr
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have r0c : gpr32 f 0 = BitVec.ofNat 32 ((pb + i) % 4) := by simp only [gpr32]; xreg; simp
  have r7c : (f .GPR)[7]! = e.j := by xreg; exact r7b
  have r15c : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; xreg; rw [← hGc]; exact r15b
  have r3 : gpr32 f 3 = BitVec.ofNat 32 l := by
    simp only [gpr32]; rw [hR.2.2.1]; simp
  clear hgpr
  generalize hGd : f .GPR = Gd at *
  -- mov %ebx,%edx
  xstep Hc
  rw [r3] at hgpr
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have r0d : gpr32 f 0 = BitVec.ofNat 32 ((pb + i) % 4) := by simp only [gpr32]; xreg; rw [← hGd]; exact r0c
  have r7d : (f .GPR)[7]! = e.j := by xreg; exact r7c
  have r15d : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; xreg; rw [← hGd]; exact r15c
  have r2d : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 l := by xreg; simp
  clear hgpr
  generalize hGe : f .GPR = Ge at *
  -- cltq
  xstep Hc
  rw [r0d, cs_sext_ofNat (by omega)] at hgpr
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have t0 : (f .GPR)[0]! = BitVec.ofNat 64 ((pb + i) % 4) := by xreg
  have t2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 l := by xreg; exact r2d
  have t7 : (f .GPR)[7]! = e.j := by xreg; exact r7d
  have t15 : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; xreg; rw [← hGe]; exact r15d
  clear hgpr
  generalize hG10 : f .GPR = G10 at *
  -- mov 0x419dd0(,%rax,4),%esi
  ihave #Hpool := (gP_ctx.trans (vsl_pool_ro (pm := e.pm) (k := (pb + i) % 4) (by omega))) $$ HP
  xstep Hc with Hpool (v := BitVec.ofNat 32 (Jit.pool.getD ((pb + i) % 4) 0))
  all_goals try (rw [t0, vsl_sib4 _ (by omega)])
  all_goals try (rw [vsl_sib4 _ (by omega)])
  all_goals try pside
  all_goals try (simpa using hdat.readable hfit e.hpm (n := 4) (off := 0) (by simp [bytesOf]))
  rw [← vsl_preg] at hgpr
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have u6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (Jit.preg (pb + i)) := by xreg; simp
  have u2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 l := by xreg; exact t2
  have u7 : (f .GPR)[7]! = e.j := by xreg; exact t7
  have u15 : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; xreg; rw [← hG10]; exact t15
  clear hgpr
  generalize hG11 : f .GPR = G11 at *
  -- call load_local
  ihave ⟨⟨%wc, Pc⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) wc]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ed07#64 := ⟨_, rfl⟩
  xstep Hc with Pc writes (bytesOf 8 ra1)
  all_goals try (rw [hR.1])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [hR.1]
  have hce : XGC e f &load_local#64 := ⟨hcfg, hrip, by rw [h4d]; exact hal, by xreg; rw [u7]⟩
  ihave HS := load_local_spec (e := e) (Φ := Φ) (E := E) (n := m) (f := f) (s := s)
    (rd := Jit.preg (pb + i)) (l := l) hce (by omega) (by xreg; exact u6) (by xreg; exact u2)
    (vsl_preg_lt _) hl16 hb
  iapply (xgspec_call (ra := ra1) h4d h8) $$ HS HP HW Pc
  iintro %f %⟨⟨hcfg, hrip, h42, hk2'⟩, -⟩ HW
  subst hra1
  have hR : vslSlR e sp l D (f .GPR) := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hR
    refine ⟨by rw [h42]; bv_omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hk2' 13 (by decide)]; xreg; exact a2
    · rw [hk2' 3 (by decide)]; xreg; exact a3
    · rw [hk2' 12 (by decide)]; xreg; exact a4
    · rw [hk2' 5 (by decide)]; xreg; exact a5
    · rw [hk2' 14 (by decide)]; xreg; exact a6
  have w15 : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by
    simp only [gpr32]; rw [hk2' 15 (by decide)]; xreg; rw [← hG11]; exact u15
  clear hgpr hk2' hce h4d
  generalize hGf : f .GPR = Gf at *
  obtain ⟨bb, hs1, hbb⟩ := vsl_ll_eq (Jit.preg (pb + i)) l e.i s
  rw [hs1]
  ihave ⟨%htl2, HV, KV⟩ := xgW_virt $$ HW
  unfold xjVirt
  ihave ⟨%pk2, %pa2, %hvi2, Vv, Vpb, Ppk, Mk, Ppa, Ma, Vspb, Vspk, Vspa⟩ := HV
  -- mov 0x180(%r13),%rax
  rw [ptsN_eq_bytes 8 (e.j + 384#64) pk2]
  xstep Hc with Ppk (v := pk2)
  all_goals try (rw [hR.2.1])
  all_goals try pside
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have x0 : (f .GPR)[0]! = pk2 := by xreg
  have x15 : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; xreg; rw [← hGf]; exact w15
  clear hgpr
  generalize hGg : f .GPR = Gg at *
  -- mov (%rsp),%r8
  xstep Hc with S0 (v := w8)
  all_goals try (rw [hR.1])
  all_goals try mside
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have x0' : (f .GPR)[0]! = pk2 := by xreg; exact x0
  have x8 : (f .GPR)[8]! = BitVec.ofNat 64 (pb + i) := by xreg; exact hw8'
  have x15' : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; xreg; rw [← hGg]; exact x15
  clear hgpr
  generalize hGh : f .GPR = Gh at *
  -- mov 0xc(%rsp),%ecx
  xstep Hc with Sh (v := v1)
  all_goals try (rw [hR.1])
  all_goals try pside
  have hR : vslSlR e sp l D (f .GPR) := by vsl_keep
  have y0 : (f .GPR)[0]! = pk2 := by xreg; exact x0'
  have y8 : (f .GPR)[8]! = BitVec.ofNat 64 (pb + i) := by xreg; exact x8
  have y1 : gpr32 f 1 = BitVec.ofNat 32 c := by simp only [gpr32]; xreg; simp [hv1]
  have y15 : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; xreg; rw [← hGh]; exact x15'
  clear hgpr
  generalize hGi : f .GPR = Gi at *
  -- movb $1,(%rax,%r8,1)
  ihave ⟨Pk, Mk⟩ := xg_mset8 (k := pb + i) (by simp; omega) $$ Mk
  rw [ptsN_eq_bytes 1 (pk2 + BitVec.ofNat 64 (pb + i)) _]
  xstep Hc with Pk writes (bytesOf 1 (1#8 : BitVec (8 * 1)))
  all_goals try (rw [y0, y8])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Mk := Mk $$ Pk
  -- cmp %r15d,%ecx; jg
  have z1 : gpr32 f 1 = BitVec.ofNat 32 c := by simp only [gpr32]; rw [hgpr, ← hGi]; exact y1
  have z15 : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; rw [hgpr, ← hGi]; exact y15
  xstep Hc
  rw [z1, z15] at hzf hsf hof
  xstep Hc
  have hr : f .RIP = (if i + 1 < c then 0x40ecbd#64 else 0x40ed20#64) := by
    rw [hrip]; simp only [vsl_gt32 (show c < 2 ^ 31 by omega) (show i + 1 < 2 ^ 31 by omega)]
  have fR : vslSlR e sp l D (f .GPR) := by rw [hgpr]; exact hR
  have f15 : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by simp only [gpr32]; rw [hgpr, ← hGi]; exact y15
  have f1 : gpr32 f 1 = BitVec.ofNat 32 c := by simp only [gpr32]; rw [hgpr, ← hGi]; exact y1
  ihave Ppk := ptsN_of_bytes $$ Ppk
  ihave HW := KV $$ %s.virt %s.pb %(s.pkind.set (pb + i) Jit.P_REG) %s.parg %s.spb %s.spk %s.spa
    [Vv Vpb Ppk Mk Ppa Ma Vspb Vspk Vspa]
  · iexists pk2, pa2
    isplitr
    · ipureintro; exact vsl_inv_reg (pb + i) hvi2
    iframe
    iapply xg_cv _ $$ Mk
    simp [List.map_set, Jit.P_REG]
  rw [show sp - 72 + 12#64 = sp - 72 + 8 + 4#64 by bv_omega]
  ihave Hs1 := vsl_spill_close $$ [Sl Sh]
  · iframe Sl; iexact Sh
  ihave S0 := ptsN_of_bytes $$ S0
  ihave Hs := slots_succ.2 $$ [S0 Hs1]
  · isplitl [S0]
    · iexists w8; iexact S0
    · iexact Hs1
  iapply K $$ %f %⟨hcfg, hr, fR, f15, f1⟩ HW Hs

end SafeJIT.X86.Sep

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [SafeJIT.Holds load_local_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- The `convLocal` loop of `gen_set_local`, from its head `0x40eca0` (iteration `i` of `c`) to
`0x40ed20`. -/
theorem vsl_cl_loop {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {sp : Addr} {l D pb c : Nat}
    (hc4 : c ≤ 4) (hpc : pb + c ≤ D) (hD : D < e.fi.fc.maxStack) (hl16 : l < 2 ^ 16) (hm : 40 ≤ m)
    (hal : (sp - 72 - 8).toNat % 16 = 8) (h8 : 8 ≤ (sp - 72).toNat) :
    ∀ (n i : Nat) (s : Jit.JS) (f : Regs), i + n = c → 0 < n → Cfg f → f .RIP = 0x40eca0#64 →
      vslSlR e sp l D (f .GPR) → gpr32 f 0 = BitVec.ofNat 32 pb → gpr32 f 15 = BitVec.ofNat 32 i →
      gpr32 f 1 = BitVec.ofNat 32 c → s.pb = pb → s.buf.length + 10 * n + 128 < 2 ^ 29 →
      ⊢ codeAt 0x40ec60#64 vslSlCode -∗ gP e Φ -∗ xgW e (m + 1) (sp - 72) s -∗ slots (sp - 72) 2 -∗
        (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ed20#64 ∧ vslSlR e sp l D (f' .GPR)⌝ -∗
          xgW e (m + 1) (sp - 72) (Jit.jexec (Jit.convLocal l (pb + i) n) e.i s).2 -∗ slots (sp - 72) 2 -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro n
  induction n with
  | zero => intro i s f _ h; omega
  | succ n ih =>
    intro i s f hin _ hcfg hrip hR h0 h15 h1 hpb hb
    iintro #Hc #HP HW Hs K
    iapply (vsl_cl_it hcfg hrip hR h0 h15 h1 hpb (by omega) hc4 (by omega) hD hl16 hm hal h8 (by omega))
      $$ Hc HP HW Hs
    iintro %f' %⟨hcfg', hrip', hR', h15', h1'⟩ HW Hs
    rw [vsl_conv_succ]
    obtain ⟨bb, pk, hst, hbb, hpkl⟩ := vsl_cl_eq e.i l s (pb + i)
    have hpb' : (vslClStep e.i l s (pb + i)).pb = pb := by rw [hst]; exact hpb
    have hb' : (vslClStep e.i l s (pb + i)).buf.length + 10 * n + 128 < 2 ^ 29 := by
      rw [hst]; simp only [List.length_append]; omega
    generalize vslClStep e.i l s (pb + i) = s' at *
    by_cases hn : n = 0
    · subst hn
      rw [if_neg (by omega)] at hrip'
      rw [vsl_conv_zero]
      iapply K $$ %f' %⟨hcfg', hrip', hR'⟩ HW Hs
    · rw [if_pos (by omega)] at hrip'
      clear hcfg hrip hR h0 h15 h1
      have hcfg := hcfg'
      have hrip := hrip'
      generalize hG : f' .GPR = G0 at *
      ihave ⟨%htl, HV, KV⟩ := xgW_virt $$ HW
      unfold xjVirt
      ihave ⟨%pk', %pa', %hvi, Vv, Vpb, Ppk, Mk, Ppa, Ma, Vspb, Vspk, Vspa⟩ := HV
      -- mov 0x17c(%r13),%eax; jmp
      rw [ptsN_eq_bytes 4 (e.j + 380#64) _]
      xstep Hc with Vpb (v := BitVec.ofNat 32 s'.pb)
      all_goals try (rw [hR'.2.1])
      all_goals try pside
      xstep Hc
      ihave Vpb := ptsN_of_bytes $$ Vpb
      ihave HW := KV $$ %s'.virt %s'.pb %s'.pkind %s'.parg %s'.spb %s'.spk %s'.spa
        [Vv Vpb Ppk Mk Ppa Ma Vspb Vspk Vspa]
      · iexists pk', pa'
        isplitr
        · ipureintro; exact hvi
        iframe
      have a0 : gpr32 f 0 = BitVec.ofNat 32 pb := by simp only [gpr32]; rw [hgpr]; simp [hpb']
      have a15 : gpr32 f 15 = BitVec.ofNat 32 (i + 1) := by
        simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG]; exact h15'
      have a1 : gpr32 f 1 = BitVec.ofNat 32 c := by
        simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG]; exact h1'
      have aR : vslSlR e sp l D (f .GPR) := by
        rw [hgpr]; simp (disch := decide) only [vslSlR, vector_set!_getElem!_ne]; exact hR'
      iapply (ih (i + 1) s' f (by omega) (by omega) hcfg hrip aR a0 a15 a1 hpb' (by omega)) $$ Hc HP HW Hs
      rw [show pb + i + 1 = pb + (i + 1) by omega]
      iexact K

end SafeJIT.X86.Sep
