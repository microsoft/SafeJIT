import SafeJIT.X86.Jit.Intf.XGenTop
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Sep.Intf.Memset
import SafeJIT.X86.Sep.Intf.Free
import SafeJIT.X86.BridgeShiftShrCl
import SafeJIT.X86.BridgeShiftShlCl
import SafeJIT.X86.BridgeAluImm8
import SafeJIT.X86.BridgeAluRR64
import SafeJIT.X86.BridgeAluImm32
import SafeJIT.X86.BridgeMemSibX1
import SafeJIT.X86.BridgeMemSibX5
import SafeJIT.X86.BridgeNopSib1
import SafeJIT.X86.BridgeNopSib2
import SafeJIT.X86.Sep.Lemmas

/-! # `jit_compile` (`0x411bc0`): the code, and the loop computing the loop facts `lf` from
`nf` (whose values the model does not track: any `n` words). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `jit_compile`, `0x411bc0`–`0x411cc0`. -/
def xjtCode : List Byte :=
  [0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x4c, 0x63, 0x6f, 0x28, 0x48, 0x89, 0xfb, 0x4d,
   0x89, 0xee, 0x49, 0xc1, 0xe5, 0x03, 0x4c, 0x89, 0xef, 0xe8, 0x82, 0x45, 0xff, 0xff, 0x4c, 0x89,
   0xef, 0x48, 0x89, 0xc5, 0xe8, 0x77, 0x45, 0xff, 0xff, 0x31, 0xf6, 0x4c, 0x89, 0xea, 0x48, 0x89,
   0xef, 0x49, 0x89, 0xc4, 0xe8, 0x37, 0x91, 0xff, 0xff, 0x4c, 0x89, 0xea, 0xbe, 0xff, 0x00, 0x00,
   0x00, 0x4c, 0x89, 0xe7, 0xe8, 0x27, 0x91, 0xff, 0xff, 0x31, 0xc9, 0x4c, 0x89, 0xe2, 0x48, 0x89,
   0xee, 0x48, 0x89, 0xdf, 0xe8, 0x47, 0xfa, 0xff, 0xff, 0x45, 0x85, 0xf6, 0x7e, 0x3c, 0x31, 0xff,
   0x49, 0x8b, 0x34, 0x3c, 0x31, 0xc9, 0x31, 0xd2, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x89, 0xf0, 0x48, 0xd3, 0xe8, 0x83, 0xe0, 0x0f, 0x83, 0xf8, 0x0f, 0x74, 0x06, 0x48, 0xd3,
   0xe0, 0x48, 0x09, 0xc2, 0x83, 0xc1, 0x04, 0x83, 0xf9, 0x40, 0x75, 0xe4, 0x48, 0x89, 0x54, 0x3d,
   0x00, 0x48, 0x83, 0xc7, 0x08, 0x49, 0x39, 0xfd, 0x75, 0xc6, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x4c,
   0x89, 0xe2, 0x48, 0x89, 0xee, 0x48, 0x89, 0xdf, 0xe8, 0xf3, 0xf9, 0xff, 0xff, 0x49, 0x89, 0xc6,
   0x48, 0x85, 0xc0, 0x74, 0x1c, 0x48, 0x89, 0xef, 0xe8, 0xb3, 0x83, 0xff, 0xff, 0x4c, 0x89, 0xe7,
   0xe8, 0xab, 0x83, 0xff, 0xff, 0x5b, 0x4c, 0x89, 0xf0, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e,
   0xc3, 0x4c, 0x89, 0xea, 0x31, 0xf6, 0x48, 0x89, 0xef, 0xe8, 0x92, 0x90, 0xff, 0xff, 0xb9, 0x01,
   0x00, 0x00, 0x00, 0x4c, 0x89, 0xe2, 0x48, 0x89, 0xee, 0x48, 0x89, 0xdf, 0xe8, 0xaf, 0xf9, 0xff,
   0xff, 0x49, 0x89, 0xc6, 0xeb, 0xbf, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]

variable [G : EngineGS]

theorem xjt_code : textCode ⊢ codeAt 0x411bc0#64 xjtCode := textCode_code (by decide +kernel)

theorem xjt_cnt (k : Nat) (hk : k < 16) :
    ((BitVec.ofNat 64 (4 * k)).setWidth 32 + 4#32).setWidth 64 = BitVec.ofNat 64 (4 * (k+1)) ∧
    (((BitVec.ofNat 64 (4 * k)).setWidth 32 + 4#32 - 64#32 == 0) = (k + 1 == 16)) := by
  revert k; decide

set_option maxHeartbeats 4000000 in
/-- `add $4,%ecx; cmp $0x40,%ecx; jne 0x411c30` at `0x411c44`. -/
theorem xjt_tail {E : CoPset} {Φ : Byte → IP} (k : Nat) (hk : k < 16) (f : Regs) (hcfg : Cfg f)
    (hrip : f .RIP = 0x411c44#64) (h1 : (f .GPR)[1]! = BitVec.ofNat 64 (4 * k)) :
    ⊢ codeAt 0x411bc0#64 xjtCode -∗
      (∀ g', ⌜Cfg g' ∧ (g' .RIP = 0x411c30#64 ∧ k + 1 < 16 ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (4 * (k+1)) ∨
          g' .RIP = 0x411c4c#64) ∧ ∀ i, i ≠ 1 → (g' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc K
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  xstep Hc
  simp only [gpr32] at *
  simp (disch := decide) only [*, vector_set!_getElem!_self, (xjt_cnt k hk).1, (xjt_cnt k hk).2] at hrip hgpr
  iapply K
  ipureintro
  refine ⟨hcfg, ?_, fun i hi => by rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)]⟩
  rw [hgpr]
  split at hrip
  · left; refine ⟨hrip, ?_, by simp⟩
    rcases Nat.lt_or_ge (k+1) 16 with h | h
    · exact h
    · obtain rfl : k = 15 := by omega
      simp at *
  · right; exact hrip

/-- The inner loop's join point `0x411c44`, given the loop from `k+1`. -/
theorem xjt_join {E : CoPset} {Φ : Byte → IP} (k : Nat) (hk : k < 16) (Gr : RegisterType Register.GPR)
    (ih : ∀ g, Cfg g → g .RIP = 0x411c30#64 → (g .GPR)[1]! = BitVec.ofNat 64 (4 * (k+1)) → k + 1 < 16 →
      ⊢ codeAt 0x411bc0#64 xjtCode -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x411c4c#64 ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})
    (f : Regs) (hcfg : Cfg f) (hrip : f .RIP = 0x411c44#64) (h1 : (f .GPR)[1]! = BitVec.ofNat 64 (4 * k))
    (hf : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x411bc0#64 xjtCode -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x411c4c#64 ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (g' .GPR)[i]! = Gr[i]!⌝ -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc K
  iapply (xjt_tail k hk f hcfg hrip h1) $$ Hc
  iintro %g' %hg'
  obtain ⟨hc', hr', hfr⟩ := hg'
  rcases hr' with ⟨hr', hk', h1'⟩ | hr'
  · iapply (ih g' hc' hr' h1' hk') $$ Hc
    iintro %g'' %⟨hc'', hr'', hfr''⟩
    iapply K; ipureintro
    exact ⟨hc'', hr'', fun i a b c => by rw [hfr'' i a b c, hfr i b, hf i a b c]⟩
  · iapply K; ipureintro
    exact ⟨hc', hr', fun i a b c => by rw [hfr i b, hf i a b c]⟩

set_option maxHeartbeats 4000000 in
/-- The inner loop at `0x411c30` (over the 16 nibbles of `nf[pc]`), from nibble `k`: only
`rax`, `rcx`, `rdx` change. -/
theorem xjt_inner {E : CoPset} {Φ : Byte → IP} :
    ∀ m k g, 16 - k ≤ m → k < 16 → Cfg g → g .RIP = 0x411c30#64 →
      (g .GPR)[1]! = BitVec.ofNat 64 (4 * k) →
    ⊢ codeAt 0x411bc0#64 xjtCode -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x411c4c#64 ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero => intro k g hm hk; omega
  | succ m ih =>
  intro k g hm hk hcfg hrip h1
  iintro #Hc K
  generalize hG : g .GPR = Gr at *
  -- mov %rsi,%rax; shr %cl,%rax; and $0xf,%eax; cmp $0xf,%eax; je
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (xjt_join k hk Gr (fun g a b c d => ih (k+1) g (by omega) d a b c) f hcfg hrip
      (by xreg; exact h1) (fun i a b c => by rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm a)])) $$ Hc K
  · xstep Hc
    xstep Hc
    iapply (xjt_join k hk Gr (fun g a b c d => ih (k+1) g (by omega) d a b c) _ hcfg hrip
      (by xreg; exact h1) (fun i a b c => by
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm c), vector_set!_getElem!_ne _ _ _ _ (Ne.symm a)])) $$ Hc K

variable [HG : HeapGS]

omit G HG in
theorem xjt_wb_set (vs : List (BitVec 64)) (i : Nat) (w : BitVec 64) (h : i < vs.length) :
    wordsBytes (vs.set i w) = wordsBytes (vs.take i) ++ bytesOf 8 w ++ wordsBytes (vs.drop (i + 1)) := by
  rw [wordsBytes_split (vs.set i w) i (by simp; omega)]
  simp [List.take_set, List.drop_set]
  rw [List.set_eq_of_length_le (by simp [Nat.min_le_left])]

omit HG in
/-- Element `i` of an owned word array, to be overwritten. -/
theorem xjt_arr_set {p : Perm} (vs : List (BitVec 64)) (i : Nat) (d : Addr) (h : i < vs.length) :
    bytesAt d p (wordsBytes vs) ⊢ ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) p 8 vs[i] ∗
      (∀ w, ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) p 8 w -∗ bytesAt d p (wordsBytes (vs.set i w))) := by
  have hl : (wordsBytes (vs.take i)).length = 8 * i := by rw [wordsBytes_length]; simp; omega
  rw [wordsBytes_split vs i h, List.append_assoc]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ d).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iframe H2
  iintro %w H2
  rw [xjt_wb_set vs i w h, List.append_assoc]
  iapply (bytesQ_append _ _ d).2
  iframe H1
  rw [hl]
  iapply (bytesQ_append _ _ _).2
  rw [ptsN_eq_bytes]
  simp only [bytesOf_length]
  iframe

theorem xjt_arr_get {p : Perm} (vs : List (BitVec 64)) (i : Nat) (d : Addr) (h : i < vs.length) :
    bytesAt d p (wordsBytes vs) ⊢ ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) p 8 vs[i] ∗
      (ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) p 8 vs[i] -∗ bytesAt d p (wordsBytes vs)) := by
  have := arr_elem (dq := .own 1) (p := p) vs [] i d h
  simp only [List.append_nil] at this
  exact this

set_option maxHeartbeats 4000000 in
/-- The outer loop at `0x411c20`, from word `k`: `lf[k] := ` the "known" nibbles of `nf[k]`
(values not tracked). -/
theorem xjt_outer {E : CoPset} {Φ : Byte → IP} (n : Nat) (hn : n < 2 ^ 16) (lfp nfp : Addr)
    (nf : List (BitVec 64)) (hnf : nf.length = n) :
    ∀ m k (L : List (BitVec 64)) g, n - k ≤ m → k < n → L.length = n → Cfg g → g .RIP = 0x411c20#64 →
      (g .GPR)[7]! = BitVec.ofNat 64 (8 * k) → (g .GPR)[13]! = BitVec.ofNat 64 (8 * n) →
      (g .GPR)[12]! = nfp → (g .GPR)[5]! = lfp →
    ⊢ codeAt 0x411bc0#64 xjtCode -∗ bytesAt nfp rwPerm (wordsBytes nf) -∗ bytesAt lfp rwPerm (wordsBytes L) -∗
      (∀ g' (L' : List (BitVec 64)), ⌜Cfg g' ∧ g' .RIP = 0x411c5a#64 ∧ L'.length = n ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        bytesAt nfp rwPerm (wordsBytes nf) -∗ bytesAt lfp rwPerm (wordsBytes L') -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero => intro k L g hm hk; omega
  | succ m ih =>
  intro k L g hm hk hL hcfg hrip h7 h13 h12 h5
  iintro #Hc Hn Hl K
  generalize hG : g .GPR = Gr at *
  ihave ⟨Hx, Kn⟩ := xjt_arr_get nf k nfp (by omega) $$ Hn
  have ha : nfp + BitVec.ofNat 64 (8 * k) = Gr[12]! + Gr[7]! := by rw [h12, h7]
  rw [ha, ptsN_eq_bytes 8 _ nf[k]]
  xstep Hc with Hx (v := nf[k])
  all_goals try mside
  rw [← ha]
  ihave Hn := Kn $$ Hx
  xstep Hc
  xstep Hc
  xstep Hc
  iapply (xjt_inner 16 0 _ (by omega) (by omega) hcfg hrip (by xreg)) $$ Hc
  iintro %g1 %⟨hc1, hr1, hf1⟩
  have hfG : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g1 .GPR)[i]! = Gr[i]! := by
    intro i a b c d; rw [hf1 i a b c, hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm b), vector_set!_getElem!_ne _ _ _ _ (Ne.symm c),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm d)]
  clear hgpr hf1
  generalize hG1 : g1 .GPR = G1 at *
  ihave ⟨Hy, Kl⟩ := xjt_arr_set L k lfp (by omega) $$ Hl
  have hb : lfp + BitVec.ofNat 64 (8 * k) = G1[5]! + G1[7]! + 0#64 := by
    rw [BitVec.add_zero, hfG 5 (by decide) (by decide) (by decide) (by decide), hfG 7 (by decide) (by decide) (by decide) (by decide), h5, h7]
  rw [hb, ptsN_eq_bytes 8 _ L[k]]
  xstep Hc with Hy writes (bytesOf 8 G1[2]!)
  all_goals try mside
  rw [show bytesAt (G1[5]! + G1[7]! + 0#64) rwPerm (bytesOf 8 G1[2]!) =
    ptsN (G1[5]! + G1[7]! + 0#64) (.own 1) rwPerm 8 G1[2]! from (ptsN_eq_bytes 8 _ _).symm]
  ihave Hl := Kl $$ Hy
  xstep Hc
  xstep Hc
  xstep Hc
  have e13 : G1[13]! = BitVec.ofNat 64 (8 * n) := by rw [hfG 13 (by decide) (by decide) (by decide) (by decide), h13]
  have e7 : G1[7]! = BitVec.ofNat 64 (8 * k) := by rw [hfG 7 (by decide) (by decide) (by decide) (by decide), h7]
  have hfr : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = Gr[i]! := by
    intro i a b c d e; rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm e), hfG i a b c d]
  have hL' : (L.set k G1[2]!).length = n := by simp [hL]
  rw [e13, e7] at hrip
  split at hrip
  · rename_i hc
    have hk1 : k + 1 < n := by
      rcases Nat.lt_or_ge (k + 1) n with h | h
      · exact h
      · exfalso; obtain rfl : n = k + 1 := by omega
        rw [show 8 * (k+1) = 8 * k + 8 by omega, BitVec.ofNat_add] at hc; simp at hc
    iapply (ih (k+1) (L.set k G1[2]!) f (by omega) hk1 hL' hcfg hrip
      (by xreg; rw [e7]; apply BitVec.eq_of_toNat_eq; simp; omega)
      (by rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by decide), e13])
      (by rw [hfr 12 (by decide) (by decide) (by decide) (by decide) (by decide), h12])
      (by rw [hfr 5 (by decide) (by decide) (by decide) (by decide) (by decide), h5])) $$ Hc Hn Hl
    iintro %g' %L' %⟨a, b, c, d⟩
    iapply K; ipureintro
    exact ⟨a, b, c, fun i h0 h1 h2 h6 h7 => by rw [d i h0 h1 h2 h6 h7, hfr i h0 h1 h2 h6 h7]⟩
  · iapply K $$ %f %(L.set k G1[2]!) %⟨hcfg, hrip, hL', hfr⟩ Hn Hl
