/-
`memmove` (at `0x40acf0`, `src/libc/string.c`) in the separation logic, for the forward copy
`emit_pop` makes: the destination `d` lies `k > 0` bytes below the source, inside one owned
region `R` from `d`, and the `n` bytes are copied front to back, so each source byte is read
before it is overwritten.  The region ends up as `R.drop k ++ R.drop n`.

    410690: mov    %rdi,%rcx
    410693: mov    %rdi,%rax
    410696: sub    %rsi,%rcx
    410699: cmp    %rdx,%rcx
    41069c: jb     4106c0
    41069e: test   %rdx,%rdx
    4106a1: je     4106cd
    4106a3: xor    %ecx,%ecx
    4106a5: nopl   (%rax)
    4106a8: movzbl (%rsi,%rcx,1),%edi
    4106ac: mov    %dil,(%rax,%rcx,1)
    4106b0: add    $0x1,%rcx
    4106b4: cmp    %rcx,%rdx
    4106b7: jne    4106a8
    4106b9: ret
-/
import SafeJIT.X86.Sep.Call
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `memmove`, `0x40acf0`–`0x40ad2e`. -/
def mmoveCode : List Byte :=
  [0x48, 0x89, 0xf9, 0x48, 0x89, 0xf8, 0x48, 0x29, 0xf1, 0x48, 0x39, 0xd1, 0x72, 0x22, 0x48, 0x85,
   0xd2, 0x74, 0x2a, 0x31, 0xc9, 0x0f, 0x1f, 0x00, 0x0f, 0xb6, 0x3c, 0x0e, 0x40, 0x88, 0x3c, 0x08,
   0x48, 0x83, 0xc1, 0x01, 0x48, 0x39, 0xca, 0x75, 0xef, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x83, 0xea, 0x01, 0x0f, 0xb6, 0x0c, 0x16, 0x88, 0x0c, 0x10, 0x75, 0xf3, 0xc3]

variable [G : EngineGS]

theorem mmove_code : textCode ⊢ codeAt 0x40acf0#64 mmoveCode := textCode_code (by decide +kernel)

theorem xmm_step {R : List Byte} {k i : Nat} (h : k + i < R.length) :
    (((R.drop k).take i ++ R.drop i).set i (R.getD (k + i) 0)) = (R.drop k).take (i + 1) ++ R.drop (i + 1) := by
  have hl : ((R.drop k).take i).length = i := by simp; omega
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self]
  rw [List.drop_eq_getElem_cons (show i < R.length by omega), List.set_cons_zero,
    List.take_add_one, List.append_assoc]
  congr 1
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, show k + i < R.length from h]

theorem xmm_get {R : List Byte} {k i : Nat} (h : k + i < R.length) :
    ((R.drop k).take i ++ R.drop i).getD (k + i) 0 = R.getD (k + i) 0 := by
  have h1 : ((R.drop k).take i).length = i := by simp; omega
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (show ((R.drop k).take i).length ≤ k + i by omega), h1, List.getElem?_drop]
  congr 2; omega

theorem xmm_cf {d : Addr} {k n : Nat} (hk : 0 < k) (hov : d.toNat + k + n < 2 ^ 64) :
    BitVec.ofBool ((d - (d + BitVec.ofNat 64 k)).usubOverflow (BitVec.ofNat 64 n)) ≠ 1#1 := by
  have : (d - (d + BitVec.ofNat 64 k)).toNat = 18446744073709551616 - k := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show d.toNat + k < 2 ^ 64 by omega)]
    omega
  simp only [BitVec.usubOverflow, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  have : ¬ (18446744073709551616 - k < n) := by omega
  simp [this]

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra d : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16} {R : List Byte} {k n : Nat}

theorem xmm_exit (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40ad19#64)
    (h4 : (f .GPR)[4]! = sp) (hcs : ∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]!) (Q : IP) :
    ⊢ codeAt 0x40acf0#64 mmoveCode -∗ Q -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ Q -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HQ Hr K
  subst h4
  xstep Hc with Hr (v := ra)
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; simp, fun j hj => ?_⟩ HQ Hr
  have : j ≠ 4 := by simp [calleeSaved] at hj; omega
  rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm this), hcs j hj]

/-- The loop at `0x40ad08`, from RCX = `i`. -/
abbrev xmmLoop (E : CoPset) (Φ : Byte → IP) (sp ra d : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (R : List Byte) (k n i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x40ad08#64 → (f .GPR)[0]! = d → (f .GPR)[1]! = BitVec.ofNat 64 i →
    (f .GPR)[6]! = d + BitVec.ofNat 64 k → (f .GPR)[2]! = BitVec.ofNat 64 n → (f .GPR)[4]! = sp →
    (∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]!) →
    ⊢ codeAt 0x40acf0#64 mmoveCode -∗ bytesAt d rwPerm ((R.drop k).take i ++ R.drop i) -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ bytesAt d rwPerm (R.drop k ++ R.drop n) -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 4000000 in
theorem xmm_iter (hR : R.length = k + n) (hov : d.toNat + k + n < 2 ^ 64) (hpr' : pm'.r = true)
    (i : Nat) (hi : i < n) (hnext : i + 1 < n → xmmLoop E Φ sp ra d dq' pm' Gr R k n (i + 1)) :
    xmmLoop E Φ sp ra d dq' pm' Gr R k n i := by
  intro f hcfg hrip h0 h1 h6 h2 h4 hcs
  iintro #Hc Hd Hr K
  have ha : (f .GPR)[6]! + (f .GPR)[1]! = d + BitVec.ofNat 64 (k + i) := by
    rw [h6, h1]; bv_omega
  have hb : (f .GPR)[0]! + (f .GPR)[1]! = d + BitVec.ofNat 64 i := by rw [h0, h1]
  generalize hF : f .GPR = F at *
  have hl : ((R.drop k).take i ++ R.drop i).length = k + n := by simp; omega
  xstep Hc with Hd (v := R.getD (k + i) 0)
  · rw [ha]; exact (huser (k + i) (by rw [hl]; omega)).canonical
  · rw [ha, ← xmm_get (by omega)]; exact hdat.load1 (by rw [hl]; omega)
  · rw [ha]; exact hdat.readable hfit rfl (n := 1) (off := k + i) (by rw [hl]; omega)
  xstep Hc with Hd writes ((R.drop k).take (i + 1) ++ R.drop (i + 1))
  · rw [hb]; exact (huser i (by rw [hl]; omega)).canonical
  · rw [hb]; exact hdat.readable hfit rfl (by rw [hl]; omega)
  · rw [hb]; exact hdat.writable hfit rfl (by rw [hl]; omega)
  · rw [hb]; exact writes_store1 (by rw [hl]; omega) _
  · rw [hb, ← xmm_step (by omega)]; exact hdat.store1 (by rw [hl]; omega) (by rw [hl]; omega) _
  · simp; omega
  xstep Hc
  xstep Hc
  xstep Hc
  have hn : n < 2 ^ 64 := by omega
  have hF1 : F[1]! + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [h1]; bv_omega
  rw [h2, hF1] at hrip
  have h4' : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hcs' : ∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]! := by
    intro j hj
    have : j ≠ 1 ∧ j ≠ 7 := by simp [calleeSaved] at hj; omega
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm this.1), vector_set!_getElem!_ne _ _ _ _ (Ne.symm this.2), hcs j hj]
  by_cases hl : i + 1 = n
  · rw [if_neg fun h => (ofBool_sub_eq_zero hn (by omega)).1 h hl.symm] at hrip
    have hb : (R.drop k).take (i + 1) ++ R.drop (i + 1) = R.drop k ++ R.drop n := by
      rw [hl, List.take_of_length_le (by simp; omega)]
    rw [hb]
    iapply (xmm_exit hpr' hcfg hrip h4' hcs') $$ Hc Hd Hr K
  · rw [if_pos ((ofBool_sub_eq_zero hn (by omega)).2 (Ne.symm hl))] at hrip
    iapply (hnext (by omega) f hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hF1])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2]) h4' hcs') $$ Hc Hd Hr K

theorem xmm_loop (hR : R.length = k + n) (hov : d.toNat + k + n < 2 ^ 64) (hpr' : pm'.r = true) :
    ∀ m i, i + m + 1 = n → xmmLoop E Φ sp ra d dq' pm' Gr R k n i := by
  intro m
  induction m with
  | zero =>
    intro i hi
    exact xmm_iter hR hov hpr' i (by omega) fun h => absurd h (by omega)
  | succ m ih =>
    intro i hi
    exact xmm_iter hR hov hpr' i (by omega) fun _ => ih (i + 1) (by omega)

theorem xmm_spec (hR : R.length = k + n) (hk : 0 < k) (hn : 0 < n) (hov : d.toNat + k + n < 2 ^ 64)
    (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40acf0#64)
    (h7 : (f .GPR)[7]! = d) (h6 : (f .GPR)[6]! = d + BitVec.ofNat 64 k) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 n)
    (h4 : (f .GPR)[4]! = sp) :
    ⊢ codeAt 0x40acf0#64 mmoveCode -∗ bytesAt d rwPerm R -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet (f .GPR) sp ra f'⌝ -∗ bytesAt d rwPerm (R.drop k ++ R.drop n) -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Hc Hd Hr K
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hcf : BitVec.ofBool ((Gr[7]! - Gr[6]!).usubOverflow Gr[2]!) ≠ 1#1 := by
    rw [h7, h6, h2]; exact xmm_cf hk hov
  rw [if_neg hcf] at hrip
  have e1 := hgpr
  xstep Hc
  xstep Hc
  have e2 := hgpr
  have hz : BitVec.ofBool (Gr[2]! == 0) ≠ 1#1 := by
    have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    rw [h2, show (BitVec.ofNat 64 n == 0) = false from by simpa using hne]; decide
  rw [if_neg hz] at hrip
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have L := xmm_loop (E := E) (Φ := Φ) (dq' := dq') (ra := ra) (Gr := Gr) (sp := sp) hR hov hpr' (n - 1) 0 (by omega) f hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
    (by
      intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne])
  simp only [List.take_zero, List.drop_zero, List.nil_append] at L
  iapply L $$ Hc Hd Hr K

end

end SafeJIT.X86.Sep
