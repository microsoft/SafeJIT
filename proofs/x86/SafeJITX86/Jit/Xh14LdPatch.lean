import SafeJITX86.Jit.Xh14LdBase

/-! `load_double` (`0x40d490`): the two loops of `patchHere` (`0x40d5a7` and `0x40d625`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable {E : CoPset} {Φ : Byte → IP}

theorem xld_b1 (y : Byte) : bytesOf 1 y = [y] := by
  have := xp_byte [] y; simp only [List.nil_append] at this; exact this.symm

theorem xld_set (bs : List Byte) (n : Nat) (y : Byte) (h : n < bs.length) :
    bs.take n ++ [y] ++ bs.drop (n + 1) = bs.set n y := by
  rw [List.set_eq_take_append_cons_drop]; simp [h]

theorem xld_n8 (i : Nat) (hi : i < 4) :
    (BitVec.ofNat 64 (8 * i)).setWidth 8 &&& 31#8 = BitVec.ofNat 8 (8 * i) := by
  have : ∀ k : Fin 4, (BitVec.ofNat 64 (8 * k.val)).setWidth 8 &&& 31#8 = BitVec.ofNat 8 (8 * k.val) := by
    decide
  exact this ⟨i, hi⟩

theorem xld_byte (v : BitVec 32) (i : Nat) (hi : i < 4) :
    ((v >>> BitVec.ofNat 8 (8 * i)).setWidth 64).setWidth 8 = v.extractLsb' (8 * i) 8 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> bv_decide

set_option maxHeartbeats 8000000 in
/-- One iteration of the patch loop at `0x40d5a7`: store byte `i` of `edi` at `buf[a + i]`. -/
theorem xld_pi1 {f : Regs} {j b : Addr} {cap : Nat} {bs : List Byte} {v : BitVec 32} {a i : Nat}
    (hi : i < 4) (hn : a + i < bs.length) (hcfg : Cfg f) (hrip : f .RIP = 0x40d5a7#64)
    (h3 : (f .GPR)[3]! = j) (h1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * i))
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 (a + i)) (h7 : (f .GPR)[7]!.setWidth 32 = v) :
    ⊢ codeAt 0x40d490#64 xldCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if i = 3 then 0x40d5bf#64 else 0x40d5a7#64) ∧
          (f' .GPR)[1]! = BitVec.ofNat 64 (8 * (i + 1)) ∧ (f' .GPR)[0]! = BitVec.ofNat 64 (a + i + 1) ∧
          ∀ k ∈ [3, 4, 5, 7, 12, 13, 14, 15], (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (bs.set (a + i) (v.extractLsb' (8 * i) 8)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Bc K
  ihave ⟨%⟨ha1, ha2⟩, Hb, Kb⟩ := xpp_gbuf_range (p := b) (a + i) 1 (by omega) (by omega) $$ Bc
  rw [show (bs.drop (a + i)).take 1 = bytesOf 1 bs[a + i] by
    rw [xld_b1, List.take_one, List.head?_drop, List.getElem?_eq_getElem hn]; rfl]
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h3])
  all_goals try mside
  have hx7 : gpr32 f 7 = v := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  xstep Hc
  rw [hx7] at hgpr
  have hx6 : gpr32 f 6 = v := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide
  xstep Hc
  rw [hx6, h1, xld_n8 i hi] at hgpr
  have hx1 : gpr32 f 1 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h1]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [hx1] at hgpr
  xstep Hc with Hb writes (bytesOf 1 (v.extractLsb' (8 * i) 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h0])
  all_goals try (exact xld_byte v i hi)
  all_goals try pside
  all_goals try (rw [xld_byte v i hi]; pside)
  xstep Hc
  have hx1' : gpr32 f 1 = BitVec.ofNat 32 (8 * (i + 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  rw [hx1'] at hzf
  xstep Hc
  have hr' : f .RIP = if i = 3 then 0x40d5bf#64 else 0x40d5a7#64 := by
    rw [hrip]
    have : ∀ i : Fin 4, (if BitVec.ofBool (BitVec.ofNat 32 (8 * (i.val + 1)) - 32#32 == 0) = 0#1 then
        0x40d5a7#64 else 0x40d5bf#64) = (if i.val = 3 then 0x40d5bf#64 else 0x40d5a7#64) := by decide
    exact this ⟨i, hi⟩
  ihave Bc := Kb $$ %(bytesOf 1 (v.extractLsb' (8 * i) 8)) %(by simp [xld_b1]) Hb
  iapply K $$ %f %⟨hcfg, hr', ?_, ?_, ?_⟩ Hpb [Bc]
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  · intro k hk
    rw [hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  · rw [xld_b1, xld_set bs (a + i) _ hn]
    iexact Bc

/-- The whole patch loop at `0x40d5a7`: `patchHere a`. -/
theorem xld_patch1 {f : Regs} {j b : Addr} {cap : Nat} {bs : List Byte} {a : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d5a7#64) (h3 : (f .GPR)[3]! = j)
    (h1 : (f .GPR)[1]! = 0#64) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 a)
    (h7 : (f .GPR)[7]!.setWidth 32 = Jit.relTo a bs.length) (ha : a + 4 ≤ bs.length) :
    ⊢ codeAt 0x40d490#64 xldCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40d5bf#64 ∧ ∀ k ∈ [3, 4, 5, 7, 12, 13, 14, 15], (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xldPatch bs a) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hpb Bc K
  iapply (xld_pi1 (i := 0) (a := a) (bs := bs) (by decide) (by omega) hcfg hrip h3 (by rw [h1]; try rfl)
    (by simpa using h0) h7) $$ Hc Hpb Bc
  iintro %f1 %⟨hc1, hr1, h11, h01, hk1⟩ Hpb Bc
  have h31 : (f1 .GPR)[3]! = j := by rw [hk1 3 (by simp), h3]
  have h71 : (f1 .GPR)[7]!.setWidth 32 = Jit.relTo a bs.length := by rw [hk1 7 (by simp), h7]
  iapply (xld_pi1 (i := 1) (a := a) (by decide) (by simp; omega) hc1 (by simpa using hr1) h31 h11
    (by simpa using h01) (by simpa using h71)) $$ Hc Hpb Bc
  iintro %f2 %⟨hc2, hr2, h12, h02, hk2⟩ Hpb Bc
  have h32 : (f2 .GPR)[3]! = j := by rw [hk2 3 (by simp), h31]
  have h72 : (f2 .GPR)[7]!.setWidth 32 = Jit.relTo a bs.length := by rw [hk2 7 (by simp), h71]
  iapply (xld_pi1 (i := 2) (a := a) (by decide) (by simp; omega) hc2 (by simpa using hr2) h32 h12
    (by simpa [Nat.add_assoc] using h02) (by simpa using h72)) $$ Hc Hpb Bc
  iintro %f3 %⟨hc3, hr3, h13, h03, hk3⟩ Hpb Bc
  have h33 : (f3 .GPR)[3]! = j := by rw [hk3 3 (by simp), h32]
  have h73 : (f3 .GPR)[7]!.setWidth 32 = Jit.relTo a bs.length := by rw [hk3 7 (by simp), h72]
  iapply (xld_pi1 (i := 3) (a := a) (by decide) (by simp; omega) hc3 (by simpa using hr3) h33 h13
    (by simpa [Nat.add_assoc] using h03) (by simpa using h73)) $$ Hc Hpb Bc
  iintro %f4 %⟨hc4, hr4, -, -, hk4⟩ Hpb Bc
  iapply K $$ %f4 %⟨hc4, by simpa using hr4, ?_⟩ Hpb [Bc]
  · intro k hk; rw [hk4 k hk, hk3 k hk, hk2 k hk, hk1 k hk]
  · unfold xldPatch
    iexact Bc

set_option maxHeartbeats 8000000 in
/-- One iteration of the patch loop at `0x40d625`: store byte `i` of `edi` at `buf[a + i]`. -/
theorem xld_pi2 {f : Regs} {j b : Addr} {cap : Nat} {bs : List Byte} {v : BitVec 32} {a i : Nat}
    (hi : i < 4) (hn : a + i < bs.length) (hcfg : Cfg f) (hrip : f .RIP = 0x40d625#64)
    (h3 : (f .GPR)[3]! = j) (h1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * i))
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 (a + i)) (h7 : (f .GPR)[7]!.setWidth 32 = v) :
    ⊢ codeAt 0x40d490#64 xldCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if i = 3 then 0x40d63d#64 else 0x40d625#64) ∧
          (f' .GPR)[1]! = BitVec.ofNat 64 (8 * (i + 1)) ∧ (f' .GPR)[0]! = BitVec.ofNat 64 (a + i + 1) ∧
          ∀ k ∈ [3, 4, 5, 7, 12, 13, 14, 15], (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (bs.set (a + i) (v.extractLsb' (8 * i) 8)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Bc K
  ihave ⟨%⟨ha1, ha2⟩, Hb, Kb⟩ := xpp_gbuf_range (p := b) (a + i) 1 (by omega) (by omega) $$ Bc
  rw [show (bs.drop (a + i)).take 1 = bytesOf 1 bs[a + i] by
    rw [xld_b1, List.take_one, List.head?_drop, List.getElem?_eq_getElem hn]; rfl]
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h3])
  all_goals try mside
  have hx7 : gpr32 f 7 = v := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  xstep Hc
  rw [hx7] at hgpr
  have hx6 : gpr32 f 6 = v := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide
  xstep Hc
  rw [hx6, h1, xld_n8 i hi] at hgpr
  have hx1 : gpr32 f 1 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h1]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [hx1] at hgpr
  xstep Hc with Hb writes (bytesOf 1 (v.extractLsb' (8 * i) 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h0])
  all_goals try (exact xld_byte v i hi)
  all_goals try pside
  all_goals try (rw [xld_byte v i hi]; pside)
  xstep Hc
  have hx1' : gpr32 f 1 = BitVec.ofNat 32 (8 * (i + 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  rw [hx1'] at hzf
  xstep Hc
  have hr' : f .RIP = if i = 3 then 0x40d63d#64 else 0x40d625#64 := by
    rw [hrip]
    have : ∀ i : Fin 4, (if BitVec.ofBool (BitVec.ofNat 32 (8 * (i.val + 1)) - 32#32 == 0) = 0#1 then
        0x40d625#64 else 0x40d63d#64) = (if i.val = 3 then 0x40d63d#64 else 0x40d625#64) := by decide
    exact this ⟨i, hi⟩
  ihave Bc := Kb $$ %(bytesOf 1 (v.extractLsb' (8 * i) 8)) %(by simp [xld_b1]) Hb
  iapply K $$ %f %⟨hcfg, hr', ?_, ?_, ?_⟩ Hpb [Bc]
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  · intro k hk
    rw [hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  · rw [xld_b1, xld_set bs (a + i) _ hn]
    iexact Bc

/-- The whole patch loop at `0x40d625`: `patchHere a`. -/
theorem xld_patch2 {f : Regs} {j b : Addr} {cap : Nat} {bs : List Byte} {a : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d625#64) (h3 : (f .GPR)[3]! = j)
    (h1 : (f .GPR)[1]! = 0#64) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 a)
    (h7 : (f .GPR)[7]!.setWidth 32 = Jit.relTo a bs.length) (ha : a + 4 ≤ bs.length) :
    ⊢ codeAt 0x40d490#64 xldCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40d63d#64 ∧ ∀ k ∈ [3, 4, 5, 7, 12, 13, 14, 15], (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xldPatch bs a) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hpb Bc K
  iapply (xld_pi2 (i := 0) (a := a) (bs := bs) (by decide) (by omega) hcfg hrip h3 (by rw [h1]; try rfl)
    (by simpa using h0) h7) $$ Hc Hpb Bc
  iintro %f1 %⟨hc1, hr1, h11, h01, hk1⟩ Hpb Bc
  have h31 : (f1 .GPR)[3]! = j := by rw [hk1 3 (by simp), h3]
  have h71 : (f1 .GPR)[7]!.setWidth 32 = Jit.relTo a bs.length := by rw [hk1 7 (by simp), h7]
  iapply (xld_pi2 (i := 1) (a := a) (by decide) (by simp; omega) hc1 (by simpa using hr1) h31 h11
    (by simpa using h01) (by simpa using h71)) $$ Hc Hpb Bc
  iintro %f2 %⟨hc2, hr2, h12, h02, hk2⟩ Hpb Bc
  have h32 : (f2 .GPR)[3]! = j := by rw [hk2 3 (by simp), h31]
  have h72 : (f2 .GPR)[7]!.setWidth 32 = Jit.relTo a bs.length := by rw [hk2 7 (by simp), h71]
  iapply (xld_pi2 (i := 2) (a := a) (by decide) (by simp; omega) hc2 (by simpa using hr2) h32 h12
    (by simpa [Nat.add_assoc] using h02) (by simpa using h72)) $$ Hc Hpb Bc
  iintro %f3 %⟨hc3, hr3, h13, h03, hk3⟩ Hpb Bc
  have h33 : (f3 .GPR)[3]! = j := by rw [hk3 3 (by simp), h32]
  have h73 : (f3 .GPR)[7]!.setWidth 32 = Jit.relTo a bs.length := by rw [hk3 7 (by simp), h72]
  iapply (xld_pi2 (i := 3) (a := a) (by decide) (by simp; omega) hc3 (by simpa using hr3) h33 h13
    (by simpa [Nat.add_assoc] using h03) (by simpa using h73)) $$ Hc Hpb Bc
  iintro %f4 %⟨hc4, hr4, -, -, hk4⟩ Hpb Bc
  iapply K $$ %f4 %⟨hc4, by simpa using hr4, ?_⟩ Hpb [Bc]
  · intro k hk; rw [hk4 k hk, hk3 k hk, hk2 k hk, hk1 k hk]
  · unfold xldPatch
    iexact Bc

end SafeJIT.X86.Sep
