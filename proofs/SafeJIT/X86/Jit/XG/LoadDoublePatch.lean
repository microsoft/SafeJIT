import SafeJIT.X86.Jit.XG.LoadDoubleLoop
import SafeJIT.X86.Jit.XG.VsArithCommon

/-! `load_double` (`src/x86_64/jit.c`): the two inlined `patch_here` loops (`0x40f3af`,
`0x40f405`): byte `i` of `edi` to `buf[a + i]`, counter `ecx`, index `rax`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The registers at the head of iteration `i` of the patch loop at `A` (after it: `A + 0x18`). -/
def xldPL (A : Addr) (V : Vector (BitVec 64) 16) (v : BitVec 32) (a i : Nat) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = (if i < 4 then A else A + 0x18#64) ∧ (f .GPR)[1]! = BitVec.ofNat 64 (8 * i) ∧
    (f .GPR)[0]! = BitVec.ofNat 64 (a + i) ∧ gpr32 f 7 = v ∧
    ∀ k ∈ [3, 4, 5, 12, 13, 14, 15], (f .GPR)[k]! = V[k]!

set_option maxHeartbeats 16000000 in
/-- One iteration of a patch loop. -/
theorem xld_pi {f : Regs} {j b : Addr} {cap : Nat} {bs : List Byte} {V : Vector (BitVec 64) 16}
    {v : BitVec 32} {a i : Nat} {E : CoPset} {Φ : Byte → IP} {A : Addr}
    (hA : A = 0x40f3af#64 ∨ A = 0x40f405#64)
    (hi : i < 4) (hn : a + i < bs.length) (hc : bs.length ≤ cap) (hL : xldPL A V v a i f) (h3 : V[3]! = j) :
    ⊢ codeAt 0x40f2c0#64 xldCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ f', ⌜xldPL A V v a (i + 1) f'⌝ -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        gbuf b cap (bs.set (a + i) (v.extractLsb' (8 * i) 8)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h1, h0, h7, hk⟩ := hL
  rw [if_pos hi] at hrip
  simp only [gpr32] at h7
  have h3' : (f .GPR)[3]! = j := by rw [hk 3 (by simp), h3]
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Bc K
  ihave ⟨%w, %⟨ha1, ha2, ha3⟩, Hb, Kb⟩ := gbuf_set (p := b) (a + i) 1 (by omega) (by omega) hc $$ Bc
  rcases hA with hA | hA <;> rw [hA] at hrip
  all_goals
    -- mov 0x8(%rbx),%rdx
    rw [ptsN_eq_bytes 8 (j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (first | rw [h3'] | (xreg; rw [h3']))
    all_goals try mside
    -- mov %edi,%esi
    have hx7 : gpr32 f 7 = v := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
    xstep Hc
    rw [hx7] at hgpr
    -- shr %cl,%esi
    have hx6 : gpr32 f 6 = v := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx6] at hgpr
    have hsh : (BitVec.setWidth 8 (G0[1]!) &&& 31#8) = BitVec.ofNat 8 (8 * i) := by
      rw [h1]; exact vsarith_n8 i hi
    try rw [hsh] at hgpr
    -- add $0x8,%ecx
    have hx1 : gpr32 f 1 = BitVec.ofNat 32 (8 * i) := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h1]
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    xstep Hc
    rw [hx1] at hgpr
    -- mov %sil,(%rdx,%rax,1)
    rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 (a + i)) w]
    xstep Hc with Hb writes (bytesOf 1 (v.extractLsb' (8 * i) 8))
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    all_goals try (rw [h0])
    all_goals try (rw [hsh])
    all_goals try (exact vsarith_byte v i hi)
    all_goals try pside
    all_goals try (rw [vsarith_byte v i hi]; pside)
    -- add $0x1,%rax; cmp $0x20,%ecx; jne
    xstep Hc
    have hx1' : gpr32 f 1 = BitVec.ofNat 32 (8 * (i + 1)) := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    xstep Hc
    rw [hx1'] at hzf
    xstep Hc
    have hr' : f .RIP = if i + 1 < 4 then A else A + 0x18#64 := by
      rw [hrip, hA]; obtain _ | _ | _ | _ | i := i <;> first | decide | omega
    ihave Hb := ptsN_of_bytes $$ Hb
    ihave Bc := Kb $$ Hb
    iapply K $$ %f %⟨hcfg, hr', ?_, ?_, ?_, ?_⟩ Hpb [Bc]
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    · simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
    · intro k hk'
      rw [hgpr, ← hk k hk']
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk'
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    · rw [xg_set1 bs (a + i) hn]
      iexact Bc

/-- A patch loop from iteration `i` (`k = 4 - i` left) to `A + 0x18`. -/
theorem xld_ploop {j b : Addr} {cap : Nat} {bs : List Byte} {V : Vector (BitVec 64) 16}
    {v : BitVec 32} {a : Nat} {E : CoPset} {Φ : Byte → IP} {A : Addr}
    (hA : A = 0x40f3af#64 ∨ A = 0x40f405#64)
    (hn : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) (h3 : V[3]! = j) :
    ∀ (k i : Nat) (f : Regs), i + k = 4 → xldPL A V v a i f →
      ⊢ codeAt 0x40f2c0#64 xldCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (vsarithPB bs a v i) -∗
        (∀ f', ⌜xldPL A V v a 4 f'⌝ -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (vsarithPB bs a v 4) -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i f hik hL
    obtain rfl : i = 4 := by omega
    iintro #Hc Hpb Bc K
    iapply K $$ %f %hL Hpb Bc
  | succ k ih =>
    intro i f hik hL
    iintro #Hc Hpb Bc K
    iapply xld_pi (bs := vsarithPB bs a v i) hA (by omega) (by rw [vsarithPB_length]; omega)
      (by rw [vsarithPB_length]; omega) hL h3 $$ Hc Hpb Bc
    iintro %f' %hL' Hpb Bc
    rw [show (vsarithPB bs a v i).set (a + i) (v.extractLsb' (8 * i) 8) = vsarithPB bs a v (i + 1) from rfl]
    iapply ih (i + 1) f' (by omega) hL' $$ Hc Hpb Bc K

end SafeJIT.X86.Sep
