import SafeJIT.X86.Jit.XG.RetZero

/-! `gen_return` (`src/x86_64/jit.c`): the inlined `patch_to` loop (`0x40f22c`): byte `i` of
`r12d` to `buf[a + i]`; a copy of the one of `canon_nan`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The buffer after the first `i` bytes of the patch. -/
def xgrPB (bs : List Byte) (a : Nat) (v : BitVec 32) : Nat → List Byte
  | 0 => bs
  | i + 1 => (xgrPB bs a v i).set (a + i) (v.extractLsb' (8 * i) 8)

theorem xgrPB_length (bs : List Byte) (a : Nat) (v : BitVec 32) (i : Nat) :
    (xgrPB bs a v i).length = bs.length := by
  induction i with
  | zero => rfl
  | succ i ih => simp [xgrPB, ih]

/-- The registers at the head of iteration `i` of the patch loop (after it: `0x40f247`). -/
def xgrPL (V : Vector (BitVec 64) 16) (v : BitVec 32) (a i : Nat) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = (if i < 4 then 0x40f22c#64 else 0x40f247#64) ∧ (f .GPR)[5]! = BitVec.ofNat 64 (8 * i) ∧
    (f .GPR)[0]! = BitVec.ofNat 64 (a + i) ∧ gpr32 f 12 = v ∧ ∀ k ∈ [3, 4, 12, 13, 14, 15], (f .GPR)[k]! = V[k]!

theorem xgr_n8 (i : Nat) (hi : i < 4) :
    (BitVec.ofNat 64 (8 * i)).setWidth 8 &&& 31#8 = BitVec.ofNat 8 (8 * i) := by
  obtain _ | _ | _ | _ | i := i <;> first | decide | omega

theorem xgr_byte (v : BitVec 32) (i : Nat) (hi : i < 4) :
    ((v >>> BitVec.ofNat 8 (8 * i)).setWidth 64).setWidth 8 = v.extractLsb' (8 * i) 8 := by
  obtain _ | _ | _ | _ | i := i
  all_goals first | omega | (apply BitVec.eq_of_getElem_eq; intro k hk; simp <;> omega)

set_option maxHeartbeats 16000000 in
/-- One iteration of the patch loop at `0x40f22c`. -/
theorem xgr_pi {f : Regs} {j b : Addr} {cap : Nat} {bs : List Byte} {V : Vector (BitVec 64) 16}
    {v : BitVec 32} {a i : Nat} {E : CoPset} {Φ : Byte → IP}
    (hi : i < 4) (hn : a + i < bs.length) (hc : bs.length ≤ cap) (hL : xgrPL V v a i f) (h3 : V[3]! = j) :
    ⊢ codeAt 0x40f190#64 xgrCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ f', ⌜xgrPL V v a (i + 1) f'⌝ -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        gbuf b cap (bs.set (a + i) (v.extractLsb' (8 * i) 8)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h5, h0, h6, hk⟩ := hL
  rw [if_pos hi] at hrip
  simp only [gpr32] at h6
  have h3' : (f .GPR)[3]! = j := by rw [hk 3 (by simp), h3]
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Bc K
  ihave ⟨%w, %⟨ha1, ha2, ha3⟩, Hb, Kb⟩ := gbuf_set (p := b) (a + i) 1 (by omega) (by omega) hc $$ Bc
  -- mov %ebp,%ecx
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hG, h5]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hx5] at hgpr
  -- mov 0x8(%rbx),%rdx
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try mside
  -- mov %r12d,%esi
  have hx6 : gpr32 f 12 = v := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  xstep Hc
  rw [hx6] at hgpr
  -- add $0x8,%ebp
  have hx5b : gpr32 f 5 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h5]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hx5b] at hgpr
  -- shr %cl,%esi
  have hx7 : gpr32 f 6 = v := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx7] at hgpr
  have hsh : (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 (8 * i))) &&& 31#8) =
      BitVec.ofNat 8 (8 * i) := by
    obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  rw [hsh] at hgpr
  -- mov %sil,(%rdx,%rax,1)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 (a + i)) w]
  xstep Hc with Hb writes (bytesOf 1 (v.extractLsb' (8 * i) 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h0])
  all_goals try (exact xgr_byte v i hi)
  all_goals try pside
  all_goals try (rw [xgr_byte v i hi]; pside)
  -- add $0x1,%rax; cmp $0x20,%ebp; jne
  xstep Hc
  have hx5' : gpr32 f 5 = BitVec.ofNat 32 (8 * (i + 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hx5'] at hzf
  xstep Hc
  have hr' : f .RIP = if i + 1 < 4 then 0x40f22c#64 else 0x40f247#64 := by
    rw [hrip]; obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kb $$ Hb
  iapply K $$ %f %⟨hcfg, hr', ?_, ?_, ?_, ?_⟩ Hpb [Bc]
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  · simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  · intro k hk'
    rw [hgpr, ← hk k hk']
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk'
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  · rw [xg_set1 bs (a + i) hn]
    iexact Bc

/-- The patch loop from iteration `i` (`k = 4 - i` left) to `0x40f247`. -/
theorem xgr_ploop {j b : Addr} {cap : Nat} {bs : List Byte} {V : Vector (BitVec 64) 16}
    {v : BitVec 32} {a : Nat} {E : CoPset} {Φ : Byte → IP}
    (hn : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) (h3 : V[3]! = j) :
    ∀ (k i : Nat) (f : Regs), i + k = 4 → xgrPL V v a i f →
      ⊢ codeAt 0x40f190#64 xgrCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xgrPB bs a v i) -∗
        (∀ f', ⌜xgrPL V v a 4 f'⌝ -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xgrPB bs a v 4) -∗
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
    iapply xgr_pi (bs := xgrPB bs a v i) (by omega) (by rw [xgrPB_length]; omega)
      (by rw [xgrPB_length]; omega) hL h3 $$ Hc Hpb Bc
    iintro %f' %hL' Hpb Bc
    rw [show (xgrPB bs a v i).set (a + i) (v.extractLsb' (8 * i) 8) = xgrPB bs a v (i + 1) from rfl]
    iapply ih (i + 1) f' (by omega) hL' $$ Hc Hpb Bc K

end SafeJIT.X86.Sep
