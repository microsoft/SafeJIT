import SafeJIT.X86.Jit.XG.PropCode

/-! `gen_get_prop` and `gen_set_prop` (`src/x86_64/jit.c`): the inlined `patch_to` loops (two in
`gen_get_prop`, three in `gen_set_prop`): byte `i` of `edi` to `buf[a + i]` (`ecx = 8 i`,
`rax = a + i`). -/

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
def xpPB (bs : List Byte) (a : Nat) (v : BitVec 32) : Nat → List Byte
  | 0 => bs
  | i + 1 => (xpPB bs a v i).set (a + i) (v.extractLsb' (8 * i) 8)

theorem xpPB_length (bs : List Byte) (a : Nat) (v : BitVec 32) (i : Nat) :
    (xpPB bs a v i).length = bs.length := by
  induction i with
  | zero => rfl
  | succ i ih => simp [xpPB, ih]

/-- The patch loops: the function's start and code, and the loop head. -/
def xpPH : List (Addr × List Byte × Addr) :=
  [(0x40f9a0#64, xgpCode, 0x40fb53#64), (0x40f9a0#64, xgpCode, 0x40fb90#64),
   (0x40fc00#64, vsobj_xspCode, 0x40fde2#64), (0x40fc00#64, vsobj_xspCode, 0x40fe48#64),
   (0x40fc00#64, vsobj_xspCode, 0x40fe84#64)]

/-- The registers kept by the patch loops. -/
def xpKeep : List Nat := [3, 4, 5, 8, 9, 12, 13, 14, 15]

/-- The registers at the head of iteration `i` of the patch loop at `h` (after it: `h + 24`). -/
def xpPL (h : Addr) (V : Vector (BitVec 64) 16) (v : BitVec 32) (a i : Nat) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = (if i < 4 then h else h + 24#64) ∧ (f .GPR)[1]! = BitVec.ofNat 64 (8 * i) ∧
    (f .GPR)[0]! = BitVec.ofNat 64 (a + i) ∧ gpr32 f 7 = v ∧ ∀ k ∈ xpKeep, (f .GPR)[k]! = V[k]!

theorem xp_pbyte (v : BitVec 32) (i : Nat) (hi : i < 4) :
    ((v >>> BitVec.ofNat 8 (8 * i)).setWidth 64).setWidth 8 = v.extractLsb' (8 * i) 8 := by
  obtain _ | _ | _ | _ | i := i
  all_goals first | omega | (apply BitVec.eq_of_getElem_eq; intro k hk; simp <;> omega)

set_option maxHeartbeats 64000000 in
/-- One iteration of a patch loop. -/
theorem xp_pi {ca : Addr} {C : List Byte} {h : Addr} {f : Regs} {j b : Addr} {cap : Nat} {bs : List Byte}
    {V : Vector (BitVec 64) 16}
    {v : BitVec 32} {a i : Nat} {E : CoPset} {Φ : Byte → IP} (hh : (ca, C, h) ∈ xpPH)
    (hi : i < 4) (hn : a + i < bs.length) (hc : bs.length ≤ cap) (hL : xpPL h V v a i f) (h3 : V[3]! = j) :
    ⊢ codeAt ca C -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ f', ⌜xpPL h V v a (i + 1) f'⌝ -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        gbuf b cap (bs.set (a + i) (v.extractLsb' (8 * i) 8)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h1, h0, h7, hk⟩ := hL
  rw [if_pos hi] at hrip
  simp only [gpr32] at h7
  have h3' : (f .GPR)[3]! = j := by rw [hk 3 (by simp [xpKeep]), h3]
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Bc K
  ihave ⟨%w, %⟨ha1, ha2, ha3⟩, Hb, Kb⟩ := gbuf_set (p := b) (a + i) 1 (by omega) (by omega) hc $$ Bc
  have hsh : (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * i)) &&& 31#8) = BitVec.ofNat 8 (8 * i) := by
    obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  have hx1 : gpr32 f 1 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hG, h1]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  simp only [xpPH, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (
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
  rw [h1, hsh] at hgpr
  -- add $0x8,%ecx
  have hx1b : gpr32 f 1 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h1]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hx1b] at hgpr
  -- mov %sil,(%rdx,%rax,1)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 (a + i)) w]
  xstep Hc with Hb writes (bytesOf 1 (v.extractLsb' (8 * i) 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h0])
  all_goals try (exact xp_pbyte v i hi)
  all_goals try pside
  all_goals try (rw [xp_pbyte v i hi]; pside)
  -- add $0x1,%rax; cmp $0x20,%ecx; jne
  xstep Hc
  have hx1' : gpr32 f 1 = BitVec.ofNat 32 (8 * (i + 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hx1'] at hzf
  xstep Hc
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kb $$ Hb
  iapply K $$ %f %⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ Hpb [Bc]
  · rw [hrip]; obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  · simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  · intro k hk'
    rw [hgpr, ← hk k hk']
    simp only [xpKeep, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk'
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  · rw [xg_set1 bs (a + i) hn]
    iexact Bc)

/-- A patch loop from iteration `i` (`k = 4 - i` left) to its exit. -/
theorem xp_ploop {ca : Addr} {C : List Byte} {h : Addr} {j b : Addr} {cap : Nat} {bs : List Byte}
    {V : Vector (BitVec 64) 16}
    {v : BitVec 32} {a : Nat} {E : CoPset} {Φ : Byte → IP} (hh : (ca, C, h) ∈ xpPH)
    (hn : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) (h3 : V[3]! = j) :
    ∀ (k i : Nat) (f : Regs), i + k = 4 → xpPL h V v a i f →
      ⊢ codeAt ca C -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xpPB bs a v i) -∗
        (∀ f', ⌜xpPL h V v a 4 f'⌝ -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xpPB bs a v 4) -∗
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
    iapply xp_pi (bs := xpPB bs a v i) hh (by omega) (by rw [xpPB_length]; omega)
      (by rw [xpPB_length]; omega) hL h3 $$ Hc Hpb Bc
    iintro %f' %hL' Hpb Bc
    rw [show (xpPB bs a v i).set (a + i) (v.extractLsb' (8 * i) 8) = xpPB bs a v (i + 1) from rfl]
    iapply ih (i + 1) f' (by omega) hL' $$ Hc Hpb Bc K

theorem xp_patchTo (a t : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.patchTo a t) i s).2 = { s with buf := xpPB s.buf a (Jit.relTo a t) 4 } := rfl

/-- A patch loop as a `patchHere`, on the builder's buffer. -/
theorem xp_patch {ca : Addr} {C : List Byte} {h : Addr} {e : XGEnv} {Φ : Byte → IP} {E : CoPset}
    {N : Nat} {f : Regs} {s : Jit.JS} {c : Addr} {nz : Nat} (hh : (ca, C, h) ∈ xpPH)
    (hcfg : Cfg f) (hrip : f .RIP = h) (h3 : (f .GPR)[3]! = e.j)
    (h1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * 0)) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 (nz + 0))
    (h7 : gpr32 f 7 = Jit.relTo nz s.buf.length) (hnz : nz + 4 ≤ s.buf.length) :
    ⊢ codeAt ca C -∗ xgW e N c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = h + 24#64 ∧ ∀ k ∈ xpKeep, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgW e N c (Jit.jexec (Jit.patchHere nz) e.i s).2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW K
  ihave ⟨Hs, Hos, HB, Cl⟩ := xgW_buf0 $$ HW
  unfold xjBuf
  icases HB with ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩
  ihave ⟨%rest, %hr, Bo⟩ := (show gbuf b cap s.buf ⊢ iprop(∃ rest : List Byte,
    ⌜s.buf.length ≤ cap ∧ cap ≤ s.buf.length + rest.length⌝ ∗ oldBlk b (s.buf ++ rest)) by
      unfold gbuf; exact .rfl) $$ Bc
  ihave Bc : gbuf b cap s.buf $$ [Bo]
  · unfold gbuf; iexists rest; isplitr; · ipureintro; exact hr
    iexact Bo
  have hP := xp_ploop (E := E) (Φ := Φ) (b := b) (V := f .GPR) (v := Jit.relTo nz s.buf.length) hh hnz hr.1
    (h3.trans rfl) 4 0 f rfl
    ⟨hcfg, by rw [if_pos (by decide)]; exact hrip, h1, h0, h7, fun _ _ => rfl⟩
  rw [show xpPB s.buf nz (Jit.relTo nz s.buf.length) 0 = s.buf from rfl] at hP
  iapply hP $$ Hc Hpb Bc
  iintro %f' %⟨hcfg', hrip', -, -, -, hk'⟩ Hpb Bc
  rw [show (Jit.jexec (Jit.patchHere nz) e.i s).2 =
    { s with buf := xpPB s.buf nz (Jit.relTo nz s.buf.length) 4 } from rfl]
  iapply K $$ %f' %⟨hcfg', by simpa using hrip', hk'⟩ [Cl Hs Hos Hpb Hlen Hcap Bc]
  iapply Cl $$ %_ %(by rw [xpPB_length]; exact Nat.le_refl _) Hs Hos
  iexists b, cap
  rw [xpPB_length]
  isplitr
  · ipureintro; exact ⟨hc1, hc2⟩
  iframe Hpb Hlen Hcap Bc

end SafeJIT.X86.Sep
