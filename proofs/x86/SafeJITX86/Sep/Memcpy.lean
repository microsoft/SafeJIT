/-
`memcpy` (at `0x410660`, `src/libc/string.c`) in the separation logic: it reads
the source and overwrites the (owned) destination with it.

    410660: mov    %rdi,%rax
    410663: test   %rdx,%rdx
    410666: je     410682
    410668: xor    %ecx,%ecx
    41066a: nopw   0x0(%rax,%rax,1)
    410670: movzbl (%rsi,%rcx,1),%r8d
    410675: mov    %r8b,(%rax,%rcx,1)
    410679: add    $0x1,%rcx
    41067d: cmp    %rcx,%rdx
    410680: jne    410670
    410682: ret

The loop is by induction on the bytes left (`memcpy_loop`); after `i` iterations the
destination holds `bs.take i ++ ds.drop i`.  The source and destination do not
overlap since the destination is owned.
-/
import SafeJITX86.Sep.StepTac
import SafeJITX86.Bridges

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def memcpyCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x48, 0x85, 0xd2, 0x74, 0x1a, 0x31, 0xc9, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x44, 0x0f, 0xb6, 0x04, 0x0e, 0x44, 0x88, 0x04, 0x08, 0x48, 0x83, 0xc1, 0x01, 0x48, 0x39, 0xca,
   0x75, 0xee, 0xc3]

theorem vector_set!_18 {α : Type} {n : Nat} (v : Vector α n) (r a b c : α) :
    (((v.set! 8 r).set! 1 a).set! 8 b).set! 1 c = (v.set! 8 b).set! 1 c := by
  ext j hj; by_cases e1 : 1 = j <;> by_cases e8 : 8 = j <;> simp [e1, e8]

theorem vector_set!_8_same {α : Type} [Inhabited α] (v : Vector α 16) (a x : α) :
    ((v.set! 0 a).set! 8 v[8]!).set! 1 x = (v.set! 0 a).set! 1 x := by
  ext j hj
  by_cases e : j = 8
  · subst e; simp
  · by_cases e1 : 1 = j <;> by_cases e0 : 0 = j <;> simp [e0, e1, Ne.symm e]

theorem vector_set!_1_same {α : Type} [Inhabited α] (v : Vector α 16) (a : α) :
    (v.set! 0 a).set! 1 v[1]! = v.set! 0 a := by
  ext j hj
  by_cases e : j = 1
  · subst e; simp
  · by_cases e0 : 0 = j <;> simp [e0, Ne.symm e]

theorem ofBool_sub_eq_zero {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofBool (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = 0#1) ↔ a ≠ b := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      omega
    simp only [h, ne_eq, not_false_eq_true, iff_true]
    rw [show (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = false from beq_eq_false_iff_ne.2 this]
    rfl

/-- The destination after copying byte `i`. -/
theorem take_drop_set {bs ds : List Byte} {i : Nat} (hl : ds.length = bs.length) (hi : i < bs.length) :
    (bs.take i ++ ds.drop i).set i (bs.getD i 0) = bs.take (i + 1) ++ ds.drop (i + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_set, List.length_append, List.length_take, List.length_drop] at h1
    rw [List.getElem_set]
    split
    · subst_vars
      rw [List.getElem_append_left (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, hi]
    · rename_i hne
      by_cases hj : j < i
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_drop, List.length_take]
        congr 1; omega

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {bs ds : List Byte} {dq dq' : DFrac}
  {pm pd pm' : Perm} {Gr : Vector (BitVec 64) 16}

/-- `memcpy`'s continuation: at `ra` with the destination holding `bs`, RAX = RDI,
RSP popped, RCX and R8 clobbered. -/
abbrev memcpyK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (bs : List Byte) (dq dq' : DFrac)
    (pm pd pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r1 r8 : BitVec 64,
      f' .GPR = ((((Gr.set! 0 Gr[7]!).set! 8 r8).set! 1 r1).set! 4 (sp + 8))⌝ -∗
    bytesQ Gr[6]! dq pm bs -∗ bytesAt Gr[7]! pd bs -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

theorem memcpy_exit (hsp : Gr[4]! = sp) (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x410682#64) (r1 r8 : BitVec 64)
    (hgpr : f .GPR = ((Gr.set! 0 Gr[7]!).set! 8 r8).set! 1 r1) :
    ⊢ codeAt 0x410660#64 memcpyCode -∗ bytesQ Gr[6]! dq pm bs -∗ bytesAt Gr[7]! pd bs -∗
      bytesQ sp dq' pm' (qword ra) -∗ memcpyK E Φ sp ra bs dq dq' pm pd pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hd Hr HK
  subst hsp
  xstep Hc with Hr (v := ra)
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  iapply HK $$ %f %⟨hcfg, hrip, r1, r8, hgpr⟩ Hs Hd Hr

/-- The loop at `0x410670`, from RCX = `i`. -/
abbrev memcpyLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (bs ds : List Byte) (dq dq' : DFrac)
    (pm pd pm' : Perm) (Gr : Vector (BitVec 64) 16) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x410670#64 → ∀ r : BitVec 64,
    f .GPR = ((Gr.set! 0 Gr[7]!).set! 8 r).set! 1 (BitVec.ofNat 64 i) →
    ⊢ codeAt 0x410660#64 memcpyCode -∗ bytesQ Gr[6]! dq pm bs -∗
      bytesAt Gr[7]! pd (bs.take i ++ ds.drop i) -∗ bytesQ sp dq' pm' (qword ra) -∗
      memcpyK E Φ sp ra bs dq dq' pm pd pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem memcpy_iter (hlen : Gr[2]!.toNat = bs.length) (hdl : ds.length = bs.length)
    (hsp : Gr[4]! = sp) (hpr : pm.r = true) (hpd : pd.r = true ∧ pd.w = true) (hpr' : pm'.r = true)
    (hcan : ∀ i < bs.length, Canonical (Gr[6]! + BitVec.ofNat 64 i) ∧
      Canonical (Gr[7]! + BitVec.ofNat 64 i))
    (i : Nat) (hi : i < bs.length)
    (hnext : i + 1 < bs.length → memcpyLoop E Φ sp ra bs ds dq dq' pm pd pm' Gr (i + 1)) :
    memcpyLoop E Φ sp ra bs ds dq dq' pm pd pm' Gr i := by
  intro f hcfg hrip r hgpr
  have hlt : bs.length < 2 ^ 64 := hlen ▸ Gr[2]!.isLt
  iintro #Hc Hs Hd Hr HK
  -- movzbl (%rsi,%rcx,1),%r8d
  xstep Hc with Hs (v := bs.getD i 0)
  · exact (hcan i hi).1
  · exact hdat.load1 hi
  · exact hdat.readable hfit hpr hi
  -- mov %r8b,(%rax,%rcx,1)
  xstep Hc with Hd writes (bs.take (i + 1) ++ ds.drop (i + 1))
  · exact (hcan i hi).2
  · exact hdat.readable hfit hpd.1 (by simp; omega)
  · exact hdat.writable hfit hpd.2 (by simp; omega)
  · exact writes_store1 (by simp; omega) _
  · rw [← take_drop_set hdl hi]
    exact hdat.store1 (by simp; omega) (by simp; omega) _
  · simp; omega
  -- add $0x1,%rcx; cmp %rcx,%rdx; jne 410670
  xstep Hc
  xstep Hc
  xstep Hc
  rw [vector_set!_18] at hgpr
  have h2 : Gr[2]! = BitVec.ofNat 64 bs.length := by rw [← hlen]; simp
  rw [h2] at hrip
  by_cases hl : i + 1 = bs.length
  · rw [if_neg fun h => (ofBool_sub_eq_zero hlt (by omega)).1 h hl.symm] at hrip
    have hb : bs.take (i + 1) ++ ds.drop (i + 1) = bs := by
      rw [hl, List.take_length, List.drop_of_length_le (by omega), List.append_nil]
    rw [hb]
    iapply (memcpy_exit hsp hpr' hcfg hrip _ _ hgpr) $$ Hc Hs Hd Hr HK
  · rw [if_pos ((ofBool_sub_eq_zero hlt (by omega)).2 (Ne.symm hl))] at hrip
    iapply (hnext (by omega) f hcfg hrip _ hgpr) $$ Hc Hs Hd Hr HK

theorem memcpy_loop (hlen : Gr[2]!.toNat = bs.length) (hdl : ds.length = bs.length)
    (hsp : Gr[4]! = sp) (hpr : pm.r = true) (hpd : pd.r = true ∧ pd.w = true) (hpr' : pm'.r = true)
    (hcan : ∀ i < bs.length, Canonical (Gr[6]! + BitVec.ofNat 64 i) ∧
      Canonical (Gr[7]! + BitVec.ofNat 64 i)) :
    ∀ k i, i + k + 1 = bs.length → memcpyLoop E Φ sp ra bs ds dq dq' pm pd pm' Gr i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact memcpy_iter hlen hdl hsp hpr hpd hpr' hcan i (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact memcpy_iter hlen hdl hsp hpr hpd hpr' hcan i (by omega) fun _ => ih (i + 1) (by omega)

end

/-- **`memcpy`.** Called with destination RDI (owned, readable and writable, holding
`ds`), source RSI (holding `bs`, any fraction, readable), length RDX = `bs.length`, and
the return address `ra` on the stack, `memcpy` returns to `ra` with the destination
holding `bs`, RAX = RDI, RSP popped, RCX and R8 clobbered, and the other
general-purpose registers unchanged. -/
theorem memcpy_spec {E : CoPset} {Φ : Byte → IP} {bs ds : List Byte} {ra : Addr} {dq dq' : DFrac}
    {pm pd pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410660#64)
    (hlen : (f .GPR)[2]!.toNat = bs.length) (hdl : ds.length = bs.length)
    (hpr : pm.r = true) (hpd : pd.r = true ∧ pd.w = true) (hpr' : pm'.r = true)
    (hcan : ∀ i < bs.length, Canonical ((f .GPR)[6]! + BitVec.ofNat 64 i) ∧
      Canonical ((f .GPR)[7]! + BitVec.ofNat 64 i)) :
    ⊢ codeAt 0x410660#64 memcpyCode -∗ bytesQ (f .GPR)[6]! dq pm bs -∗
      bytesAt (f .GPR)[7]! pd ds -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      memcpyK E Φ (f .GPR)[4]! ra bs dq dq' pm pd pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  have hloop := memcpy_loop (E := E) (Φ := Φ) (ra := ra) (dq := dq) (dq' := dq')
    hlen hdl (rfl : Gr[4]! = _) hpr hpd hpr' hcan
  have hlt : bs.length < 2 ^ 64 := hlen ▸ Gr[2]!.isLt
  iintro #Hc Hs Hd Hr HK
  -- mov %rdi,%rax; test %rdx,%rdx; je 410682
  xstep Hc
  xstep Hc
  xstep Hc
  by_cases h0 : bs.length = 0
  · have hz : Gr[2]! = 0 := BitVec.eq_of_toNat_eq (by rw [hlen, h0]; rfl)
    rw [hz, if_pos (by decide)] at hrip
    have hb : ds = bs := by
      rw [List.eq_nil_of_length_eq_zero h0, List.eq_nil_of_length_eq_zero (hdl.trans h0)]
    rw [hb]
    iapply (memcpy_exit rfl hpr' hcfg hrip _ _
      (by rw [hgpr, vector_set!_8_same, vector_set!_1_same])) $$ Hc Hs Hd Hr HK
  have hz : Gr[2]! ≠ 0 := fun h => h0 (by rw [← hlen, h]; rfl)
  rw [if_neg (by rw [show (Gr[2]! == 0) = false from beq_eq_false_iff_ne.2 hz]; decide)] at hrip
  -- xor %ecx,%ecx; nopw 0x0(%rax,%rax,1)
  xstep Hc
  xstep Hc
  iapply (hloop (bs.length - 1) 0 (by omega) f hcfg hrip _ (by rw [hgpr, vector_set!_8_same]))
    $$ Hc Hs [Hd] Hr HK
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  iexact Hd

end SafeJIT.X86.Sep
