/-
`memset` (at `0x4106d0`, `src/libc/string.c`) in the separation logic: it fills the
(owned) destination with the low byte of RSI.

    4106d0: mov    %rdi,%rax
    4106d3: mov    %rdi,%rcx
    4106d6: lea    (%rdx,%rdi,1),%rdi
    4106da: mov    %esi,%r8d
    4106dd: test   %rdx,%rdx
    4106e0: je     410710
    4106e2: mov    %rdi,%rdx
    4106e5: sub    %rax,%rdx
    4106e8: and    $0x1,%edx
    4106eb: je     410700
    4106ed: lea    0x1(%rax),%rcx
    4106f1: mov    %sil,(%rax)
    4106f4: cmp    %rdi,%rcx
    4106f7: je     410711
    4106f9: nopl   0x0(%rax)
    410700: mov    %r8b,(%rcx)
    410703: add    $0x2,%rcx
    410707: mov    %r8b,-0x1(%rcx)
    41070b: cmp    %rdi,%rcx
    41070e: jne    410700
    410710: ret
    410711: ret

An odd length peels off the first byte; the loop then stores two bytes per iteration.
-/
import SafeJITX86.Sep.Memcpy
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `memset`, `0x4106d0`–`0x410712`. -/
def memsetCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x48, 0x89, 0xf9, 0x48, 0x8d, 0x3c, 0x3a, 0x41, 0x89, 0xf0, 0x48, 0x85, 0xd2,
   0x74, 0x2e, 0x48, 0x89, 0xfa, 0x48, 0x29, 0xc2, 0x83, 0xe2, 0x01, 0x74, 0x13, 0x48, 0x8d, 0x48,
   0x01, 0x40, 0x88, 0x30, 0x48, 0x39, 0xf9, 0x74, 0x18, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x44, 0x88, 0x01, 0x48, 0x83, 0xc1, 0x02, 0x44, 0x88, 0x41, 0xff, 0x48, 0x39, 0xf9, 0x75, 0xf0,
   0xc3, 0xc3]


theorem rep_drop_set {bs : List Byte} {c : Byte} {i : Nat} (hi : i < bs.length) :
    (List.replicate i c ++ bs.drop i).set i c = List.replicate (i + 1) c ++ bs.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.set_cons_zero, List.replicate_succ', List.append_assoc]
  rfl

theorem mset_byte (w : BitVec 64) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 w)) = w.extractLsb' 0 8 := by
  bv_decide

theorem and_one_beq_zero (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 1#32 == 0) = decide (w.toNat % 2 = 0) := by
  have : (BitVec.setWidth 32 w &&& 1#32).toNat = w.toNat % 2 := by
    simp [BitVec.toNat_and, Nat.and_one_is_mod]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← this]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)

/-- Proves equalities of register files built by `Vector.set!` at the registers
`memset` touches. -/
macro "vset_ext" : tactic => `(tactic| (
  ext j hj
  simp only [Vector.getElem_set! hj]
  repeat' split
  all_goals (try subst j)
  all_goals first | rfl | omega | simp))

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {bs : List Byte} {dq' : DFrac}
  {pd pm' : Perm} {Gr : Vector (BitVec 64) 16}

/-- `memset`'s continuation: at `ra` with the `n` destination bytes all set to the low
byte of RSI, RAX = RDI, RSP popped, RCX, RDX, RDI and R8 clobbered. -/
abbrev memsetK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (dq' : DFrac)
    (pd pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r1 r2 r7 r8 : BitVec 64,
      f' .GPR = (((((Gr.set! 0 Gr[7]!).set! 1 r1).set! 2 r2).set! 7 r7).set! 8 r8).set! 4 (sp + 8)⌝ -∗
    bytesAt Gr[7]! pd (List.replicate n (Gr[6]!.extractLsb' 0 8)) -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

theorem memset_exit (n : Nat) (hsp : Gr[4]! = sp) (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x410710#64 ∨ f .RIP = 0x410711#64) (r1 r2 r7 r8 : BitVec 64)
    (hgpr : f .GPR = ((((Gr.set! 0 Gr[7]!).set! 1 r1).set! 2 r2).set! 7 r7).set! 8 r8) :
    ⊢ codeAt 0x4106d0#64 memsetCode -∗
      bytesAt Gr[7]! pd (List.replicate n (Gr[6]!.extractLsb' 0 8)) -∗
      bytesQ sp dq' pm' (qword ra) -∗ memsetK E Φ sp ra n dq' pd pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hd Hr HK
  subst hsp
  rcases hrip with hrip | hrip
  · xstep Hc with Hr (v := ra)
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f %⟨hcfg, hrip, r1, r2, r7, r8, hgpr⟩ Hd Hr
  · xstep Hc with Hr (v := ra)
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f %⟨hcfg, hrip, r1, r2, r7, r8, hgpr⟩ Hd Hr

/-- The register file in `memset`'s loop at `0x410700`, at byte `i`. -/
abbrev msetG (Gr : Vector (BitVec 64) 16) (r2 : BitVec 64) (i : Nat) : Vector (BitVec 64) 16 :=
  ((((Gr.set! 0 Gr[7]!).set! 7 (Gr[2]! + Gr[7]!)).set! 8
    (BitVec.setWidth 64 (BitVec.setWidth 32 Gr[6]!))).set! 2 r2).set! 1 (Gr[7]! + BitVec.ofNat 64 i)

/-- The loop at `0x410700`, at byte `i`. -/
abbrev msetLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (bs : List Byte) (dq' : DFrac)
    (pd pm' : Perm) (Gr : Vector (BitVec 64) 16) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x410700#64 → ∀ r2 : BitVec 64, f .GPR = msetG Gr r2 i →
    ⊢ codeAt 0x4106d0#64 memsetCode -∗
      bytesAt Gr[7]! pd (List.replicate i (Gr[6]!.extractLsb' 0 8) ++ bs.drop i) -∗
      bytesQ sp dq' pm' (qword ra) -∗ memsetK E Φ sp ra bs.length dq' pd pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem memset_iter (hlen : Gr[2]!.toNat = bs.length) (hsp : Gr[4]! = sp)
    (hpd : pd.r = true ∧ pd.w = true) (hpr' : pm'.r = true) (i : Nat) (hi : i + 2 ≤ bs.length)
    (hnext : i + 2 < bs.length → msetLoop E Φ sp ra bs dq' pd pm' Gr (i + 2)) :
    msetLoop E Φ sp ra bs dq' pd pm' Gr i := by
  intro f hcfg hrip r2 hgpr
  have hlt : bs.length < 2 ^ 64 := hlen ▸ Gr[2]!.isLt
  iintro #Hc Hd Hr HK
  -- mov %r8b,(%rcx)
  xstep Hc with Hd writes (List.replicate (i + 1) (Gr[6]!.extractLsb' 0 8) ++ bs.drop (i + 1))
  · exact (huser i (by simp; omega)).canonical
  · exact hdat.readable hfit hpd.1 (by simp; omega)
  · exact hdat.writable hfit hpd.2 (by simp; omega)
  · exact writes_store1 (by simp; omega) _
  · rw [mset_byte, ← rep_drop_set (by omega)]
    exact hdat.store1 (by simp; omega) (by simp; omega) _
  · simp; omega
  -- add $0x2,%rcx; mov %r8b,-0x1(%rcx)
  xstep Hc
  have ha : Gr[7]! + BitVec.ofNat 64 i + 2#64 + 18446744073709551615#64 =
      Gr[7]! + BitVec.ofNat 64 (i + 1) := by
    rw [show BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1#64 from BitVec.ofNat_add ..]
    bv_decide
  xstep Hc with Hd writes (List.replicate (i + 2) (Gr[6]!.extractLsb' 0 8) ++ bs.drop (i + 2))
  all_goals try rw [ha]
  · exact (huser (i + 1) (by simp; omega)).canonical
  · exact hdat.readable hfit hpd.1 (by simp; omega)
  · exact hdat.writable hfit hpd.2 (by simp; omega)
  · exact writes_store1 (by simp; omega) _
  · rw [mset_byte, ← rep_drop_set (by omega)]
    exact hdat.store1 (by simp; omega) (by simp; omega) _
  · simp; omega
  -- cmp %rdi,%rcx; jne 410700
  xstep Hc
  xstep Hc
  have h2 : Gr[2]! = BitVec.ofNat 64 bs.length := by rw [← hlen]; simp
  have hc : Gr[7]! + BitVec.ofNat 64 i + 2#64 = Gr[7]! + BitVec.ofNat 64 (i + 2) := by
    rw [show BitVec.ofNat 64 (i + 2) = BitVec.ofNat 64 i + 2#64 from BitVec.ofNat_add ..]
    bv_decide
  have hd : Gr[7]! + BitVec.ofNat 64 (i + 2) - (Gr[2]! + Gr[7]!) =
      BitVec.ofNat 64 (i + 2) - BitVec.ofNat 64 bs.length := by
    rw [h2]; bv_decide
  rw [hc, hd] at hrip
  rw [hc] at hgpr
  by_cases hl : i + 2 = bs.length
  · rw [if_neg fun h => (ofBool_sub_eq_zero (a := i + 2) (b := bs.length) (by omega) hlt).1 h hl] at hrip
    have hb : List.replicate (i + 2) (Gr[6]!.extractLsb' 0 8) ++ bs.drop (i + 2) =
        List.replicate bs.length (Gr[6]!.extractLsb' 0 8) := by
      rw [hl, List.drop_of_length_le (by omega), List.append_nil]
    rw [hb]
    iapply (memset_exit bs.length hsp hpr' hcfg (.inl hrip) (Gr[7]! + BitVec.ofNat 64 (i + 2)) r2
      (Gr[2]! + Gr[7]!) (BitVec.setWidth 64 (BitVec.setWidth 32 Gr[6]!))
      (by rw [hgpr]; vset_ext)) $$ Hc Hd Hr HK
  · rw [if_pos ((ofBool_sub_eq_zero (a := i + 2) (b := bs.length) (by omega) hlt).2 hl)] at hrip
    iapply (hnext (by omega) f hcfg hrip r2 hgpr) $$ Hc Hd Hr HK

theorem memset_loop (hlen : Gr[2]!.toNat = bs.length) (hsp : Gr[4]! = sp)
    (hpd : pd.r = true ∧ pd.w = true) (hpr' : pm'.r = true) :
    ∀ k i, i + 2 * k + 2 = bs.length → msetLoop E Φ sp ra bs dq' pd pm' Gr i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact memset_iter hlen hsp hpd hpr' i (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact memset_iter hlen hsp hpd hpr' i (by omega) fun _ => ih (i + 2) (by omega)

end

set_option maxHeartbeats 4000000 in
/-- **`memset`.** Called with destination RDI (owned, readable and writable, holding
`bs`), fill byte the low byte of RSI, length RDX = `bs.length`, and the return address
`ra` on the stack, `memset` returns to `ra` with the destination holding `bs.length`
copies of the fill byte, RAX = RDI, RSP popped, RCX, RDX, RDI and R8 clobbered, and the
other general-purpose registers unchanged. -/
theorem memset_spec {E : CoPset} {Φ : Byte → IP} {bs : List Byte} {ra : Addr} {dq' : DFrac}
    {pd pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4106d0#64)
    (hlen : (f .GPR)[2]!.toNat = bs.length) (hpd : pd.r = true ∧ pd.w = true)
    (hpr' : pm'.r = true) :
    ⊢ codeAt 0x4106d0#64 memsetCode -∗ bytesAt (f .GPR)[7]! pd bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      memsetK E Φ (f .GPR)[4]! ra bs.length dq' pd pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  have hloop := memset_loop (E := E) (Φ := Φ) (ra := ra) (dq' := dq')
    hlen (rfl : Gr[4]! = _) hpd hpr'
  have hlt : bs.length < 2 ^ 64 := hlen ▸ Gr[2]!.isLt
  iintro #Hc Hd Hr HK
  -- mov %rdi,%rax; mov %rdi,%rcx; lea (%rdx,%rdi,1),%rdi; mov %esi,%r8d
  xstep Hc; xstep Hc; xstep Hc
  have e3 := hgpr
  xstep Hc
  simp only [gpr32, e3] at hgpr
  -- test %rdx,%rdx; je 410710
  xstep Hc; xstep Hc
  by_cases h0 : bs.length = 0
  · have hz : Gr[2]! = 0 := BitVec.eq_of_toNat_eq (by rw [hlen, h0]; rfl)
    rw [hz, if_pos (by decide)] at hrip
    have hb : bs = List.replicate bs.length (Gr[6]!.extractLsb' 0 8) := by
      simp [List.eq_nil_of_length_eq_zero h0]
    iapply (memset_exit bs.length rfl hpr' hcfg (.inl hrip) Gr[7]! Gr[2]! (Gr[2]! + Gr[7]!)
      (BitVec.setWidth 64 (BitVec.setWidth 32 Gr[6]!)) (by rw [hgpr]; vset_ext)) $$ Hc [Hd] Hr HK
    rw [← hb]
    iexact Hd
  have hz : Gr[2]! ≠ 0 := fun h => h0 (by rw [← hlen, h]; rfl)
  rw [if_neg (by rw [show (Gr[2]! == 0) = false from beq_eq_false_iff_ne.2 hz]; decide)] at hrip
  -- mov %rdi,%rdx; sub %rax,%rdx; and $0x1,%edx; je 410700
  xstep Hc; xstep Hc
  have e8 := hgpr
  xstep Hc
  simp only [gpr32, e8] at hzf hgpr
  xstep Hc
  simp only [BitVec.add_sub_cancel, and_one_beq_zero, hlen] at hrip hgpr
  by_cases hev : bs.length % 2 = 0
  · rw [if_pos (by simp [hev])] at hrip
    iapply (hloop (bs.length / 2 - 1) 0 (by omega) f hcfg hrip _ (by rw [hgpr]; vset_ext))
      $$ Hc [Hd] Hr HK
    simp only [List.replicate_zero, List.drop_zero, List.nil_append]
    iexact Hd
  rw [if_neg (by simp [hev])] at hrip
  -- lea 0x1(%rax),%rcx; mov %sil,(%rax)
  xstep Hc
  xstep Hc with Hd writes (List.replicate 1 (Gr[6]!.extractLsb' 0 8) ++ bs.drop 1)
  · simpa using (huser 0 (by omega)).canonical
  · simpa using hdat.readable hfit hpd.1 (off := 0) (n := 1) (by omega)
  · simpa using hdat.writable hfit hpd.2 (off := 0) (n := 1) (by omega)
  · simpa using writes_store1 (a := Gr[7]!) (μ := μ) (i := 0) (n := bs.length) (by omega)
      (BitVec.setWidth 8 Gr[6]!)
  · have h := hdat.store1 (i := 0) (by omega) (by omega) (Gr[6]!.extractLsb' 0 8)
    rw [show BitVec.setWidth 8 Gr[6]! = Gr[6]!.extractLsb' 0 8 by bv_decide]
    rw [← rep_drop_set (by omega)]
    simpa using h
  · simp; omega
  -- cmp %rdi,%rcx; je 410711
  xstep Hc
  xstep Hc
  have hd : Gr[7]! + 1#64 - (Gr[2]! + Gr[7]!) = BitVec.ofNat 64 1 - BitVec.ofNat 64 bs.length := by
    rw [show Gr[2]! = BitVec.ofNat 64 bs.length by rw [← hlen]; simp]; bv_decide
  rw [hd] at hrip
  by_cases h1 : bs.length = 1
  · rw [h1, if_pos (by decide)] at hrip
    have hb : List.replicate 1 (Gr[6]!.extractLsb' 0 8) ++ bs.drop 1 =
        List.replicate bs.length (Gr[6]!.extractLsb' 0 8) := by
      rw [h1, List.drop_of_length_le (by omega), List.append_nil]
    rw [hb]
    iapply (memset_exit bs.length rfl hpr' hcfg (.inr hrip) (Gr[7]! + 1#64)
      (BitVec.setWidth 64 (BitVec.setWidth 32 Gr[2]! &&& 1#32)) (Gr[2]! + Gr[7]!)
      (BitVec.setWidth 64 (BitVec.setWidth 32 Gr[6]!)) (by rw [hgpr]; vset_ext)) $$ Hc Hd Hr HK
  rw [if_neg (by rw [(ofBool_sub_eq_zero (a := 1) (b := bs.length) (by omega) hlt).2 (Ne.symm h1)]; decide)]
    at hrip
  -- nopl 0x0(%rax)
  xstep Hc
  iapply (hloop ((bs.length - 1) / 2 - 1) 1 (by omega) f hcfg hrip
    (BitVec.setWidth 64 (BitVec.setWidth 32 Gr[2]! &&& 1#32)) (by rw [hgpr]; vset_ext))
    $$ Hc Hd Hr HK
end SafeJIT.X86.Sep
