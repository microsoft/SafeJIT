/-
`memcmp` (at `0x410720`, `src/libc/string.c`) in the separation logic: it reads `n`
bytes of both ranges and returns zero only if they agree.

    410720: test   %rdx,%rdx
    410723: je     410750
    410725: xor    %eax,%eax
    410727: jmp    410739
    410729: nopl   0x0(%rax)
    410730: add    $0x1,%rax
    410734: cmp    %rax,%rdx
    410737: je     410750
    410739: movzbl (%rsi,%rax,1),%ecx
    41073d: cmp    %cl,(%rdi,%rax,1)
    410740: je     410730
    410742: sbb    %eax,%eax
    410744: or     $0x1,%eax
    410747: ret
    410748: nopl   0x0(%rax,%rax,1)
    410750: xor    %eax,%eax
    410752: ret
-/
import SafeJITX86.Sep.Memset
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `memcmp`, `0x410720`–`0x410753`. -/
def memcmpCode : List Byte :=
  [0x48, 0x85, 0xd2, 0x74, 0x2b, 0x31, 0xc0, 0xeb, 0x10, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xc0, 0x01, 0x48, 0x39, 0xc2, 0x74, 0x17, 0x0f, 0xb6, 0x0c, 0x06, 0x38, 0x0c, 0x07,
   0x74, 0xee, 0x19, 0xc0, 0x83, 0xc8, 0x01, 0xc3, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x31, 0xc0, 0xc3]

variable [G : EngineGS]

omit G in
theorem take_succ_eq' {sa sb : List Byte} {i : Nat} (ha : i < sa.length) (hb : i < sb.length)
    (ht : sa.take i = sb.take i) (he : sa.getD i 0 = sb.getD i 0) :
    sa.take (i + 1) = sb.take (i + 1) := by
  rw [List.take_add_one, List.take_add_one, ht]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb] at he ⊢
  simp only [Option.getD_some] at he
  rw [he]

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {sa sb : List Byte} {dqa dqb dq' : DFrac}
  {pa pb pm' : Perm} {Gr : Vector (BitVec 64) 16} {n : Nat}

/-- `memcmp`'s continuation: at `ra` with RAX zero only if the first `n` bytes agree,
RSP popped and RCX clobbered. -/
abbrev memcmpK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (sa sb : List Byte)
    (dqa dqb dq' : DFrac) (pa pb pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r0 r1 : BitVec 64,
      f' .GPR = ((Gr.set! 0 r0).set! 1 r1).set! 4 (sp + 8) ∧ (r0 = 0 → sa.take n = sb.take n)⌝ -∗
    bytesQ Gr[7]! dqa pa sa -∗ bytesQ Gr[6]! dqb pb sb -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

theorem memcmp_exit (hsp : Gr[4]! = sp) (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x410747#64 ∨ f .RIP = 0x410752#64) (r0 r1 : BitVec 64)
    (hgpr : f .GPR = (Gr.set! 0 r0).set! 1 r1) (hr : r0 = 0 → sa.take n = sb.take n) :
    ⊢ codeAt 0x410720#64 memcmpCode -∗ bytesQ Gr[7]! dqa pa sa -∗ bytesQ Gr[6]! dqb pb sb -∗
      bytesQ sp dq' pm' (qword ra) -∗ memcmpK E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Ha Hb Hr HK
  subst hsp
  rcases hrip with hrip | hrip <;>
  · xstep Hc with Hr (v := ra)
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f %⟨hcfg, hrip, r0, r1, hgpr, hr⟩ Ha Hb Hr

/-- The loop at `0x410739`, at byte `i`. -/
abbrev memcmpLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (sa sb : List Byte)
    (dqa dqb dq' : DFrac) (pa pb pm' : Perm) (Gr : Vector (BitVec 64) 16) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x410739#64 → ∀ r1 : BitVec 64,
    f .GPR = (Gr.set! 0 (BitVec.ofNat 64 i)).set! 1 r1 → sa.take i = sb.take i →
    ⊢ codeAt 0x410720#64 memcmpCode -∗ bytesQ Gr[7]! dqa pa sa -∗ bytesQ Gr[6]! dqb pb sb -∗
      bytesQ sp dq' pm' (qword ra) -∗ memcmpK E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem memcmp_iter (hn : Gr[2]!.toNat = n) (ha : n ≤ sa.length) (hb : n ≤ sb.length)
    (hsp : Gr[4]! = sp) (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true)
    (i : Nat) (hi : i < n)
    (hnext : i + 1 < n → memcmpLoop E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr (i + 1)) :
    memcmpLoop E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr i := by
  intro f hcfg hrip r1 hgpr ht
  have hlt : n < 2 ^ 64 := hn ▸ Gr[2]!.isLt
  iintro #Hc Ha Hb Hr HK
  -- movzbl (%rsi,%rax,1),%ecx; cmp %cl,(%rdi,%rax,1); je 410730
  xstep Hc with Hb (v := sb.getD i 0)
  · exact (huser i (by omega)).canonical
  · exact hdat.load1 (by omega)
  · exact hdat.readable hfit hrb (by omega)
  xstep Hc with Ha (v := sa.getD i 0)
  · exact (huser i (by omega)).canonical
  · exact hdat.load1 (by omega)
  · exact hdat.readable hfit hra (by omega)
  xstep Hc
  by_cases he : sa.getD i 0 = sb.getD i 0
  · rw [he, BitVec.sub_self, if_pos (by decide)] at hrip
    have ht' := take_succ_eq' (by omega) (by omega) ht he
    -- add $0x1,%rax; cmp %rax,%rdx; je 410750
    xstep Hc
    xstep Hc
    xstep Hc
    have h2 : Gr[2]! = BitVec.ofNat 64 n := by rw [← hn]; simp
    rw [h2] at hrip
    by_cases hl : n = i + 1
    · rw [if_pos (by rw [hl, BitVec.sub_self]; decide)] at hrip
      -- xor %eax,%eax; ret
      xstep Hc
      iapply (memcmp_exit hsp hpr' hcfg (.inr hrip) _ (BitVec.setWidth 64 (sb.getD i 0))
        (by rw [hgpr]; vset_ext) (fun _ => hl ▸ ht')) $$ Hc Ha Hb Hr HK
    · rw [if_neg (by rw [(ofBool_sub_eq_zero (a := n) (b := i + 1) hlt (by omega)).2 hl]; decide)]
        at hrip
      iapply (hnext (by omega) f hcfg hrip (BitVec.setWidth 64 (sb.getD i 0))
        (by rw [hgpr]; vset_ext) ht') $$ Hc Ha Hb Hr HK
  · rw [if_neg (by rw [beq_eq_false_iff_ne.2 (fun h => he (by bv_omega))]; decide)] at hrip
    -- sbb %eax,%eax; or $0x1,%eax; ret
    xstep Hc
    xstep Hc
    have hnz : ∀ x : BitVec 32, BitVec.setWidth 64 (x ||| 1#32) ≠ 0 := by intro x; bv_decide
    iapply (memcmp_exit hsp hpr' hcfg (.inl hrip) _ (BitVec.setWidth 64 (sb.getD i 0))
      (by rw [hgpr]; vset_ext) (fun h => absurd h (hnz _))) $$ Hc Ha Hb Hr HK

theorem memcmp_loop (hn : Gr[2]!.toNat = n) (ha : n ≤ sa.length) (hb : n ≤ sb.length)
    (hsp : Gr[4]! = sp) (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) :
    ∀ k i, i + k + 1 = n → memcmpLoop E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact memcmp_iter hn ha hb hsp hra hrb hpr' i (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact memcmp_iter hn ha hb hsp hra hrb hpr' i (by omega) fun _ => ih (i + 1) (by omega)

end

/-- **`memcmp`.** Called with `n` = RDX bytes to compare at RDI (`sa`) and RSI (`sb`),
both readable, and the return address `ra` on the stack, `memcmp` returns to `ra` with
RAX zero only if the first `n` bytes agree, RSP popped, RCX clobbered, and the other
general-purpose registers unchanged. -/
theorem memcmp_spec {E : CoPset} {Φ : Byte → IP} {sa sb : List Byte} {ra : Addr}
    {dqa dqb dq' : DFrac} {pa pb pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410720#64)
    (ha : (f .GPR)[2]!.toNat ≤ sa.length) (hb : (f .GPR)[2]!.toNat ≤ sb.length)
    (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x410720#64 memcmpCode -∗ bytesQ (f .GPR)[7]! dqa pa sa -∗
      bytesQ (f .GPR)[6]! dqb pb sb -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      memcmpK E Φ (f .GPR)[4]! ra (f .GPR)[2]!.toNat sa sb dqa dqb dq' pa pb pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  have hloop := memcmp_loop (E := E) (Φ := Φ) (ra := ra) (dqa := dqa) (dqb := dqb) (dq' := dq')
    (rfl : Gr[2]!.toNat = _) ha hb (rfl : Gr[4]! = _) hra hrb hpr'
  iintro #Hc Ha Hb Hr HK
  -- test %rdx,%rdx; je 410750
  xstep Hc
  xstep Hc
  by_cases h0 : Gr[2]! = 0
  · rw [h0, if_pos (by decide)] at hrip
    -- xor %eax,%eax; ret
    xstep Hc
    iapply (memcmp_exit rfl hpr' hcfg (.inr hrip) _ Gr[1]! (by rw [hgpr]; vset_ext)
      (fun _ => by rw [h0]; simp)) $$ Hc Ha Hb Hr HK
  rw [if_neg (by rw [beq_eq_false_iff_ne.2 h0]; decide)] at hrip
  -- xor %eax,%eax; jmp 410739
  xstep Hc
  xstep Hc
  have hpos : 0 < Gr[2]!.toNat := by
    rcases Nat.eq_zero_or_pos Gr[2]!.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
    · exact h
  iapply (hloop (Gr[2]!.toNat - 1) 0 (by omega) f hcfg hrip Gr[1]! (by rw [hgpr]; vset_ext) rfl)
    $$ Hc Ha Hb Hr HK
end SafeJIT.X86.Sep
