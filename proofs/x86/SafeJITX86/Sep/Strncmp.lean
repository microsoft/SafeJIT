/-
`strncmp` (at `0x4107d0`, `src/libc/string.c`) in the separation logic: it reads the
two C strings and returns zero only if their first `n` bytes agree.

    4107d0: test   %rdx,%rdx
    4107d3: je     410808
    4107d5: xor    %eax,%eax
    4107d7: jmp    4107ed
    4107d9: nopl   0x0(%rax)
    4107e0: test   %cl,%cl
    4107e2: je     410808
    4107e4: add    $0x1,%rax
    4107e8: cmp    %rax,%rdx
    4107eb: je     410808
    4107ed: movzbl (%rdi,%rax,1),%ecx
    4107f1: movzbl (%rsi,%rax,1),%r8d
    4107f6: cmp    %r8b,%cl
    4107f9: je     4107e0
    4107fb: movzbl %cl,%eax
    4107fe: sub    %r8d,%eax
    410801: ret
    410802: nopw   0x0(%rax,%rax,1)
    410808: xor    %eax,%eax
    41080a: ret
-/
import SafeJITX86.Sep.Strcmp
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `strncmp`, `0x4107d0`–`0x41080b`. -/
def strncmpCode : List Byte :=
  [0x48, 0x85, 0xd2, 0x74, 0x33, 0x31, 0xc0, 0xeb, 0x14, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x84, 0xc9, 0x74, 0x24, 0x48, 0x83, 0xc0, 0x01, 0x48, 0x39, 0xc2, 0x74, 0x1b, 0x0f, 0xb6, 0x0c,
   0x07, 0x44, 0x0f, 0xb6, 0x04, 0x06, 0x44, 0x38, 0xc1, 0x74, 0xe5, 0x0f, 0xb6, 0xc1, 0x44, 0x29,
   0xc0, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x31, 0xc0, 0xc3]

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {sa sb : List Byte} {dqa dqb dq' : DFrac}
  {pa pb pm' : Perm} {Gr : Vector (BitVec 64) 16} {n : Nat}

/-- `strncmp`'s continuation: at `ra` with RAX zero only if the strings agree on their
first `n` bytes, RSP popped, RCX and R8 clobbered. -/
abbrev strncmpK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (sa sb : List Byte)
    (dqa dqb dq' : DFrac) (pa pb pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r0 r1 r8 : BitVec 64,
      f' .GPR = (((Gr.set! 0 r0).set! 1 r1).set! 8 r8).set! 4 (sp + 8) ∧
      (r0 = 0 → sa.take n = sb.take n)⌝ -∗
    bytesQ Gr[7]! dqa pa (sa ++ [0]) -∗ bytesQ Gr[6]! dqb pb (sb ++ [0]) -∗
    bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

theorem strncmp_exit (hsp : Gr[4]! = sp) (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x410801#64 ∨ f .RIP = 0x41080a#64) (r0 r1 r8 : BitVec 64)
    (hgpr : f .GPR = ((Gr.set! 0 r0).set! 1 r1).set! 8 r8) (hr : r0 = 0 → sa.take n = sb.take n) :
    ⊢ codeAt 0x4107d0#64 strncmpCode -∗ bytesQ Gr[7]! dqa pa (sa ++ [0]) -∗
      bytesQ Gr[6]! dqb pb (sb ++ [0]) -∗ bytesQ sp dq' pm' (qword ra) -∗
      strncmpK E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Ha Hb Hr HK
  subst hsp
  rcases hrip with hrip | hrip <;>
  · xstep Hc with Hr (v := ra)
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f %⟨hcfg, hrip, r0, r1, r8, hgpr, hr⟩ Ha Hb Hr

/-- The loop at `0x4107ed`, at byte `i`. -/
abbrev strncmpLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (sa sb : List Byte)
    (dqa dqb dq' : DFrac) (pa pb pm' : Perm) (Gr : Vector (BitVec 64) 16) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x4107ed#64 → ∀ r1 r8 : BitVec 64,
    f .GPR = ((Gr.set! 0 (BitVec.ofNat 64 i)).set! 1 r1).set! 8 r8 → i ≤ sa.length →
    sa.take i = sb.take i →
    ⊢ codeAt 0x4107d0#64 strncmpCode -∗ bytesQ Gr[7]! dqa pa (sa ++ [0]) -∗
      bytesQ Gr[6]! dqb pb (sb ++ [0]) -∗ bytesQ sp dq' pm' (qword ra) -∗
      strncmpK E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem strncmp_iter (h0a : (0 : Byte) ∉ sa) (h0b : (0 : Byte) ∉ sb) (hn : Gr[2]!.toNat = n)
    (hsp : Gr[4]! = sp) (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true)
    (i : Nat) (hi : i < n)
    (hnext : i + 1 < n → strncmpLoop E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr (i + 1)) :
    strncmpLoop E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr i := by
  intro f hcfg hrip r1 r8 hgpr hia ht
  have hlt : n < 2 ^ 64 := hn ▸ Gr[2]!.isLt
  have hib : i ≤ sb.length := by
    have := congrArg List.length ht; simp at this; omega
  iintro #Hc Ha Hb Hr HK
  -- movzbl (%rdi,%rax,1),%ecx; movzbl (%rsi,%rax,1),%r8d; cmp %r8b,%cl; je 4107e0
  xstep Hc with Ha (v := (sa ++ [0]).getD i 0)
  · exact (huser i (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit hra (by simp; omega)
  xstep Hc with Hb (v := (sb ++ [0]).getD i 0)
  · exact (huser i (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit hrb (by simp; omega)
  xstep Hc
  xstep Hc
  have hza := cstr_getD_eq_zero h0a (j := i) hia
  have hzb := cstr_getD_eq_zero h0b (j := i) hib
  by_cases he : (sa ++ [0]).getD i 0 = (sb ++ [0]).getD i 0
  · rw [he, BitVec.sub_self, if_pos (by decide)] at hrip
    -- test %cl,%cl; je 410808
    xstep Hc
    xstep Hc
    by_cases hz : (sa ++ [0]).getD i 0 = 0
    · rw [hz, if_pos (by decide)] at hrip
      have hla := hza.1 hz
      have hlb := hzb.1 (he ▸ hz)
      -- xor %eax,%eax; ret
      xstep Hc
      iapply (strncmp_exit hsp hpr' hcfg (.inr hrip) _ (BitVec.setWidth 64 ((sa ++ [0]).getD i 0))
        (BitVec.setWidth 64 ((sb ++ [0]).getD i 0)) (by rw [hgpr]; vset_ext)
        (fun _ => by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
          exact eq_of_take_len hla.symm hlb.symm ht)) $$ Hc Ha Hb Hr HK
    rw [if_neg (by rw [beq_eq_false_iff_ne.2 hz]; decide)] at hrip
    have hia' : i < sa.length := by
      rcases Nat.lt_or_eq_of_le hia with h | h
      · exact h
      · exact absurd (hza.2 h) hz
    have hib' : i < sb.length := by
      rcases Nat.lt_or_eq_of_le hib with h | h
      · exact h
      · exact absurd (he.trans (hzb.2 h)) hz
    have ht' := take_succ_eq hia' hib' ht he
    -- add $0x1,%rax; cmp %rax,%rdx; je 410808
    xstep Hc
    xstep Hc
    xstep Hc
    have h2 : Gr[2]! = BitVec.ofNat 64 n := by rw [← hn]; simp
    rw [h2] at hrip
    by_cases hl : n = i + 1
    · rw [if_pos (by rw [hl, BitVec.sub_self]; decide)] at hrip
      -- xor %eax,%eax; ret
      xstep Hc
      iapply (strncmp_exit hsp hpr' hcfg (.inr hrip) _ (BitVec.setWidth 64 ((sa ++ [0]).getD i 0))
        (BitVec.setWidth 64 ((sb ++ [0]).getD i 0)) (by rw [hgpr]; vset_ext) (fun _ => hl ▸ ht'))
        $$ Hc Ha Hb Hr HK
    · rw [if_neg (by rw [(ofBool_sub_eq_zero (a := n) (b := i + 1) hlt (by omega)).2 hl]; decide)]
        at hrip
      iapply (hnext (by omega) f hcfg hrip (BitVec.setWidth 64 ((sa ++ [0]).getD i 0))
        (BitVec.setWidth 64 ((sb ++ [0]).getD i 0)) (by rw [hgpr]; vset_ext) (by omega) ht')
        $$ Hc Ha Hb Hr HK
  · rw [if_neg (by rw [beq_eq_false_iff_ne.2 (fun h => he (by bv_omega))]; decide)] at hrip
    -- movzbl %cl,%eax; sub %r8d,%eax; ret
    xstep Hc
    have e := hgpr
    xstep Hc
    simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
    iapply (strncmp_exit hsp hpr' hcfg (.inl hrip) _ (BitVec.setWidth 64 ((sa ++ [0]).getD i 0))
      (BitVec.setWidth 64 ((sb ++ [0]).getD i 0)) (by rw [hgpr]; vset_ext)
      (fun h => absurd (sub_byte_eq_zero h) he)) $$ Hc Ha Hb Hr HK

theorem strncmp_loop (h0a : (0 : Byte) ∉ sa) (h0b : (0 : Byte) ∉ sb) (hn : Gr[2]!.toNat = n)
    (hsp : Gr[4]! = sp) (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) :
    ∀ k i, i + k + 1 = n → strncmpLoop E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact strncmp_iter h0a h0b hn hsp hra hrb hpr' i (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact strncmp_iter h0a h0b hn hsp hra hrb hpr' i (by omega) fun _ => ih (i + 1) (by omega)

end

/-- **`strncmp`.** Called with the C strings `sa` at RDI and `sb` at RSI (`bytesQ`, any
fraction, readable), the bound `n` in RDX and the return address `ra` on the stack,
`strncmp` returns to `ra` with RAX zero only if `sa.take n = sb.take n`, RSP popped, RCX and
R8 clobbered, and the other general-purpose registers unchanged. -/
theorem strncmp_spec {E : CoPset} {Φ : Byte → IP} {sa sb : List Byte} {ra : Addr} {n : Nat}
    {dqa dqb dq' : DFrac} {pa pb pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4107d0#64)
    (h0a : (0 : Byte) ∉ sa) (h0b : (0 : Byte) ∉ sb) (hn : (f .GPR)[2]!.toNat = n)
    (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x4107d0#64 strncmpCode -∗ bytesQ (f .GPR)[7]! dqa pa (sa ++ [0]) -∗
      bytesQ (f .GPR)[6]! dqb pb (sb ++ [0]) -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      strncmpK E Φ (f .GPR)[4]! ra n sa sb dqa dqb dq' pa pb pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  have hloop := strncmp_loop (E := E) (Φ := Φ) (ra := ra) (dqa := dqa) (dqb := dqb) (dq' := dq')
    h0a h0b hn (rfl : Gr[4]! = _) hra hrb hpr'
  iintro #Hc Ha Hb Hr HK
  -- test %rdx,%rdx; je 410808
  xstep Hc
  xstep Hc
  by_cases h0 : n = 0
  · subst h0
    have h2 : Gr[2]! = 0#64 := by apply BitVec.eq_of_toNat_eq; simpa using hn
    simp only [h2] at hrip
    rw [if_pos (by decide)] at hrip
    -- xor %eax,%eax; ret
    xstep Hc
    iapply (strncmp_exit rfl hpr' hcfg (.inr hrip) _ Gr[1]! Gr[8]! (by rw [hgpr]; vset_ext)
      (fun _ => by simp)) $$ Hc Ha Hb Hr HK
  rw [if_neg (by
    rw [beq_eq_false_iff_ne.2 (fun h => h0 (by rw [← hn]; simp at h ⊢; simp [h]))]; decide)] at hrip
  -- xor %eax,%eax; jmp 4107ed
  xstep Hc
  xstep Hc
  iapply (hloop (n - 1) 0 (by omega) f hcfg hrip Gr[1]! Gr[8]! (by rw [hgpr]; vset_ext) (by omega)
    (by simp)) $$ Hc Ha Hb Hr HK
end SafeJIT.X86.Sep
