/-
`strcmp` (at `0x410790`, `src/libc/string.c`) in the separation logic: it reads the
two C strings and returns zero only if they are equal.

    410790: movzbl (%rdi),%edx
    410793: xor    %eax,%eax
    410795: test   %dl,%dl
    410797: jne    4107ac
    410799: jmp    4107c9
    41079b: nopl   0x0(%rax,%rax,1)
    4107a0: add    $0x1,%rax
    4107a4: movzbl (%rdi,%rax,1),%edx
    4107a8: test   %dl,%dl
    4107aa: je     4107c0
    4107ac: movzbl (%rsi,%rax,1),%ecx
    4107b0: cmp    %dl,%cl
    4107b2: je     4107a0
    4107b4: movzbl %dl,%eax
    4107b7: sub    %ecx,%eax
    4107b9: ret
    4107ba: nopw   0x0(%rax,%rax,1)
    4107c0: movzbl (%rsi,%rax,1),%ecx
    4107c4: xor    %eax,%eax
    4107c6: sub    %ecx,%eax
    4107c8: ret
    4107c9: movzbl (%rsi),%ecx
    4107cc: jmp    4107b7
-/
import SafeJITX86.Sep.Memset
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `strcmp`, `0x410790`–`0x4107ce`. -/
def strcmpCode : List Byte :=
  [0x0f, 0xb6, 0x17, 0x31, 0xc0, 0x84, 0xd2, 0x75, 0x13, 0xeb, 0x2e, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x83, 0xc0, 0x01, 0x0f, 0xb6, 0x14, 0x07, 0x84, 0xd2, 0x74, 0x14, 0x0f, 0xb6, 0x0c, 0x06,
   0x38, 0xd1, 0x74, 0xec, 0x0f, 0xb6, 0xc2, 0x29, 0xc8, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x0f, 0xb6, 0x0c, 0x06, 0x31, 0xc0, 0x29, 0xc8, 0xc3, 0x0f, 0xb6, 0x0e, 0xeb, 0xe9]

variable [G : EngineGS]

omit G in
theorem take_succ_eq {sa sb : List Byte} {i : Nat} (ha : i < sa.length) (hb : i < sb.length)
    (ht : sa.take i = sb.take i) (he : (sa ++ [0]).getD i 0 = (sb ++ [0]).getD i 0) :
    sa.take (i + 1) = sb.take (i + 1) := by
  rw [List.take_add_one, List.take_add_one, ht]
  congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha,
    List.getElem?_append_left hb] at he
  simp [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at he ⊢
  exact he

omit G in
theorem eq_of_take_len {sa sb : List Byte} {n : Nat} (ha : sa.length = n) (hb : sb.length = n)
    (ht : sa.take n = sb.take n) : sa = sb := by
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at ht; exact ht

omit G in
theorem sub_byte_eq_zero {a b : BitVec 8}
    (h : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 a) -
      BitVec.setWidth 32 (BitVec.setWidth 64 b)) = 0) : a = b := by
  bv_decide

omit G in
theorem neg_byte_eq_zero {b : BitVec 8}
    (h : BitVec.setWidth 64 (BitVec.setWidth 32 0#64 - BitVec.setWidth 32 (BitVec.setWidth 64 b)) = 0) :
    b = 0 := by
  bv_decide

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {sa sb : List Byte} {dqa dqb dq' : DFrac}
  {pa pb pm' : Perm} {Gr : Vector (BitVec 64) 16}

/-- `strcmp`'s continuation: at `ra` with RAX zero only if the strings are equal, RSP
popped, RCX and RDX clobbered. -/
abbrev strcmpK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (sa sb : List Byte)
    (dqa dqb dq' : DFrac) (pa pb pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r0 r1 r2 : BitVec 64,
      f' .GPR = (((Gr.set! 0 r0).set! 1 r1).set! 2 r2).set! 4 (sp + 8) ∧ (r0 = 0 → sa = sb)⌝ -∗
    bytesQ Gr[7]! dqa pa (sa ++ [0]) -∗ bytesQ Gr[6]! dqb pb (sb ++ [0]) -∗
    bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

theorem strcmp_exit (hsp : Gr[4]! = sp) (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x4107b9#64 ∨ f .RIP = 0x4107c8#64) (r0 r1 r2 : BitVec 64)
    (hgpr : f .GPR = ((Gr.set! 0 r0).set! 1 r1).set! 2 r2) (hr : r0 = 0 → sa = sb) :
    ⊢ codeAt 0x410790#64 strcmpCode -∗ bytesQ Gr[7]! dqa pa (sa ++ [0]) -∗
      bytesQ Gr[6]! dqb pb (sb ++ [0]) -∗ bytesQ sp dq' pm' (qword ra) -∗
      strcmpK E Φ sp ra sa sb dqa dqb dq' pa pb pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Ha Hb Hr HK
  subst hsp
  rcases hrip with hrip | hrip <;>
  · xstep Hc with Hr (v := ra)
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f %⟨hcfg, hrip, r0, r1, r2, hgpr, hr⟩ Ha Hb Hr

/-- The loop at `0x4107ac`, at byte `i` (RDX holds `sa[i]`, not NUL). -/
abbrev strcmpLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (sa sb : List Byte)
    (dqa dqb dq' : DFrac) (pa pb pm' : Perm) (Gr : Vector (BitVec 64) 16) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x4107ac#64 → ∀ r1 : BitVec 64,
    f .GPR = ((Gr.set! 0 (BitVec.ofNat 64 i)).set! 1 r1).set! 2
      (BitVec.setWidth 64 ((sa ++ [0]).getD i 0)) → sa.take i = sb.take i →
    ⊢ codeAt 0x410790#64 strcmpCode -∗ bytesQ Gr[7]! dqa pa (sa ++ [0]) -∗
      bytesQ Gr[6]! dqb pb (sb ++ [0]) -∗ bytesQ sp dq' pm' (qword ra) -∗
      strcmpK E Φ sp ra sa sb dqa dqb dq' pa pb pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem strcmp_iter (h0a : (0 : Byte) ∉ sa) (h0b : (0 : Byte) ∉ sb) (hsp : Gr[4]! = sp)
    (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) (i : Nat) (hi : i < sa.length)
    (hnext : i + 1 < sa.length → strcmpLoop E Φ sp ra sa sb dqa dqb dq' pa pb pm' Gr (i + 1)) :
    strcmpLoop E Φ sp ra sa sb dqa dqb dq' pa pb pm' Gr i := by
  intro f hcfg hrip r1 hgpr ht
  have hib : i ≤ sb.length := by
    have := congrArg List.length ht; simp at this; omega
  iintro #Hc Ha Hb Hr HK
  -- movzbl (%rsi,%rax,1),%ecx; cmp %dl,%cl; je 4107a0
  xstep Hc with Hb (v := (sb ++ [0]).getD i 0)
  · exact (huser i (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit hrb (by simp; omega)
  xstep Hc
  xstep Hc
  have hza := cstr_getD_eq_zero h0a (j := i) (by omega)
  by_cases he : (sb ++ [0]).getD i 0 = (sa ++ [0]).getD i 0
  · rw [he, BitVec.sub_self, if_pos (by decide)] at hrip
    have hzb := cstr_getD_eq_zero h0b (j := i) hib
    have hib' : i < sb.length := by
      rcases Nat.lt_or_eq_of_le hib with h | h
      · exact h
      · exact absurd (hza.1 (he ▸ hzb.2 h)) (by omega)
    have ht' := take_succ_eq hi hib' ht he.symm
    -- add $0x1,%rax; movzbl (%rdi,%rax,1),%edx; test %dl,%dl; je 4107c0
    xstep Hc
    xstep Hc with Ha (v := (sa ++ [0]).getD (i + 1) 0)
    · exact (huser (i + 1) (by simp; omega)).canonical
    · exact hdat.load1 (by simp; omega)
    · exact hdat.readable hfit hra (by simp; omega)
    xstep Hc
    xstep Hc
    have hza' := cstr_getD_eq_zero h0a (j := i + 1) (by omega)
    by_cases hl : i + 1 = sa.length
    · rw [hza'.2 hl, if_pos (by decide)] at hrip
      -- movzbl (%rsi,%rax,1),%ecx; xor %eax,%eax; sub %ecx,%eax; ret
      xstep Hc with Hb (v := (sb ++ [0]).getD (i + 1) 0)
      · exact (huser (i + 1) (by simp; omega)).canonical
      · exact hdat.load1 (by simp; omega)
      · exact hdat.readable hfit hrb (by simp; omega)
      xstep Hc
      have e := hgpr
      xstep Hc
      simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
      have hzb' := cstr_getD_eq_zero h0b (j := i + 1) (by omega)
      iapply (strcmp_exit hsp hpr' hcfg (.inr hrip) _ (BitVec.setWidth 64 ((sb ++ [0]).getD (i + 1) 0))
        (BitVec.setWidth 64 ((sa ++ [0]).getD (i + 1) 0)) (by rw [hgpr]; vset_ext)
        (fun h => eq_of_take_len hl.symm (hzb'.1 (neg_byte_eq_zero h)).symm (hl ▸ ht')))
        $$ Hc Ha Hb Hr HK
    · rw [if_neg (by rw [beq_eq_false_iff_ne.2 (mt hza'.1 hl)]; decide)] at hrip
      iapply (hnext (by omega) f hcfg hrip (BitVec.setWidth 64 ((sb ++ [0]).getD i 0))
        (by rw [hgpr]; vset_ext) ht') $$ Hc Ha Hb Hr HK
  · rw [if_neg (by rw [beq_eq_false_iff_ne.2 (fun h => he (by bv_omega))]; decide)] at hrip
    -- movzbl %dl,%eax; sub %ecx,%eax; ret
    xstep Hc
    have e := hgpr
    xstep Hc
    simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
    iapply (strcmp_exit hsp hpr' hcfg (.inl hrip) _ (BitVec.setWidth 64 ((sb ++ [0]).getD i 0))
      (BitVec.setWidth 64 ((sa ++ [0]).getD i 0)) (by rw [hgpr]; vset_ext)
      (fun h => absurd (sub_byte_eq_zero h).symm he)) $$ Hc Ha Hb Hr HK


theorem strcmp_loop (h0a : (0 : Byte) ∉ sa) (h0b : (0 : Byte) ∉ sb) (hsp : Gr[4]! = sp)
    (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) :
    ∀ k i, i + k + 1 = sa.length → strcmpLoop E Φ sp ra sa sb dqa dqb dq' pa pb pm' Gr i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact strcmp_iter h0a h0b hsp hra hrb hpr' i (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact strcmp_iter h0a h0b hsp hra hrb hpr' i (by omega) fun _ => ih (i + 1) (by omega)

end

/-- **`strcmp`.** Called with the C strings `sa` at RDI and `sb` at RSI (`bytesQ`, any
fraction, readable) and the return address `ra` on the stack, `strcmp` returns to `ra`
with RAX zero only if `sa = sb`, RSP popped, RCX and RDX clobbered, and the other
general-purpose registers unchanged. -/
theorem strcmp_spec {E : CoPset} {Φ : Byte → IP} {sa sb : List Byte} {ra : Addr}
    {dqa dqb dq' : DFrac} {pa pb pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410790#64)
    (h0a : (0 : Byte) ∉ sa) (h0b : (0 : Byte) ∉ sb)
    (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x410790#64 strcmpCode -∗ bytesQ (f .GPR)[7]! dqa pa (sa ++ [0]) -∗
      bytesQ (f .GPR)[6]! dqb pb (sb ++ [0]) -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      strcmpK E Φ (f .GPR)[4]! ra sa sb dqa dqb dq' pa pb pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  have hloop := strcmp_loop (E := E) (Φ := Φ) (ra := ra) (dqa := dqa) (dqb := dqb) (dq' := dq')
    h0a h0b (rfl : Gr[4]! = _) hra hrb hpr'
  iintro #Hc Ha Hb Hr HK
  -- movzbl (%rdi),%edx; xor %eax,%eax; test %dl,%dl; jne 4107ac
  xstep Hc with Ha (v := (sa ++ [0]).getD 0 0)
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.load1 (i := 0) (by simp)
  · simpa using hdat.readable hfit hra (n := 1) (off := 0) (by simp)
  xstep Hc
  xstep Hc
  xstep Hc
  have hza := cstr_getD_eq_zero h0a (j := 0) (by omega)
  by_cases hl : 0 = sa.length
  · rw [hza.2 hl] at hrip
    rw [if_neg (by decide)] at hrip
    -- jmp 4107c9; movzbl (%rsi),%ecx; jmp 4107b7; sub %ecx,%eax; ret
    xstep Hc
    xstep Hc with Hb (v := (sb ++ [0]).getD 0 0)
    · simpa using (huser 0 (by simp)).canonical
    · simpa using hdat.load1 (i := 0) (by simp)
    · simpa using hdat.readable hfit hrb (n := 1) (off := 0) (by simp)
    xstep Hc
    have e := hgpr
    xstep Hc
    simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr
    have hzb := cstr_getD_eq_zero h0b (j := 0) (by omega)
    iapply (strcmp_exit rfl hpr' hcfg (.inl hrip) _ (BitVec.setWidth 64 ((sb ++ [0]).getD 0 0))
      (BitVec.setWidth 64 ((sa ++ [0]).getD 0 0)) (by rw [hgpr]; vset_ext)
      (fun h => eq_of_take_len hl.symm (hzb.1 (neg_byte_eq_zero h)).symm (by simp))) $$ Hc Ha Hb Hr HK
  rw [if_pos (by rw [beq_eq_false_iff_ne.2 (mt hza.1 hl)]; decide)] at hrip
  iapply (hloop (sa.length - 1) 0 (by omega) f hcfg hrip Gr[1]! (by rw [hgpr]; vset_ext) (by simp))
    $$ Hc Ha Hb Hr HK
end SafeJIT.X86.Sep