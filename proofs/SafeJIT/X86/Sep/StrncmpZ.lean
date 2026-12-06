import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.StrncmpZ
import SafeJIT.X86.Sep.Strncmp
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges

/-! `strncmp` with `strncmpz_spec` (EAX zero only if the strings agree), as `SafeJIT.X86.Sep.Strncmp`. -/
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ArchSem LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem strncmpz_sub {a b : BitVec 8}
    (h : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 a) -
      BitVec.setWidth 32 (BitVec.setWidth 64 b))).setWidth 32 = 0) : a = b := by
  bv_decide

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {sa sb : List Byte} {dqa dqb dq' : DFrac}
  {pa pb pm' : Perm} {Gr : Vector (BitVec 64) 16} {n : Nat}

theorem strncmpz_exit (hsp : Gr[4]! = sp) (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40ae61#64 ∨ f .RIP = 0x40ae6a#64) (r0 r1 r8 : BitVec 64)
    (hgpr : f .GPR = ((Gr.set! 0 r0).set! 1 r1).set! 8 r8) (hr : r0.setWidth 32 = 0 → sa.take n = sb.take n) :
    ⊢ codeAt 0x40ae30#64 strncmpCode -∗ bytesQ Gr[7]! dqa pa (sa ++ [0]) -∗
      bytesQ Gr[6]! dqb pb (sb ++ [0]) -∗ bytesQ sp dq' pm' (qword ra) -∗
      strncmpZK E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Ha Hb Hr HK
  subst hsp
  rcases hrip with hrip | hrip <;>
  · xstep Hc with Hr (v := ra)
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f %⟨hcfg, hrip, r0, r1, r8, hgpr, hr⟩ Ha Hb Hr

/-- The loop at `0x40ae4d`, at byte `i`. -/
abbrev strncmpZLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (sa sb : List Byte)
    (dqa dqb dq' : DFrac) (pa pb pm' : Perm) (Gr : Vector (BitVec 64) 16) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x40ae4d#64 → ∀ r1 r8 : BitVec 64,
    f .GPR = ((Gr.set! 0 (BitVec.ofNat 64 i)).set! 1 r1).set! 8 r8 → i ≤ sa.length →
    sa.take i = sb.take i →
    ⊢ codeAt 0x40ae30#64 strncmpCode -∗ bytesQ Gr[7]! dqa pa (sa ++ [0]) -∗
      bytesQ Gr[6]! dqb pb (sb ++ [0]) -∗ bytesQ sp dq' pm' (qword ra) -∗
      strncmpZK E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 400000 in
theorem strncmpz_iter (h0a : (0 : Byte) ∉ sa) (h0b : (0 : Byte) ∉ sb) (hn : Gr[2]!.toNat = n)
    (hsp : Gr[4]! = sp) (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true)
    (i : Nat) (hi : i < n)
    (hnext : i + 1 < n → strncmpZLoop E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr (i + 1)) :
    strncmpZLoop E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr i := by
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
      iapply (strncmpz_exit hsp hpr' hcfg (.inr hrip) _ (BitVec.setWidth 64 ((sa ++ [0]).getD i 0))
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
      iapply (strncmpz_exit hsp hpr' hcfg (.inr hrip) _ (BitVec.setWidth 64 ((sa ++ [0]).getD i 0))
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
    iapply (strncmpz_exit hsp hpr' hcfg (.inl hrip) _ (BitVec.setWidth 64 ((sa ++ [0]).getD i 0))
      (BitVec.setWidth 64 ((sb ++ [0]).getD i 0)) (by rw [hgpr, vector_set!_018])
      (fun h => absurd (strncmpz_sub h) he)) $$ Hc Ha Hb Hr HK

theorem strncmpz_loop (h0a : (0 : Byte) ∉ sa) (h0b : (0 : Byte) ∉ sb) (hn : Gr[2]!.toNat = n)
    (hsp : Gr[4]! = sp) (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) :
    ∀ k i, i + k + 1 = n → strncmpZLoop E Φ sp ra n sa sb dqa dqb dq' pa pb pm' Gr i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact strncmpz_iter h0a h0b hn hsp hra hrb hpr' i (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact strncmpz_iter h0a h0b hn hsp hra hrb hpr' i (by omega) fun _ => ih (i + 1) (by omega)

end

spec_holds strncmpz_spec := by
  replace hrip : f .RIP = 0x40ae30#64 := hrip
  generalize hG : f .GPR = Gr at *
  have hloop := strncmpz_loop (E := E) (Φ := Φ) (ra := ra) (dqa := dqa) (dqb := dqb) (dq' := dq')
    h0a h0b hn (rfl : Gr[4]! = _) hra hrb hpr'
  iintro #Ht Ha Hb Hr HK
  ihave #Hc := strncmp_code $$ Ht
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
    iapply (strncmpz_exit rfl hpr' hcfg (.inr hrip) _ Gr[1]! Gr[8]! (by rw [hgpr]; vset_ext)
      (fun _ => by simp)) $$ Hc Ha Hb Hr HK
  rw [if_neg (by
    rw [beq_eq_false_iff_ne.2 (fun h => h0 (by rw [← hn]; simp at h ⊢; simp [h]))]; decide)] at hrip
  -- xor %eax,%eax; jmp 4107ed
  xstep Hc
  xstep Hc
  iapply (hloop (n - 1) 0 (by omega) f hcfg hrip Gr[1]! Gr[8]! (by rw [hgpr]; vset_ext) (by omega)
    (by simp)) $$ Hc Ha Hb Hr HK
end SafeJIT.X86.Sep
