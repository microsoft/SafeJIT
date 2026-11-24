import SafeJIT.X86.Jit.XG.FlushBelowL

/-! `flush_below(j, d)` (`0x40cf90`): `Jit.flushBelow`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xfb_test (D P : Nat) (hD : D ≤ 30001) (hP : P < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 D - BitVec.ofNat 32 P == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 D - BitVec.ofNat 32 P).msb ≠ 0) ↔ D ≤ P := by
  have hx : BitVec.ofNat 32 D ≤ 30001#32 := by rw [BitVec.le_def]; simp; omega
  have hy : BitVec.ofNat 32 P < 2147483648#32 := by rw [BitVec.lt_def]; simp; omega
  have key : (BitVec.ofBool (BitVec.ofNat 32 D - BitVec.ofNat 32 P == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 D - BitVec.ofNat 32 P).msb ≠ 0) ↔
      BitVec.ofNat 32 D ≤ BitVec.ofNat 32 P := by
    revert hx hy; generalize BitVec.ofNat 32 D = x; generalize BitVec.ofNat 32 P = y; bv_decide
  rw [key, BitVec.le_def]; simp; omega

theorem xfb_cmov (D P : Nat) (hD : D ≤ 30001) (hP : P < D) :
    (if BitVec.ofBool (BitVec.ofNat 32 D - BitVec.ofNat 32 P - 4#32 == 0) = 1#1 ∨
        BitVec.ofBool (BitVec.ofNat 32 D - BitVec.ofNat 32 P - 4#32).msb ≠
          BitVec.ofBool ((BitVec.ofNat 32 D - BitVec.ofNat 32 P).ssubOverflow 4#32) then
      BitVec.ofNat 32 D - BitVec.ofNat 32 P else 4#32) = BitVec.ofNat 32 (min (D - P) 4) := by
  have hs : BitVec.ofNat 32 D - BitVec.ofNat 32 P = BitVec.ofNat 32 (D - P) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hs]
  have hx : BitVec.ofNat 32 (D - P) ≤ 30001#32 := by rw [BitVec.le_def]; simp; omega
  have key : (BitVec.ofBool (BitVec.ofNat 32 (D - P) - 4#32 == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 (D - P) - 4#32).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 (D - P)).ssubOverflow 4#32)) ↔ BitVec.ofNat 32 (D - P) ≤ 4#32 := by
    revert hx; generalize BitVec.ofNat 32 (D - P) = x; bv_decide
  rw [BitVec.le_def] at key
  by_cases h4 : D - P ≤ 4
  · rw [if_pos (key.2 (by simp; omega)), Nat.min_eq_left h4]
  · rw [if_neg (fun h => h4 (by have := key.1 h; simp at this; omega)), Nat.min_eq_right (by omega)]

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds load_const_spec.Stmt]
variable [SafeJIT.Holds materialize_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds flush_below_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40cf90#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  obtain ⟨B, hB, hBl⟩ := xfb_flushN e.i (min (d - s.pb).toNat 4) s.pb s
  rw [xfb_model, hB]
  generalize hT : (if (s.pb : Int) < d then { ({ s with buf := B } : Jit.JS) with pb := d.toNat }
    else { s with buf := B }) = T
  have htg : (if (s.pb : Int) < d then { s with buf := B, pb := d.toNat } else { s with buf := B }) = T := hT
  clear hT
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xfbCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 by rfl]
  ihave ⟨Hs1, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w12, P12⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w13, P13⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 32 + 8 = sp - 24 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  have hd' : BitVec.ofInt 32 d = BitVec.ofNat 32 d.toNat := by
    have hdd : d = ((d.toNat : Nat) : Int) := by omega
    conv => lhs; rw [hdd]
    exact BitVec.ofInt_natCast _ _
  -- push %r13; mov %esi,%r13d; push %r12; mov %r13d,%eax; mov $4,%r12d; push %rbp; push %rbx
  rw [ptsN_eq_bytes 8 (sp - 8) w13]
  xstep Hc with P13 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  have e6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 d.toNat := by xreg; rw [h6, hd']
  xstep Hc
  have y4 : (f .GPR)[4]! = sp - 8 := by xreg; rw [hsp]
  have y13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 d.toNat := by
    xreg; unfold gpr32; rw [e6]; simp
  have y7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have yk : ∀ i ∈ calleeSaved, i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi a
    have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr e6
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (sp - 16) w12]
  xstep Hc with P12 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [show G1[4]! - 8 = sp - 16 by rw [y4]; bv_omega])
  all_goals try (rw [yk 12 (by simp [calleeSaved]) (by decide)])
  all_goals try mside
  have p13 : gpr32 f 13 = BitVec.ofNat 32 d.toNat := by unfold gpr32; xreg; exact y13
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [show G1[4]! - 8 - 8 = sp - 24 by rw [y4]; bv_omega])
  all_goals try (rw [yk 5 (by simp [calleeSaved]) (by decide)])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) w3]
  xstep Hc with P3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [show G1[4]! - 8 - 8 - 8 = sp - 32 by rw [y4]; bv_omega])
  all_goals try (rw [yk 3 (by simp [calleeSaved]) (by decide)])
  all_goals try mside
  xstep Hc
  xstep Hc
  have z4 : (f .GPR)[4]! = sp - 40 := by xreg; rw [y4]; bv_omega
  have z3 : (f .GPR)[3]! = e.j := by xreg; exact y7
  have z7 : (f .GPR)[7]! = e.j := by xreg; exact y7
  have z0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 d.toNat := by xreg; rw [p13]; simp
  have z12 : (f .GPR)[12]!.setWidth 32 = 4#32 := by xreg; rfl
  have z13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 d.toNat := by xreg; exact y13
  have zk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi a b c d
    have hx : i ≠ 0 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact yk i hi d
  clear hgpr y4 y7 y13 yk p13
  generalize hG2 : f .GPR = G2 at *
  -- mov 0x17c(%rdi),%esi; sub %esi,%eax; cmp %r12d,%eax; cmovle %eax,%r12d; test %eax,%eax; jle
  ihave ⟨%hv, %pk, %pa, Hpb, Hpk, Mk, Hpa, Ma, HC⟩ := xfb_open (b := s.buf) $$ HW
  have hpb : s.pb < 2 ^ 31 := hv.1
  rw [ptsN_eq_bytes 4 (e.j + 380#64) (BitVec.ofNat 32 s.pb)]
  xstep Hc with Hpb (v := BitVec.ofNat 32 s.pb)
  all_goals try (rw [z7])
  all_goals try pside
  have a0 : gpr32 f 0 = BitVec.ofNat 32 d.toNat := by unfold gpr32; xreg; exact z0
  have a6 : gpr32 f 6 = BitVec.ofNat 32 s.pb := by unfold gpr32; xreg; simp
  xstep Hc
  rw [a0, a6] at hzf hsf hof
  have b0 : gpr32 f 0 = BitVec.ofNat 32 d.toNat - BitVec.ofNat 32 s.pb := by unfold gpr32; xreg; rw [a0, a6]; simp
  have b12 : gpr32 f 12 = 4#32 := by unfold gpr32; xreg; exact z12
  xstep Hc
  rw [b0, b12] at hzf hsf hof
  have c0 : gpr32 f 0 = BitVec.ofNat 32 d.toNat - BitVec.ofNat 32 s.pb := by unfold gpr32; xreg; rw [a0, a6]; simp
  have c12 : gpr32 f 12 = 4#32 := by unfold gpr32; xreg; exact z12
  xstep Hc
  rw [c0, c12] at hgpr
  have d0 : gpr32 f 0 = BitVec.ofNat 32 d.toNat - BitVec.ofNat 32 s.pb := by unfold gpr32; xreg; rw [a0, a6]; simp
  xstep Hc
  rw [d0] at hzf hsf
  xstep Hc
  have hcnd := xfb_test d.toNat s.pb (by omega) hpb
  have t4 : (f .GPR)[4]! = sp - 40 := by xreg; exact z4
  have t3 : (f .GPR)[3]! = e.j := by xreg; exact z3
  have t6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 s.pb := by xreg; simp
  have t13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 d.toNat := by xreg; exact z13
  have tk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi a b c d
    have hx : i ≠ 0 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact zk i hi a b c d
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave HW := HC $$ %s.pb %hpb Hpb Hpk Mk Hpa Ma
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  split at hrip <;> rename_i hz
  · have hle := hcnd.1 hz
    have hm0 : min (d - s.pb).toNat 4 = 0 := by omega
    rw [hm0] at hB
    have hB' : s.buf = B := congrArg Jit.JS.buf hB
    subst hB'
    iapply (xfb_tail (s := s) (d := d) (B := s.buf) hpm hn hn8 hd0 hd htg f hcfg hrip t4 t3 t6 t13 tk) $$
      HP HW Hs1 P3 P5 P12 P13 Hr Hk
  · have hlt : s.pb < d.toNat := Nat.lt_of_not_le (fun h => hz (hcnd.2 h))
    have t12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (min (d - s.pb).toNat 4) := by
      xreg; rw [xfb_cmov d.toNat s.pb (by omega) hlt, show (d - s.pb).toNat = d.toNat - s.pb by omega]; simp
    clear hgpr
    generalize hG3 : f .GPR = G3 at *
    -- xor %ebp,%ebp
    xstep Hc
    obtain ⟨c', hc'⟩ : ∃ c', min (d - s.pb).toNat 4 = c' + 1 := ⟨min (d - s.pb).toNat 4 - 1, by omega⟩
    iapply (xfb_loop (c := min (d - s.pb).toNat 4) hpm hn hal hn8 hd0 hd rfl htg (by omega) c' 0 s.buf f
      (by omega) (by rw [Nat.add_zero, ← hc']; exact hB) (by omega) hcfg hrip
      (by xreg; exact t4) (by xreg; exact t3) (by xreg; rfl) (by xreg; exact t6) (by xreg; exact t12)
      (by xreg; exact t13)
      (by intro i hi a b c d; have hx : i ≠ 5 := b; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact tk i hi a b c d)) $$
      HP HW Hs1 P3 P5 P12 P13 Hr Hk

end SafeJIT.X86.Sep
