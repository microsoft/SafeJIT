import SafeJIT.X86.Jit.XCpDbgLib
import SafeJIT.X86.BridgeMemAluSib7

set_option linter.unusedSectionVars false

/-! # `dump_jit`: the bytes of the machine code, 16 per line (`0x4118e0` … `0x411a28`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
omit G HG in
theorem xcd_jl (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ a < b := by
  have h : ∀ x y : BitVec 32, x < 0x80000000#32 → y < 0x80000000#32 →
      ((BitVec.ofBool (x - y).msb ≠ BitVec.ofBool (x.ssubOverflow y)) ↔ x < y) := by
    intro x y; bv_decide
  rw [h _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.lt_def]
  simp only [BitVec.toNat_ofNat]; omega

omit G HG in
theorem xcd_jge (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb =
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ b ≤ a := by
  have h := xcd_jl a b ha hb
  exact ⟨fun hc => Nat.not_lt.1 (fun hl => h.2 hl hc),
    fun hc => Decidable.byContradiction fun hn => absurd (h.1 hn) (by omega)⟩

omit G HG in
theorem xcd_jle (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ a ≤ b := by
  have h : ∀ x y : BitVec 32, x < 0x80000000#32 → y < 0x80000000#32 →
      ((BitVec.ofBool (x - y == 0) = 1#1 ∨ BitVec.ofBool (x - y).msb ≠ BitVec.ofBool (x.ssubOverflow y)) ↔
        x ≤ y) := by
    intro x y; bv_decide
  rw [h _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.le_def]
  simp only [BitVec.toNat_ofNat]; omega

omit G HG in
theorem xcd_lea15 (i : Nat) (h : i + 15 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 (i + 15) + 18446744073709551601#64)) = BitVec.ofNat 64 i := by
  bv_omega

omit G HG in
theorem xcd_r12 (i e : Nat) (hie : i < e) (he : e < 2 ^ 29) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (e + 14) - BitVec.ofNat 32 (i + 15)) + BitVec.ofNat 64 i =
      BitVec.ofNat 64 (e - 1) := by
  bv_omega

omit G HG in
theorem xcd_lea16 (i : Nat) (h : i + 31 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (i + 15) + 16#64)) = BitVec.ofNat 64 (i + 31) := by
  bv_omega

omit G HG in
theorem xcd_sx (st : Nat) (h : st < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 st) = BitVec.ofNat 64 st := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

omit G HG in
theorem xcd_lo15 {x : BitVec 64} {st : Nat} (hx : x.setWidth 32 = BitVec.ofNat 32 st) (h : st + 15 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (x + 15#64)) = BitVec.ofNat 64 (st + 15) := by
  bv_omega

omit G HG in
theorem xcd_zx (q : Nat) (hq : q < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 q) = BitVec.ofNat 64 q := by
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G HG in
theorem xcd_e14 (e : Nat) (h : e + 14 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 e) + 14#64)) =
      BitVec.ofNat 64 (e + 14) := by
  bv_omega

variable [SafeJIT.Holds fprintf_spec.Stmt] [SafeJIT.Holds fputc_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x411919` → `0x411933`: the bytes `k … min(e - 1, i + 15)` of the code `C` at `v`
(`r15 = k`, `r14 = e - 1`, `ebx = i + 15`). -/
theorem xcd_byte {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm pc : Perm} {S pe v : Addr} {C : List Byte}
    {K i e k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x411919#64) (h4 : (f .GPR)[4]! = S) (h12 : (f .GPR)[12]! = pe)
    (h13 : (f .GPR)[13]! = v) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 k)
    (h14 : (f .GPR)[14]! = BitVec.ofNat 64 (e - 1)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 (i + 15))
    (hik : i ≤ k) (hk : k ≤ i + 15) (hke : k < e) (heC : e ≤ C.length) (hC : C.length < 2 ^ 29)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) (hpc : pc.r = true) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ bytesQ v .discard pc C -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x411933#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[3]! = (f .GPR)[3]! ∧
          (f' .GPR)[5]! = (f .GPR)[5]! ∧ (f' .GPR)[12]! = pe ∧ (f' .GPR)[13]! = v⌝ -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨n, hn⟩ : ∃ n, e - k = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing f k with
  | ind n IH =>
  iintro #HC #Hpe #HCv Hs HW K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xcd_dc $$ Ht
  ihave #HF := (rtCtx_ro.trans (roImg_bytes xcd_ro_by)) $$ HC
  generalize hG : f .GPR = G0 at *
  ihave HCx : bytesQ v .discard pc C $$ []
  · iexact HCv
  xstep Hc with HCx (v := C.getD k 0)
  · rw [h13, h15, BitVec.add_zero]; exact (huser k (by omega)).canonical
  · rw [h13, h15, BitVec.add_zero]; exact hdat.load1 (by omega)
  · rw [h13, h15, BitVec.add_zero]; simpa using hdat.readable hfit hpc (n := 1) (off := k) (by omega)
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hr⟩ := (xcd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xcd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x41192e#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; rfl
  have q6 : (f .GPR)[6]! = 0x419ca2#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h12
  have q2 : (f .GPR)[2]! = BitVec.setWidth 64 (C.getD k 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  obtain ⟨mr, hmr, hV⟩ := xcd_by_fmt (BitVec.setWidth 64 (C.getD k 0))
  ihave %hpm := rtCtx_pm $$ HC
  have M := xcd_fprintf (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra)
    (dqf := .discard) (pf := pm) (fs := xcdByF) (args := [BitVec.setWidth 64 (C.getD k 0)]) (ss := [])
    hcfg hrip q4 hal hK hK1 q7 hpm (by decide +kernel) (by decide +kernel)
    (fun R hR => xcd_by_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2))
    hV (by omega)
  rw [q6] at M
  iapply M $$ HC Hpe Hs HW HF [] Hr
  · simp only [strsAt]; iempintro
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW - -
  rw [hra] at hrip1
  have ks : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := fun i hi => (hk1 i hi).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne])
  have k4 : (f1 .GPR)[4]! = G0[4]! := by rw [h41, h4]; bv_omega
  clear hgpr hk1 h41
  generalize hG1 : f1 .GPR = G1 at *
  have g3 : G1[3]! = G0[3]! := ks 3 (by decide)
  have g5 : G1[5]! = G0[5]! := ks 5 (by decide)
  have g14 : G1[14]! = _ := (ks 14 (by decide)).trans h14
  have g12 : G1[12]! = _ := (ks 12 (by decide)).trans h12
  have g13 : G1[13]! = _ := (ks 13 (by decide)).trans h13
  have g15 : G1[15]! = _ := (ks 15 (by decide)).trans h15
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  case isFalse =>
    iapply K $$ %f [] Hs HW
    ipureintro; rw [hgpr]; exact ⟨hcfg, hrip, k4.trans h4, g3, g5, g12, g13⟩
  have hne : k ≠ e - 1 := by
    intro h; rw [g14, g15, h] at hb; simp at hb
  clear hzf hsf hpf hcf hof hb
  xstep Hc
  have a3 : gpr32 f 3 = BitVec.ofNat 32 (i + 15) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g3, h3]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have a15 : gpr32 f 15 = BitVec.ofNat 32 (k + 1) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [g15]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  clear hzf hsf hpf hcf hof
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  all_goals rw [a3, a15] at hb
  case isTrue =>
    iapply K $$ %f [] Hs HW
    ipureintro; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]
    exact ⟨hcfg, hrip, k4.trans h4, g3, g5, g12, g13⟩
  rw [xcd_jl _ _ (by omega) (by omega)] at hb
  have hm : e - (k + 1) < n := by omega
  have M := IH _ hm (f := f) (k := k + 1) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [k4, h4])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g12])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g13])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [g15]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g14])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g3, h3])
    (by omega) (by omega) (by omega) rfl
  iapply M $$ HC Hpe HCv Hs HW
  iintro %f' %⟨hc', hr', h4', h3', h5', h12', h13'⟩ Hs HW
  iapply K $$ %f' [] Hs HW
  ipureintro
  rw [hgpr] at h3' h5'
  simp (disch := decide) only [vector_set!_getElem!_ne] at h3' h5'
  exact ⟨hc', hr', h4', h3'.trans g3, h5'.trans g5, h12', h13'⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x4118e0` → `0x411a28`: the rows `i, i + 16, …` (below `e`) of the code `C` at `v`
(`ebx = i + 15`, `rbp = i`; `(%rsp) = e`, `0x8(%rsp) = e + 14`). -/
theorem xcd_row {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm pc : Perm} {S pe v : Addr} {C : List Byte}
    {K i e : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4118e0#64) (h4 : (f .GPR)[4]! = S) (h12 : (f .GPR)[12]! = pe)
    (h13 : (f .GPR)[13]! = v) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 (i + 15))
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 i)
    (hie : i < e) (heC : e ≤ C.length) (hC : C.length < 2 ^ 29)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) (hpc : pc.r = true) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ bytesQ v .discard pc C -∗
      bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 e)) -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 (e + 14))) -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x411a28#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[12]! = pe ∧ (f' .GPR)[13]! = v⌝ -∗
        bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 e)) -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 (e + 14))) -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨n, hn⟩ : ∃ n, e - i = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing f i with
  | ind n IH =>
  iintro #HC #Hpe #HCv He He8 Hs HW K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xcd_dc $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HF := (rtCtx_ro.trans (roImg_bytes xcd_ro_rw)) $$ HC
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have a14 : gpr32 f 14 = BitVec.ofNat 32 i := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h3, xcd_lea15 i (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega
  clear hzf hsf hpf hcf hof
  xstep Hc
  ihave ⟨Hs, Hr⟩ := (xcd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xcd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x4118f6#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; rfl
  have q6 : (f .GPR)[6]! = 0x419c98#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h12
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [a14]; apply BitVec.eq_of_toNat_eq; simp; try omega
  obtain ⟨mr, hmr, hV⟩ := xcd_rw_fmt (BitVec.ofNat 64 i)
  have M := xcd_fprintf (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra)
    (dqf := .discard) (pf := pm) (fs := xcdRwF) (args := [BitVec.ofNat 64 i]) (ss := [])
    hcfg hrip q4 hal hK hK1 q7 hpm (by decide +kernel) (by decide +kernel)
    (fun R hR => xcd_rw_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2))
    hV (by omega)
  rw [q6] at M
  iapply M $$ HC Hpe Hs HW HF [] Hr
  · simp only [strsAt]; iempintro
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW - -
  rw [hra] at hrip1
  have ks : ∀ j ∈ calleeSaved, j ≠ 14 → (f1 .GPR)[j]! = G0[j]! := fun j hj hj' => (hk1 j hj).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hj' | simp (disch := decide) only [vector_set!_getElem!_ne])
  have g4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
  have g3 : (f1 .GPR)[3]! = _ := (ks 3 (by decide) (by decide)).trans h3
  have g14 : (f1 .GPR)[14]! = BitVec.ofNat 64 i := (hk1 14 (by decide)).trans (by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h3, xcd_lea15 i (by omega)])
  have g5 : (f1 .GPR)[5]! = _ := (ks 5 (by decide) (by decide)).trans h5
  have g12 : (f1 .GPR)[12]! = _ := (ks 12 (by decide) (by decide)).trans h12
  have g13 : (f1 .GPR)[13]! = _ := (ks 13 (by decide) (by decide)).trans h13
  clear hgpr hk1 h41 ks a14 q2 q4 q6 q7 M
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc with He (v := BitVec.ofNat 32 e)
  all_goals try (rw [g4]; pside)
  have b14 : gpr32 f 14 = BitVec.ofNat 32 i := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g14]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have b0 : gpr32 f 0 = BitVec.ofNat 32 e := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  all_goals rw [b14, b0] at hb
  case isTrue => rw [xcd_jge _ _ (by omega) (by omega)] at hb; omega
  clear hzf hsf hpf hcf hof hb
  xstep Hc with He8 (v := BitVec.ofNat 32 (e + 14))
  all_goals try (rw [g4]; pside)
  xstep Hc
  have c14 : gpr32 f 14 = BitVec.ofNat 32 (e + 14) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have c3 : gpr32 f 3 = BitVec.ofNat 32 (i + 15) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g3]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [c14, c3, g5, xcd_r12 i e hie (by omega)] at hgpr
  iapply xcd_byte (k := i) (i := i) (e := e) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g12)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g13)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g3)
    (by omega) (by omega) hie heC hC hal hK hK1 hpc $$ HC Hpe HCv Hs HW
  iintro %f2 %⟨hcfg2, hrip2, h42, h32, h52, h122, h132⟩ Hs HW
  rw [hgpr] at h32 h52
  simp (disch := decide) only [vector_set!_getElem!_ne] at h32 h52
  rw [g3] at h32; rw [g5] at h52
  clear hgpr
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave ⟨Hs, Hr⟩ := (xcd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xcd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x411944#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [h42])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h42])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h42]; rfl
  have q6 : (f .GPR)[6]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h122
  iapply xcd_fputc (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra)
    hcfg hrip q4 hK (by omega) q6 $$ HC Hpe Hs HW Hr
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW
  rw [hra] at hrip1
  have ks : ∀ j ∈ calleeSaved, j ≠ 5 → (f1 .GPR)[j]! = G2[j]! := fun j hj hj' => (hk1 j hj).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hj' | simp (disch := decide) only [vector_set!_getElem!_ne])
  have g4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
  have g3 : (f1 .GPR)[3]! = _ := (ks 3 (by decide) (by decide)).trans h32
  have g5 : (f1 .GPR)[5]! = BitVec.ofNat 64 (i + 16) := (hk1 5 (by decide)).trans (by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h52]; bv_omega)
  have g12 : (f1 .GPR)[12]! = _ := (ks 12 (by decide) (by decide)).trans h122
  have g13 : (f1 .GPR)[13]! = _ := (ks 13 (by decide) (by decide)).trans h132
  clear hgpr hk1 h41 ks q4 q6
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc
  have e3' : (f .GPR)[3]! = BitVec.ofNat 64 (i + 15) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g3
  have e0 : (f .GPR)[0]! = BitVec.ofNat 64 (i + 31) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [g3]; exact xcd_lea16 i (by omega)
  have e4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4
  xstep Hc
  have d3 : gpr32 f 3 = BitVec.ofNat 32 (i + 16) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [e3']; apply BitVec.eq_of_toNat_eq; simp; try omega
  have d0 : (f .GPR)[0]! = BitVec.ofNat 64 (i + 31) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g3]; exact xcd_lea16 i (by omega)
  have d4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4
  clear hzf hsf hpf hcf hof
  xstep Hc with He (v := BitVec.ofNat 32 e)
  all_goals try (first | (rw [d4]; pside) | (rw [g4]; pside))
  xstep Hc
  split at hrip <;> rename_i hb
  all_goals try rw [d3] at hb
  case isTrue =>
    iapply K $$ %f [] He He8 Hs HW
    ipureintro; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]
    exact ⟨hcfg, hrip, g4, g12, g13⟩
  rw [xcd_jle _ _ (by omega) (by omega)] at hb
  clear hzf hsf hpf hcf hof
  have d0' : gpr32 f 0 = BitVec.ofNat 32 (i + 31) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g3, xcd_lea16 i (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  rw [d0'] at hgpr
  have hm : e - (i + 16) < n := by omega
  iapply IH _ hm (f := f) (i := i + 16) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g12)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g13)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; try omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g5)
    (by omega) rfl $$ HC Hpe HCv He He8 Hs HW K

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x4118b0` → `0x411a37`: the code bytes `st … e - 1` of the instruction `pc`
(`edx = st`, `r8 = r14 = q`, `r15 = p`; `(%rsp) = e`). -/
theorem xcd_rows {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm pc : Perm} {S pe v p : Addr} {C : List Byte}
    {K st e q : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4118b0#64) (h4 : (f .GPR)[4]! = S) (h12 : (f .GPR)[12]! = pe)
    (h13 : (f .GPR)[13]! = v) (h15 : (f .GPR)[15]! = p)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 st) (h8 : (f .GPR)[8]! = BitVec.ofNat 64 q)
    (h14 : (f .GPR)[14]! = BitVec.ofNat 64 q)
    (hst : st ≤ C.length) (heC : e ≤ C.length) (hC : C.length < 2 ^ 29) (hq : q < 2 ^ 31)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) (hpc : pc.r = true) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ bytesQ v .discard pc C -∗
      bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 e)) -∗ slots (S + 8#64) 1 -∗
      slots (S + 0x10#64) 1 -∗ slots (S + 0x18#64) 1 -∗ slots (S + 0x20#64) 1 -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x411a37#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[8]! = BitVec.ofNat 64 q ∧
          (f' .GPR)[14]! = BitVec.ofNat 64 q ∧ (f' .GPR)[12]! = pe ∧ (f' .GPR)[13]! = v ∧
          (f' .GPR)[15]! = p⌝ -∗
        bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 e)) -∗ slots (S + 8#64) 1 -∗
        slots (S + 0x10#64) 1 -∗ slots (S + 0x18#64) 1 -∗ slots (S + 0x20#64) 1 -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hpe #HCv He H8 H10 H18 H20 Hs HW K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xcd_dc $$ Ht
  generalize hG : f .GPR = G0 at *
  xstep Hc with He (v := BitVec.ofNat 32 e)
  all_goals try (rw [h4]; pside)
  xstep Hc
  have a2 : gpr32 f 2 = BitVec.ofNat 32 st := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2
  xstep Hc
  xstep Hc
  rw [a2, xcd_sx st (by omega), xcd_lo15 h2 (by omega), xcd_e14 e (by omega)] at hgpr
  have b2 : gpr32 f 2 = BitVec.ofNat 32 st := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2
  have b0 : gpr32 f 0 = BitVec.ofNat 32 e := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  clear hzf hsf hpf hcf hof
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  all_goals rw [b2, b0] at hb
  case isTrue =>
    iapply K $$ %f [] He H8 H10 H18 H20 Hs HW
    ipureintro; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]
    exact ⟨hcfg, hrip, h4, h8, h14, h12, h13, h15⟩
  rw [xcd_jge _ _ (by omega) (by omega)] at hb
  clear hzf hsf hpf hcf hof
  ihave ⟨%w10, H10⟩ := xcd_unslot $$ H10
  ihave ⟨%w18, H18⟩ := xcd_unslot $$ H18
  ihave ⟨%x20, %y20, H20, H24⟩ := xcd_s2h $$ H20
  ihave H24 : bytesAt (S + 0x24#64) rwPerm (bytesOf 4 y20) $$ [H24]
  · rw [show S + 0x24#64 = S + 0x20#64 + 4#64 by bv_omega]; iexact H24
  ihave ⟨%x8, %y8, H8, H8'⟩ := xcd_s2h $$ H8
  xstep Hc with H10 writes (bytesOf 8 p)
  all_goals try rw [h4]
  all_goals try rw [h15]
  all_goals try mside
  xstep Hc with H18 writes (bytesOf 8 (BitVec.ofNat 64 q))
  all_goals try rw [h4]
  all_goals try rw [h8]
  all_goals try mside
  have b14 : gpr32 f 14 = BitVec.ofNat 32 q := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h14]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with H24 writes (bytesOf 4 (BitVec.ofNat 32 q))
  all_goals try rw [h4]
  all_goals try rw [b14]
  all_goals try pside
  have b1 : gpr32 f 1 = BitVec.ofNat 32 (e + 14) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with H8 writes (bytesOf 4 (BitVec.ofNat 32 (e + 14)))
  all_goals try rw [h4]
  all_goals try rw [b1]
  all_goals try pside
  xstep Hc
  have r3 : (f .GPR)[3]! = BitVec.ofNat 64 (st + 15) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have r5 : (f .GPR)[5]! = BitVec.ofNat 64 st := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have r4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have r12 : (f .GPR)[12]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have r13 : (f .GPR)[13]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13
  iapply (xcd_row (i := st) (e := e) (K := K) hcfg hrip r4 r12 r13 r3 r5 (by omega) heC hC hal hK hK1 hpc)
    $$ HC Hpe HCv He H8 Hs HW
  iintro %f1 %⟨c1, ri1, g41, g121, g131⟩ He H8 Hs HW
  clear hzf hsf hpf hcf hof
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc with H10 (v := p)
  all_goals try (rw [g41]; mside)
  xstep Hc with H18 (v := BitVec.ofNat 64 q)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g41]; mside)
  all_goals try (rw [g41]; mside)
  xstep Hc with H24 (v := BitVec.ofNat 32 q)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g41]; pside)
  all_goals try (rw [g41]; pside)
  ihave H8 : slots (S + 8#64) 1 $$ [H8 H8']
  · iapply xcd_h2s; isplitl [H8]
    · iexact H8
    · iexact H8'
  ihave H20 : slots (S + 0x20#64) 1 $$ [H20 H24]
  · iapply xcd_h2s; isplitl [H20]
    · iexact H20
    · rw [show S + 0x20#64 + 4#64 = S + 0x24#64 by bv_omega]; iexact H24
  ihave H10 := xcd_slot $$ H10
  ihave H18 := xcd_slot $$ H18
  iapply K $$ %f [] He H8 H10 H18 H20 Hs HW
  ipureintro; rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [xcd_zx q (by omega)]
  exact ⟨hcfg, hrip, g41, by trivial, by trivial, g121, g131, by trivial⟩

end SafeJIT.X86.Sep
