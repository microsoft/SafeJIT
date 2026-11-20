import SafeJITX86.Jit.XJcDbgLib

set_option linter.unusedSectionVars false

/-! # `dump_jit`: the bytes of the machine code, 16 per line (`0x410070` … `0x410120`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
omit G HG in
theorem xjd_jl (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ a < b := by
  have h : ∀ x y : BitVec 32, x < 0x80000000#32 → y < 0x80000000#32 →
      ((BitVec.ofBool (x - y).msb ≠ BitVec.ofBool (x.ssubOverflow y)) ↔ x < y) := by
    intro x y; bv_decide
  rw [h _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.lt_def]
  simp only [BitVec.toNat_ofNat]; omega

omit G HG in
theorem xjd_jge (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb =
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ b ≤ a := by
  have h := xjd_jl a b ha hb
  exact ⟨fun hc => Nat.not_lt.1 (fun hl => h.2 hl hc),
    fun hc => Decidable.byContradiction fun hn => absurd (h.1 hn) (by omega)⟩

omit G HG in
theorem xjd_lea15 (i : Nat) (h : i + 15 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 (i + 15) + 18446744073709551601#64)) = BitVec.ofNat 64 i := by
  bv_omega

omit G HG in
theorem xjd_r12 (i e : Nat) (hie : i < e) (he : e < 2 ^ 29) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (e + 14) - BitVec.ofNat 32 (i + 15)) + BitVec.ofNat 64 i =
      BitVec.ofNat 64 (e - 1) := by
  bv_omega

omit G HG in
theorem xjd_lea16 (i : Nat) (h : i + 31 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (i + 15) + 16#64)) = BitVec.ofNat 64 (i + 31) := by
  bv_omega

omit G HG in
theorem xjd_sx (st : Nat) (h : st < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 st) = BitVec.ofNat 64 st := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

omit G HG in
theorem xjd_lo15 {x : BitVec 64} {st : Nat} (hx : x.setWidth 32 = BitVec.ofNat 32 st) (h : st + 15 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (x + 15#64)) = BitVec.ofNat 64 (st + 15) := by
  bv_omega

omit G HG in
theorem xjd_zx (q : Nat) (hq : q < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 q) = BitVec.ofNat 64 q := by
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G HG in
theorem xjd_e14 (e : Nat) (h : e + 14 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 e) + 14#64)) =
      BitVec.ofNat 64 (e + 14) := by
  bv_omega

variable [SafeJIT.Holds fprintf_spec.Stmt] [SafeJIT.Holds fputc_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x4100a9` → `0x4100c2`: the bytes `k … min(e - 1, i + 15)` of the code `C` at `v`
(`r15 = k`, `r12 = e - 1`, `ebx = i + 15`). -/
theorem xjd_byte {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm pc : Perm} {S pe v : Addr} {C : List Byte}
    {K i e k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4100a9#64) (h4 : (f .GPR)[4]! = S) (h13 : (f .GPR)[13]! = pe)
    (h14 : (f .GPR)[14]! = v) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 k)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 (e - 1)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 (i + 15))
    (hik : i ≤ k) (hk : k ≤ i + 15) (hke : k < e) (heC : e ≤ C.length) (hC : C.length < 2 ^ 29)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) (hpc : pc.r = true) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ bytesQ v .discard pc C -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x4100c2#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[3]! = (f .GPR)[3]! ∧
          (f' .GPR)[5]! = (f .GPR)[5]! ∧ (f' .GPR)[13]! = pe ∧ (f' .GPR)[14]! = v⌝ -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨n, hn⟩ : ∃ n, e - k = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing f k with
  | ind n IH =>
  iintro #HC #Hpe #HCv Hs HW K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_dc $$ Ht
  ihave #HF := (rtCtx_ro.trans (roImg_bytes xjd_ro_by)) $$ HC
  generalize hG : f .GPR = G0 at *
  ihave HCx : bytesQ v .discard pc C $$ []
  · iexact HCv
  xstep Hc with HCx (v := C.getD k 0)
  · rw [h14, h15]; exact (huser k (by omega)).canonical
  · rw [h14, h15]; exact hdat.load1 (by omega)
  · rw [h14, h15]; simpa using hdat.readable hfit hpc (n := 1) (off := k) (by omega)
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x4100bd#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; rfl
  have q6 : (f .GPR)[6]! = 0x41989a#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h13
  have q2 : (f .GPR)[2]! = BitVec.setWidth 64 (C.getD k 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  obtain ⟨mr, hmr, hV⟩ := xjd_by_fmt (BitVec.setWidth 64 (C.getD k 0))
  ihave %hpm := rtCtx_pm $$ HC
  have M := xjd_fprintf (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra)
    (dqf := .discard) (pf := pm) (fs := xjdByF) (args := [BitVec.setWidth 64 (C.getD k 0)]) (ss := [])
    hcfg hrip q4 hal hK hK1 q7 hpm (by decide +kernel) (by decide +kernel)
    (fun R hR => xjd_by_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2))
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
  have g12 : G1[12]! = _ := (ks 12 (by decide)).trans h12
  have g13 : G1[13]! = _ := (ks 13 (by decide)).trans h13
  have g14 : G1[14]! = _ := (ks 14 (by decide)).trans h14
  have g15 : G1[15]! = _ := (ks 15 (by decide)).trans h15
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  case isFalse =>
    iapply K $$ %f [] Hs HW
    ipureintro; rw [hgpr]; exact ⟨hcfg, hrip, k4.trans h4, g3, g5, g13, g14⟩
  have hne : k ≠ e - 1 := by
    intro h; rw [g12, g15, h] at hb; simp at hb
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
    exact ⟨hcfg, hrip, k4.trans h4, g3, g5, g13, g14⟩
  rw [xjd_jl _ _ (by omega) (by omega)] at hb
  have hm : e - (k + 1) < n := by omega
  have M := IH _ hm (f := f) (k := k + 1) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [k4, h4])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g13])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g14])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [g15]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g12])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g3, h3])
    (by omega) (by omega) (by omega) rfl
  iapply M $$ HC Hpe HCv Hs HW
  iintro %f' %⟨hc', hr', h4', h3', h5', h13', h14'⟩ Hs HW
  iapply K $$ %f' [] Hs HW
  ipureintro
  rw [hgpr] at h3' h5'
  simp (disch := decide) only [vector_set!_getElem!_ne] at h3' h5'
  exact ⟨hc', hr', h4', h3'.trans g3, h5'.trans g5, h13', h14'⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x410070` → `0x410120`: the rows `i, i + 16, …` (below `e`) of the code `C` at `v`
(`ebx = i + 15`, `rbp = i`; `(%rsp) = e`, `0x8(%rsp) = e + 14`). -/
theorem xjd_row {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm pc : Perm} {S pe v : Addr} {C : List Byte}
    {K i e : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x410070#64) (h4 : (f .GPR)[4]! = S) (h13 : (f .GPR)[13]! = pe)
    (h14 : (f .GPR)[14]! = v) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 (i + 15))
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 i)
    (hie : i < e) (heC : e ≤ C.length) (hC : C.length < 2 ^ 29)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) (hpc : pc.r = true) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ bytesQ v .discard pc C -∗
      bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 e)) -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 (e + 14))) -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x410120#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[13]! = pe ∧ (f' .GPR)[14]! = v⌝ -∗
        bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 e)) -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 (e + 14))) -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨n, hn⟩ : ∃ n, e - i = n := ⟨_, rfl⟩
  induction n using Nat.strongRecOn generalizing f i with
  | ind n IH =>
  iintro #HC #Hpe #HCv He He8 Hs HW K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_dc $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HF := (rtCtx_ro.trans (roImg_bytes xjd_ro_rw)) $$ HC
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have a12 : gpr32 f 12 = BitVec.ofNat 32 i := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h3, xjd_lea15 i (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega
  clear hzf hsf hpf hcf hof
  xstep Hc
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x410086#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; rfl
  have q6 : (f .GPR)[6]! = 0x419890#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h13
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [a12]; apply BitVec.eq_of_toNat_eq; simp; try omega
  obtain ⟨mr, hmr, hV⟩ := xjd_rw_fmt (BitVec.ofNat 64 i)
  have M := xjd_fprintf (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra)
    (dqf := .discard) (pf := pm) (fs := xjdRwF) (args := [BitVec.ofNat 64 i]) (ss := [])
    hcfg hrip q4 hal hK hK1 q7 hpm (by decide +kernel) (by decide +kernel)
    (fun R hR => xjd_rw_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2))
    hV (by omega)
  rw [q6] at M
  iapply M $$ HC Hpe Hs HW HF [] Hr
  · simp only [strsAt]; iempintro
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW - -
  rw [hra] at hrip1
  have ks : ∀ j ∈ calleeSaved, j ≠ 12 → (f1 .GPR)[j]! = G0[j]! := fun j hj hj' => (hk1 j hj).trans (by
    rw [hgpr]; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hj' | simp (disch := decide) only [vector_set!_getElem!_ne])
  have g4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
  have g3 : (f1 .GPR)[3]! = _ := (ks 3 (by decide) (by decide)).trans h3
  have g12 : (f1 .GPR)[12]! = BitVec.ofNat 64 i := (hk1 12 (by decide)).trans (by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h3, xjd_lea15 i (by omega)])
  have g5 : (f1 .GPR)[5]! = _ := (ks 5 (by decide) (by decide)).trans h5
  have g13 : (f1 .GPR)[13]! = _ := (ks 13 (by decide) (by decide)).trans h13
  have g14 : (f1 .GPR)[14]! = _ := (ks 14 (by decide) (by decide)).trans h14
  clear hgpr hk1 h41 ks a12 q2 q4 q6 q7 M
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc with He (v := BitVec.ofNat 32 e)
  all_goals try (rw [g4]; pside)
  have b12 : gpr32 f 12 = BitVec.ofNat 32 i := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g12]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have b0 : gpr32 f 0 = BitVec.ofNat 32 e := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  all_goals rw [b12, b0] at hb
  case isTrue => rw [xjd_jge _ _ (by omega) (by omega)] at hb; omega
  clear hzf hsf hpf hcf hof hb
  xstep Hc with He8 (v := BitVec.ofNat 32 (e + 14))
  all_goals try (rw [g4]; pside)
  xstep Hc
  have c12 : gpr32 f 12 = BitVec.ofNat 32 (e + 14) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have c3 : gpr32 f 3 = BitVec.ofNat 32 (i + 15) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g3]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [c12, c3, g5, xjd_r12 i e hie (by omega)] at hgpr
  iapply xjd_byte (k := i) (i := i) (e := e) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g13)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g14)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g3)
    (by omega) (by omega) hie heC hC hal hK hK1 hpc $$ HC Hpe HCv Hs HW
  iintro %f2 %⟨hcfg2, hrip2, h42, h32, h52, h132, h142⟩ Hs HW
  rw [hgpr] at h32 h52
  simp (disch := decide) only [vector_set!_getElem!_ne] at h32 h52
  rw [g3] at h32; rw [g5] at h52
  clear hgpr
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave ⟨Hs, Hr⟩ := (xjd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xjd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x4100d3#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [h42])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h42])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h42]; rfl
  have q6 : (f .GPR)[6]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h132
  iapply xjd_fputc (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra)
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
  have g13 : (f1 .GPR)[13]! = _ := (ks 13 (by decide) (by decide)).trans h132
  have g14 : (f1 .GPR)[14]! = _ := (ks 14 (by decide) (by decide)).trans h142
  clear hgpr hk1 h41 ks q4 q6
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc with He (v := BitVec.ofNat 32 e)
  all_goals try (rw [g4]; pside)
  xstep Hc
  have e3' : (f .GPR)[3]! = BitVec.ofNat 64 (i + 15) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g3
  xstep Hc
  have d3 : gpr32 f 3 = BitVec.ofNat 32 (i + 16) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [e3']; apply BitVec.eq_of_toNat_eq; simp; try omega
  have d7 : gpr32 f 7 = BitVec.ofNat 32 e := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have d0 : (f .GPR)[0]! = BitVec.ofNat 64 (i + 31) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g3]; exact xjd_lea16 i (by omega)
  clear hzf hsf hpf hcf hof
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  all_goals rw [d3, d7] at hb
  case isTrue =>
    iapply K $$ %f [] He He8 Hs HW
    ipureintro; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]
    exact ⟨hcfg, hrip, g4, g13, g14⟩
  rw [xjd_jge _ _ (by omega) (by omega)] at hb
  clear hzf hsf hpf hcf hof
  have d0' : gpr32 f 0 = BitVec.ofNat 32 (i + 31) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g3, xjd_lea16 i (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  rw [d0'] at hgpr
  have hm : e - (i + 16) < n := by omega
  iapply IH _ hm (f := f) (i := i + 16) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g13)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g14)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; try omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g5)
    (by omega) rfl $$ HC Hpe HCv He He8 Hs HW K

end SafeJIT.X86.Sep

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [SafeJIT.Holds fprintf_spec.Stmt] [SafeJIT.Holds fputc_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x410040` → `0x41012f`: the code bytes `st … e - 1` of the instruction `pc`
(`r10d = st`, `r11 = r12 = pc`, `r15 = p`; `(%rsp) = e`). -/
theorem xjd_rows {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm pc : Perm} {S pe v p : Addr} {C : List Byte}
    {K st e q : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x410040#64) (h4 : (f .GPR)[4]! = S) (h13 : (f .GPR)[13]! = pe)
    (h14 : (f .GPR)[14]! = v) (h15 : (f .GPR)[15]! = p)
    (h10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 st) (h11 : (f .GPR)[11]! = BitVec.ofNat 64 q)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 q)
    (hst : st ≤ C.length) (heC : e ≤ C.length) (hC : C.length < 2 ^ 29) (hq : q < 2 ^ 31)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) (hpc : pc.r = true) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ bytesQ v .discard pc C -∗
      bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 e)) -∗ slots (S + 8#64) 1 -∗
      slots (S + 0x18#64) 1 -∗ slots (S + 0x20#64) 1 -∗ slots (S + 0x28#64) 1 -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x41012f#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[11]! = BitVec.ofNat 64 q ∧
          (f' .GPR)[12]! = BitVec.ofNat 64 q ∧ (f' .GPR)[13]! = pe ∧ (f' .GPR)[14]! = v ∧
          (f' .GPR)[15]! = p⌝ -∗
        bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 e)) -∗ slots (S + 8#64) 1 -∗
        slots (S + 0x18#64) 1 -∗ slots (S + 0x20#64) 1 -∗ slots (S + 0x28#64) 1 -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hpe #HCv He H8 H18 H20 H28 Hs HW K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xjd_dc $$ Ht
  generalize hG : f .GPR = G0 at *
  xstep Hc with He (v := BitVec.ofNat 32 e)
  all_goals try (rw [h4]; pside)
  have a10 : gpr32 f 10 = BitVec.ofNat 32 st := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h10
  xstep Hc
  xstep Hc
  xstep Hc
  rw [a10, xjd_sx st (by omega), xjd_lo15 h10 (by omega), xjd_e14 e (by omega)] at hgpr
  have b10 : gpr32 f 10 = BitVec.ofNat 32 st := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h10
  have b0 : gpr32 f 0 = BitVec.ofNat 32 e := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  clear hzf hsf hpf hcf hof
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  all_goals rw [b10, b0] at hb
  case isTrue =>
    iapply K $$ %f [] He H8 H18 H20 H28 Hs HW
    ipureintro; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]
    exact ⟨hcfg, hrip, h4, h11, h12, h13, h14, h15⟩
  rw [xjd_jge _ _ (by omega) (by omega)] at hb
  clear hzf hsf hpf hcf hof
  have b12 : gpr32 f 12 = BitVec.ofNat 32 q := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h12]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have b1 : gpr32 f 1 = BitVec.ofNat 32 (e + 14) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  ihave ⟨%x18, %y18, H18, H18'⟩ := xjd_s2h $$ H18
  ihave ⟨%w20, H20⟩ := xjd_unslot $$ H20
  ihave ⟨%w28, H28⟩ := xjd_unslot $$ H28
  ihave ⟨%x8, %y8, H8, H8'⟩ := xjd_s2h $$ H8
  xstep Hc with H18 writes (bytesOf 4 (BitVec.ofNat 32 q))
  all_goals try rw [h4]
  all_goals try rw [b12]
  all_goals try pside
  xstep Hc with H20 writes (bytesOf 8 (BitVec.ofNat 64 q))
  all_goals try rw [h4]
  all_goals try rw [h11]
  all_goals try mside
  xstep Hc with H28 writes (bytesOf 8 p)
  all_goals try rw [h4]
  all_goals try rw [h15]
  all_goals try mside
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
  have r13 : (f .GPR)[13]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13
  have r14 : (f .GPR)[14]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  iapply (xjd_row (i := st) (e := e) (K := K) hcfg hrip r4 r13 r14 r3 r5 (by omega) heC hC hal hK hK1 hpc)
    $$ HC Hpe HCv He H8 Hs HW
  iintro %f1 %⟨c1, ri1, g41, g131, g141⟩ He H8 Hs HW
  clear hzf hsf hpf hcf hof
  generalize hG1 : f1 .GPR = G1 at *
  xstep Hc with H18 (v := BitVec.ofNat 32 q)
  all_goals try (rw [g41]; pside)
  xstep Hc with H20 (v := BitVec.ofNat 64 q)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g41]; mside)
  all_goals try (rw [g41]; mside)
  xstep Hc with H28 (v := p)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g41]; mside)
  all_goals try (rw [g41]; mside)
  ihave H8 : slots (S + 8#64) 1 $$ [H8 H8']
  · iapply xjd_h2s; isplitl [H8]
    · iexact H8
    · iexact H8'
  ihave H18 : slots (S + 0x18#64) 1 $$ [H18 H18']
  · iapply xjd_h2s; isplitl [H18]
    · iexact H18
    · iexact H18'
  ihave H20 := xjd_slot $$ H20
  ihave H28 := xjd_slot $$ H28
  iapply K $$ %f [] He H8 H18 H20 H28 Hs HW
  ipureintro; rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [xjd_zx q (by omega)]
  exact ⟨hcfg, hrip, g41, by trivial, by trivial, g131, g141, by trivial⟩

end SafeJIT.X86.Sep
