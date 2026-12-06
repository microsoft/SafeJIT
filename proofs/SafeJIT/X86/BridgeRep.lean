import SafeJIT.X86.BridgeRepBase
namespace SafeJIT.X86
open LeanX86 Sail Sail.ArchSem Register TWalk

/-- Registers after `k` iterations of `rep stos` with element size `n` (bytes). -/
def stosRegs (g : Regs) (n k : Nat) : Regs :=
  g.set .GPR (vectorUpdate (vectorUpdate (g .GPR) Functions.RDI
    ((g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (n * k))) Functions.RCX
    ((g .GPR)[Functions.RCX]! - BitVec.ofNat 64 k))

/-- The stores of the first `k` iterations of `rep stos`. -/
def stosEvs (rdi : BitVec 64) (n : Nat) (w : BitVec (8 * n)) (k : Nat) : List MemEv :=
  (List.range k).map fun i => .write (rdi + BitVec.ofNat 64 (n * i)) n w

theorem rep_sub_one (x : BitVec 64) :
    BitVec.setWidth 64 (BitVec.subInt (BitVec.setWidth 64 x) 1) = x - 1#64 := by
  simp [BitVec.subInt]

theorem rep_add_int (y : BitVec 64) (i : Int) :
    BitVec.setWidth 64 (BitVec.setWidth ((64:Nat) - 1 - 0 + 1 : Int).toNat
      (Sail.BitVec.extractLsb (BitVec.addInt y i) ((64:Nat) - 1 : Int).toNat 0)) =
      y + BitVec.ofInt 64 i := by
  simp [BitVec.addInt, Sail.BitVec.extractLsb]
  generalize y + BitVec.ofInt 64 i = z; bv_decide

theorem rep_zext (x : BitVec 64) :
    Functions.zero_extend (m := 64) (BitVec.setWidth 64 x) = x := by
  simp [Functions.zero_extend, Sail.BitVec.zeroExtend]

theorem rep_ofInt (m n : Nat) (h : m = 8 * n) :
    BitVec.ofInt 64 ((1 - 2 * BitVec.toNatInt 0#1) * (m : Int).tdiv 8) = BitVec.ofNat 64 n := by
  subst h
  simp [BitVec.toNatInt]

theorem ofNat_step_add (x : BitVec 64) (n k : Nat) :
    x + BitVec.ofNat 64 (n * k) + BitVec.ofNat 64 n = x + BitVec.ofNat 64 (n * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

theorem ofNat_step_sub (x : BitVec 64) (k : Nat) :
    x - BitVec.ofNat 64 k - 1#64 = x - BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]

theorem stosRegs_rcx (g : Regs) (n k : Nat) :
    ((stosRegs g n k) .GPR)[Functions.RCX]! = (g .GPR)[Functions.RCX]! - BitVec.ofNat 64 k := by
  simp only [stosRegs, Regs.set_same]; rw [vu_get_same _ _ (by decide)]

theorem stosRegs_rdi (g : Regs) (n k : Nat) :
    ((stosRegs g n k) .GPR)[Functions.RDI]! = (g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (n * k) := by
  simp only [stosRegs, Regs.set_same]; rw [vu_get_other _ _ _ (by decide), vu_get_same _ _ (by decide)]

theorem rcx_sub_ne {x : BitVec 64} {k : Nat} (hk : k < x.toNat) : x - BitVec.ofNat 64 k ≠ 0#64 := by
  bv_omega

set_option maxHeartbeats 0 in
theorem tfin_rep_stos_q (g : Regs) (orc : Orc) (pfx : Prefixes) (h : Cfg g)
    (hdbp : g .pending_dbp = 0#4) (hrr : g .rip_rel_pending = false)
    (hc : ∀ k < ((g .GPR)[Functions.RCX]!).toNat,
      Canonical ((g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (8 * k))) :
    TFin (fun _ f' _ evs => f' = stosRegs g 8 ((g .GPR)[Functions.RCX]!).toNat ∧
        evs = stosEvs (g .GPR)[Functions.RDI]! 8 (g .GPR)[Functions.RAX]!
          ((g .GPR)[Functions.RCX]!).toNat)
      orc [] g (Functions.exec_rep .REP_rep .STR_stos 64 64 pfx) := by
  unfold Functions.exec_rep SailME.run
  simp only [forIn]
  rw [run_bind]
  refine tfin_ctx _ (IsCtx.bind _) _ ?_
  refine tfin_fuelLoop0 _ _ ((g .GPR)[Functions.RCX]!).toNat
    (fun k _ f' _ ans evs => f' = stosRegs g 8 k ∧ ans = [] ∧
      evs = stosEvs (g .GPR)[Functions.RDI]! 8 (g .GPR)[Functions.RAX]! k) _ ?_ ?_ _ _ _ _ _
    (BitVec.isLt _) ⟨?_, rfl, rfl⟩
  · rintro k b f orc ans evs0 hk ⟨rfl, rfl, rfl⟩
    have hcx : ((stosRegs g 8 k) .GPR)[Functions.RCX]! ≠ 0#64 := by
      rw [stosRegs_rcx]; exact rcx_sub_ne hk
    have hdi : Canonical ((stosRegs g 8 k) .GPR)[Functions.RDI]! := by
      rw [stosRegs_rdi]; exact hc k hk
    have hcf := h.set_gpr (vectorUpdate (vectorUpdate (g .GPR) Functions.RDI
      ((g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (8 * k))) Functions.RCX
      ((g .GPR)[Functions.RCX]! - BitVec.ofNat 64 k))
    have hdbp' : (stosRegs g 8 k) .pending_dbp = 0#4 := by
      simp only [stosRegs, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, hdbp]
    have hrr' : (stosRegs g 8 k) .rip_rel_pending = false := by
      simp only [stosRegs, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, hrr]
    rw [← stosRegs] at hcf
    generalize hF : stosRegs g 8 k = F at hcx hdi hcf hdbp' hrr' ⊢
    unfold Canonical at hdi
    cases hcf
    twalk
    all_goals
      refine ⟨(), rfl, ?_, by simp, ?_⟩
      · subst hF
        simp only [stosRegs, Regs.set_set, Regs.set_same, Functions.RDI, Functions.RCX]
        congr 1
        simp only [vu_get_same, vu_get_other, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
          Nat.reduceLT]
        simp only [rep_sub_one, rep_add_int, rep_zext, rep_ofInt 64 8 rfl]
        rw [vu_comm _ 1 7 (by decide), vu_vu_same, vu_vu_same, ofNat_step_sub,
          ofNat_step_add _ 8]
      · subst hF
        simp only [stosEvs, List.range_succ, List.map_append, List.map_cons, List.map_nil]
        congr 2
        simp only [stosRegs, Regs.set_same, Functions.RDI, Functions.RCX, Functions.RAX,
          vu_get_same, vu_get_other, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceLT]
        mem_close
  · rintro b f orc ans evs0 ⟨rfl, rfl, rfl⟩
    have hcx : ((stosRegs g 8 ((g .GPR)[Functions.RCX]!).toNat) .GPR)[Functions.RCX]! = 0#64 := by
      rw [stosRegs_rcx]; simp
    have hcf := h.set_gpr (vectorUpdate (vectorUpdate (g .GPR) Functions.RDI
      ((g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (8 * ((g .GPR)[Functions.RCX]!).toNat)))
      Functions.RCX ((g .GPR)[Functions.RCX]! - BitVec.ofNat 64 ((g .GPR)[Functions.RCX]!).toNat))
    rw [← stosRegs] at hcf
    generalize stosRegs g 8 ((g .GPR)[Functions.RCX]!).toNat = F at hcx hcf ⊢
    cases hcf
    twalk
    all_goals
      refine ⟨(), rfl, ?_⟩
      twalk
      all_goals exact ⟨rfl, by simp⟩
  · simp only [stosRegs, Nat.mul_zero, BitVec.add_zero, BitVec.sub_zero]
    rw [vu_self _ _ (by decide), vu_self _ _ (by decide), Regs.set_self]
set_option maxHeartbeats 0 in
theorem tfin_rep_stos_l (g : Regs) (orc : Orc) (pfx : Prefixes) (h : Cfg g)
    (hdbp : g .pending_dbp = 0#4) (hrr : g .rip_rel_pending = false)
    (hc : ∀ k < ((g .GPR)[Functions.RCX]!).toNat,
      Canonical ((g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (4 * k))) :
    TFin (fun _ f' _ evs => f' = stosRegs g 4 ((g .GPR)[Functions.RCX]!).toNat ∧
        evs = stosEvs (g .GPR)[Functions.RDI]! 4 (((g .GPR)[Functions.RAX]!).setWidth 32)
          ((g .GPR)[Functions.RCX]!).toNat)
      orc [] g (Functions.exec_rep .REP_rep .STR_stos 32 64 pfx) := by
  unfold Functions.exec_rep SailME.run
  simp only [forIn]
  rw [run_bind]
  refine tfin_ctx _ (IsCtx.bind _) _ ?_
  refine tfin_fuelLoop0 _ _ ((g .GPR)[Functions.RCX]!).toNat
    (fun k _ f' _ ans evs => f' = stosRegs g 4 k ∧ ans = [] ∧
      evs = stosEvs (g .GPR)[Functions.RDI]! 4 (((g .GPR)[Functions.RAX]!).setWidth 32) k) _ ?_ ?_ _ _ _ _ _
    (BitVec.isLt _) ⟨?_, rfl, rfl⟩
  · rintro k b f orc ans evs0 hk ⟨rfl, rfl, rfl⟩
    have hcx : ((stosRegs g 4 k) .GPR)[Functions.RCX]! ≠ 0#64 := by
      rw [stosRegs_rcx]; exact rcx_sub_ne hk
    have hdi : Canonical ((stosRegs g 4 k) .GPR)[Functions.RDI]! := by
      rw [stosRegs_rdi]; exact hc k hk
    have hcf := h.set_gpr (vectorUpdate (vectorUpdate (g .GPR) Functions.RDI
      ((g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (4 * k))) Functions.RCX
      ((g .GPR)[Functions.RCX]! - BitVec.ofNat 64 k))
    have hdbp' : (stosRegs g 4 k) .pending_dbp = 0#4 := by
      simp only [stosRegs, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, hdbp]
    have hrr' : (stosRegs g 4 k) .rip_rel_pending = false := by
      simp only [stosRegs, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, hrr]
    rw [← stosRegs] at hcf
    generalize hF : stosRegs g 4 k = F at hcx hdi hcf hdbp' hrr' ⊢
    unfold Canonical at hdi
    cases hcf
    twalk
    all_goals
      refine ⟨(), rfl, ?_, by simp, ?_⟩
      · subst hF
        simp only [stosRegs, Regs.set_set, Regs.set_same, Functions.RDI, Functions.RCX]
        congr 1
        simp only [vu_get_same, vu_get_other, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
          Nat.reduceLT]
        simp only [rep_sub_one, rep_add_int, rep_zext, rep_ofInt 32 4 rfl]
        rw [vu_comm _ 1 7 (by decide), vu_vu_same, vu_vu_same, ofNat_step_sub,
          ofNat_step_add _ 4]
      · subst hF
        simp only [stosEvs, List.range_succ, List.map_append, List.map_cons, List.map_nil]
        congr 2
        simp only [stosRegs, Regs.set_same, Functions.RDI, Functions.RCX, Functions.RAX,
          vu_get_same, vu_get_other, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Nat.reduceLT]
        mem_close
  · rintro b f orc ans evs0 ⟨rfl, rfl, rfl⟩
    have hcx : ((stosRegs g 4 ((g .GPR)[Functions.RCX]!).toNat) .GPR)[Functions.RCX]! = 0#64 := by
      rw [stosRegs_rcx]; simp
    have hcf := h.set_gpr (vectorUpdate (vectorUpdate (g .GPR) Functions.RDI
      ((g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (4 * ((g .GPR)[Functions.RCX]!).toNat)))
      Functions.RCX ((g .GPR)[Functions.RCX]! - BitVec.ofNat 64 ((g .GPR)[Functions.RCX]!).toNat))
    rw [← stosRegs] at hcf
    generalize stosRegs g 4 ((g .GPR)[Functions.RCX]!).toNat = F at hcx hcf ⊢
    cases hcf
    twalk
    all_goals
      refine ⟨(), rfl, ?_⟩
      twalk
      all_goals exact ⟨rfl, by simp⟩
  · simp only [stosRegs, Nat.mul_zero, BitVec.add_zero, BitVec.sub_zero]
    rw [vu_self _ _ (by decide), vu_self _ _ (by decide), Regs.set_self]


set_option maxHeartbeats 0 in
theorem cycle_rep_stos_q (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc)
    (hc : ∀ k < ((f .GPR)[Functions.RCX]!).toNat,
      Canonical ((f .GPR)[Functions.RDI]! + BitVec.ofNat 64 (8 * k))) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 3 ∧
      f' .GPR = vectorUpdate (vectorUpdate (f .GPR) Functions.RDI
        ((f .GPR)[Functions.RDI]! + BitVec.ofNat 64 (8 * ((f .GPR)[Functions.RCX]!).toNat)))
        Functions.RCX 0#64 ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read akFetch pc 1 0xf3#8, .read akFetch (pc + 1) 1 0x48#8,
        .read akFetch (pc + 2) 1 0xab#8] ++
        stosEvs (f .GPR)[Functions.RDI]! 8 (f .GPR)[Functions.RAX]! ((f .GPR)[Functions.RCX]!).toNat)
      orc [⟨1, 0xf3#8⟩, ⟨1, 0x48#8⟩, ⟨1, 0xab#8⟩] f cycle := by
  unfold TextPC at htx
  have h0 := h
  cases h
  set_option twalk.stop "LeanX86.Functions.exec_rep" in twalk
  set_option twalk.stop "LeanX86.Functions.exec_rep" in tfin_ctx_stop
  refine (tfin_rep_stos_q _ _ _ ?_ ?_ ?_ ?_).mono ?_
  · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
  · simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]; exact hc
  · rintro _ f' o evs ⟨rfl, rfl⟩
    unfold stosRegs
    twalk
    all_goals
      simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
      refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
      · (try twalk_fold) <;> first | rfl | mem_close
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_self]
      · simp only [List.append_nil, List.cons_append, List.nil_append]
        mem_close


/-- Registers after `k` iterations of `rep movs` with element size `n` (bytes). -/
def movsRegs (g : Regs) (n k : Nat) : Regs :=
  g.set .GPR (vectorUpdate (vectorUpdate (vectorUpdate (g .GPR)
    Functions.RSI ((g .GPR)[Functions.RSI]! + BitVec.ofNat 64 (n * k)))
    Functions.RDI ((g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (n * k)))
    Functions.RCX ((g .GPR)[Functions.RCX]! - BitVec.ofNat 64 k))

/-- The memory answers of `N` iterations of `rep movs`: the elements read. -/
def movsAns (n : Nat) (v : Nat → BitVec (8 * n)) (N : Nat) : List Ans :=
  (List.range N).map fun i => ⟨n, v i⟩

/-- The loads and stores of the first `k` iterations of `rep movs`. -/
def movsEvs (rsi rdi : BitVec 64) (n : Nat) (v : Nat → BitVec (8 * n)) (k : Nat) : List MemEv :=
  (List.range k).flatMap fun i =>
    [.read akData (rsi + BitVec.ofNat 64 (n * i)) n (v i), .write (rdi + BitVec.ofNat 64 (n * i)) n (v i)]

theorem movsRegs_rcx (g : Regs) (n k : Nat) :
    ((movsRegs g n k) .GPR)[Functions.RCX]! = (g .GPR)[Functions.RCX]! - BitVec.ofNat 64 k := by
  simp only [movsRegs, Regs.set_same]; rw [vu_get_same _ _ (by decide)]

theorem movsRegs_rdi (g : Regs) (n k : Nat) :
    ((movsRegs g n k) .GPR)[Functions.RDI]! = (g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (n * k) := by
  simp only [movsRegs, Regs.set_same]; rw [vu_get_other _ _ _ (by decide), vu_get_same _ _ (by decide)]

theorem movsRegs_rsi (g : Regs) (n k : Nat) :
    ((movsRegs g n k) .GPR)[Functions.RSI]! = (g .GPR)[Functions.RSI]! + BitVec.ofNat 64 (n * k) := by
  simp only [movsRegs, Regs.set_same]
  rw [vu_get_other _ _ _ (by decide), vu_get_other _ _ _ (by decide), vu_get_same _ _ (by decide)]

theorem movsAns_drop {n : Nat} {v : Nat → BitVec (8 * n)} {N k : Nat} (hk : k < N) :
    (movsAns n v N).drop k = ⟨n, v k⟩ :: (movsAns n v N).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [movsAns, hk])]
  simp [movsAns]

set_option maxHeartbeats 0 in
theorem tfin_rep_movs_l (g : Regs) (orc : Orc) (pfx : Prefixes) (h : Cfg g)
    (hdbp : g .pending_dbp = 0#4) (hrr : g .rip_rel_pending = false)
    (hlk : g .locked_insn = false)
    (hpfx : pfx.seg_override = none) (v : Nat → BitVec 32)
    (hc : ∀ k < ((g .GPR)[Functions.RCX]!).toNat,
      Canonical ((g .GPR)[Functions.RSI]! + BitVec.ofNat 64 (4 * k)) ∧
      Canonical ((g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (4 * k))) :
    TFin (fun _ f' _ evs => f' = movsRegs g 4 ((g .GPR)[Functions.RCX]!).toNat ∧
        evs = movsEvs (g .GPR)[Functions.RSI]! (g .GPR)[Functions.RDI]! 4 v
          ((g .GPR)[Functions.RCX]!).toNat)
      orc (movsAns 4 v ((g .GPR)[Functions.RCX]!).toNat) g
      (Functions.exec_rep .REP_rep .STR_movs 32 64 pfx) := by
  cases pfx; simp only at hpfx; subst hpfx
  unfold Functions.exec_rep SailME.run
  simp only [forIn]
  rw [run_bind]
  refine tfin_ctx _ (IsCtx.bind _) _ ?_
  refine tfin_fuelLoop0 _ _ ((g .GPR)[Functions.RCX]!).toNat
    (fun k _ f' _ ans evs => f' = movsRegs g 4 k ∧
      ans = (movsAns 4 v ((g .GPR)[Functions.RCX]!).toNat).drop k ∧
      evs = movsEvs (g .GPR)[Functions.RSI]! (g .GPR)[Functions.RDI]! 4 v k) _ ?_ ?_ _ _ _ _ _
    (BitVec.isLt _) ⟨?_, rfl, rfl⟩
  · rintro k b f orc ans evs0 hk ⟨rfl, rfl, rfl⟩
    have hcx : ((movsRegs g 4 k) .GPR)[Functions.RCX]! ≠ 0#64 := by
      rw [movsRegs_rcx]; exact rcx_sub_ne hk
    have hsi : Canonical ((movsRegs g 4 k) .GPR)[Functions.RSI]! := by
      rw [movsRegs_rsi]; exact (hc k hk).1
    have hdi : Canonical ((movsRegs g 4 k) .GPR)[Functions.RDI]! := by
      rw [movsRegs_rdi]; exact (hc k hk).2
    have hcf := h.set_gpr (vectorUpdate (vectorUpdate (vectorUpdate (g .GPR)
      Functions.RSI ((g .GPR)[Functions.RSI]! + BitVec.ofNat 64 (4 * k)))
      Functions.RDI ((g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (4 * k)))
      Functions.RCX ((g .GPR)[Functions.RCX]! - BitVec.ofNat 64 k))
    have hdbp' : (movsRegs g 4 k) .pending_dbp = 0#4 := by
      simp only [movsRegs, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, hdbp]
    have hrr' : (movsRegs g 4 k) .rip_rel_pending = false := by
      simp only [movsRegs, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, hrr]
    have hlk' : (movsRegs g 4 k) .locked_insn = false := by
      simp only [movsRegs, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, hlk]
    rw [← movsRegs] at hcf
    rw [movsAns_drop hk]
    generalize hF : movsRegs g 4 k = F at hcx hsi hdi hcf hdbp' hrr' hlk' ⊢
    unfold Canonical at hsi hdi
    cases hcf
    twalk
    all_goals
      refine ⟨(), rfl, ?_, by simp [nreads], ?_⟩
      · subst hF
        simp only [movsRegs, Regs.set_set, Regs.set_same, Functions.RDI, Functions.RCX, Functions.RSI]
        congr 1
        simp only [vu_get_same, vu_get_other, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
          Nat.reduceLT]
        simp only [rep_sub_one, rep_add_int, rep_zext, rep_ofInt 32 4 rfl]
        rw [vu_comm _ 1 6 (by decide), vu_comm _ 1 7 (by decide), vu_vu_same,
          vu_comm _ 7 6 (by decide), vu_vu_same, vu_vu_same, ofNat_step_sub,
          ofNat_step_add _ 4, ofNat_step_add _ 4]
      · subst hF
        simp only [movsEvs, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
        congr 2
        · rw [movsRegs_rsi, BitVec.add_zero]; (try simp only [rep_zext]); mem_close
        · rw [movsRegs_rdi, BitVec.add_zero]; (try simp only [rep_zext]); mem_close
  · rintro b f orc ans evs0 ⟨rfl, rfl, rfl⟩
    have hcx : ((movsRegs g 4 ((g .GPR)[Functions.RCX]!).toNat) .GPR)[Functions.RCX]! = 0#64 := by
      rw [movsRegs_rcx]; simp
    have hcf := h.set_gpr (vectorUpdate (vectorUpdate (vectorUpdate (g .GPR)
      Functions.RSI ((g .GPR)[Functions.RSI]! + BitVec.ofNat 64 (4 * ((g .GPR)[Functions.RCX]!).toNat)))
      Functions.RDI ((g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (4 * ((g .GPR)[Functions.RCX]!).toNat)))
      Functions.RCX ((g .GPR)[Functions.RCX]! - BitVec.ofNat 64 ((g .GPR)[Functions.RCX]!).toNat))
    rw [← movsRegs] at hcf
    generalize movsRegs g 4 ((g .GPR)[Functions.RCX]!).toNat = F at hcx hcf ⊢
    cases hcf
    twalk
    all_goals
      refine ⟨(), rfl, ?_⟩
      twalk
      all_goals exact ⟨rfl, by simp⟩
  · simp only [movsRegs, Nat.mul_zero, BitVec.add_zero, BitVec.sub_zero]
    rw [vu_self _ _ (by decide), vu_self _ _ (by decide), vu_self _ _ (by decide), Regs.set_self]


set_option maxHeartbeats 0 in
theorem cycle_rep_stos_l (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc)
    (hc : ∀ k < ((f .GPR)[Functions.RCX]!).toNat,
      Canonical ((f .GPR)[Functions.RDI]! + BitVec.ofNat 64 (4 * k))) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = vectorUpdate (vectorUpdate (f .GPR) Functions.RDI
        ((f .GPR)[Functions.RDI]! + BitVec.ofNat 64 (4 * ((f .GPR)[Functions.RCX]!).toNat)))
        Functions.RCX 0#64 ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read akFetch pc 1 0xf3#8, .read akFetch (pc + 1) 1 0xab#8] ++
        stosEvs (f .GPR)[Functions.RDI]! 4 (((f .GPR)[Functions.RAX]!).setWidth 32)
          ((f .GPR)[Functions.RCX]!).toNat)
      orc [⟨1, 0xf3#8⟩, ⟨1, 0xab#8⟩] f cycle := by
  unfold TextPC at htx
  have h0 := h
  cases h
  set_option twalk.stop "LeanX86.Functions.exec_rep" in twalk
  set_option twalk.stop "LeanX86.Functions.exec_rep" in tfin_ctx_stop
  refine (tfin_rep_stos_l _ _ _ ?_ ?_ ?_ ?_).mono ?_
  · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
  · simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]; exact hc
  · rintro _ f' o evs ⟨rfl, rfl⟩
    unfold stosRegs
    twalk
    all_goals
      simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
      refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
      · (try twalk_fold) <;> first | rfl | mem_close
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_self]
      · simp only [List.append_nil, List.cons_append, List.nil_append]
        mem_close

theorem tfin_rep_movs_l' (g : Regs) (orc : Orc) (pfx : Prefixes) (h : Cfg g)
    (hdbp : g .pending_dbp = 0#4) (hrr : g .rip_rel_pending = false)
    (hlk : g .locked_insn = false)
    (hpfx : pfx.seg_override = none) (v : Nat → BitVec 32)
    (hc : ∀ k < ((g .GPR)[Functions.RCX]!).toNat,
      Canonical ((g .GPR)[Functions.RSI]! + BitVec.ofNat 64 (4 * k)) ∧
      Canonical ((g .GPR)[Functions.RDI]! + BitVec.ofNat 64 (4 * k)))
    (ans : List Ans) (hans : ans = movsAns 4 v ((g .GPR)[Functions.RCX]!).toNat) :
    TFin (fun _ f' _ evs => f' = movsRegs g 4 ((g .GPR)[Functions.RCX]!).toNat ∧
        evs = movsEvs (g .GPR)[Functions.RSI]! (g .GPR)[Functions.RDI]! 4 v
          ((g .GPR)[Functions.RCX]!).toNat)
      orc ans g (Functions.exec_rep .REP_rep .STR_movs 32 64 pfx) := by
  subst hans; exact tfin_rep_movs_l g orc pfx h hdbp hrr hlk hpfx v hc

set_option maxHeartbeats 0 in
theorem cycle_rep_movs_l (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (v : Nat → BitVec 32)
    (hc : ∀ k < ((f .GPR)[Functions.RCX]!).toNat,
      Canonical ((f .GPR)[Functions.RSI]! + BitVec.ofNat 64 (4 * k)) ∧
      Canonical ((f .GPR)[Functions.RDI]! + BitVec.ofNat 64 (4 * k))) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = vectorUpdate (vectorUpdate (vectorUpdate (f .GPR)
        Functions.RSI ((f .GPR)[Functions.RSI]! + BitVec.ofNat 64 (4 * ((f .GPR)[Functions.RCX]!).toNat)))
        Functions.RDI ((f .GPR)[Functions.RDI]! + BitVec.ofNat 64 (4 * ((f .GPR)[Functions.RCX]!).toNat)))
        Functions.RCX 0#64 ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read akFetch pc 1 0xf3#8, .read akFetch (pc + 1) 1 0xa5#8] ++
        movsEvs (f .GPR)[Functions.RSI]! (f .GPR)[Functions.RDI]! 4 v
          ((f .GPR)[Functions.RCX]!).toNat)
      orc ([⟨1, 0xf3#8⟩, ⟨1, 0xa5#8⟩] ++ movsAns 4 v ((f .GPR)[Functions.RCX]!).toNat) f cycle := by
  unfold TextPC at htx
  have h0 := h
  cases h
  set_option twalk.stop "LeanX86.Functions.exec_rep" in twalk
  set_option twalk.stop "LeanX86.Functions.exec_rep" in tfin_ctx_stop
  refine (tfin_rep_movs_l' _ _ _ ?cfg ?dbp ?rr ?lk ?pfx v ?hc _ ?ans).mono ?post
  case pfx => rfl
  case ans => simp only [Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, List.append_eq, List.nil_append]
  case cfg => constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
  case dbp => simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
  case rr => simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
  case lk => simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]; (try rfl)
  case hc => simp only [Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]; exact hc
  case post =>
    rintro _ f' o evs ⟨rfl, rfl⟩
    unfold movsRegs
    twalk
    all_goals
      simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
      refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
      · (try twalk_fold) <;> first | rfl | mem_close
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_self]
      · simp only [List.append_nil, List.cons_append, List.nil_append]
        mem_close
end SafeJIT.X86
