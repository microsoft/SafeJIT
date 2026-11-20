import SafeJITX86.Jit.XJcIterPatch

/-! # One iteration of `jit_compile`'s main loop: the deopt stub's guard patching

The loop at `0x40f218` of the stub: point the `rel32` of every guard of the instruction at the
end of the stub's `jmp over` (`patchAll`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem xji_relTo (a M : Nat) : BitVec.ofNat 32 M - BitVec.ofNat 32 (a + 4) = Jit.relTo a M := by
  rw [Jit.relTo]
  have h1 : BitVec.ofNat 32 (a + 4) = BitVec.ofInt 32 ((a : Int) + 4) := by
    rw [show ((a : Int) + 4) = ((a + 4 : Nat) : Int) by omega, BitVec.ofInt_natCast]
  have h2 : BitVec.ofNat 32 M = BitVec.ofInt 32 (M : Int) := by rw [BitVec.ofInt_natCast]
  rw [h1, h2]
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_sub, BitVec.toInt_ofInt]
  rw [Int.bmod_sub_bmod, Int.sub_bmod_bmod]

set_option maxHeartbeats 4000000 in
/-- One guard: `patch_to(j, guards[k], len)` (`0x40f218` → `0x40f247` or back). -/
theorem xji_gstep {E : CoPset} {Φ : Byte → IP} {g : Regs} {a M : Nat} {bs : List Byte}
    {cap : Nat} {b x e : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f218#64) (h9 : (g .GPR)[9]! = x) (h6 : (g .GPR)[6]! = e)
    (h7 : (g .GPR)[7]! = b) (h8 : gpr32 g 8 = BitVec.ofNat 32 M)
    (ha : a + 4 ≤ bs.length) (hbl : bs.length < 2 ^ 31) (hcap : bs.length ≤ cap) :
    ⊢ codeAt 0x40f1e0#64 xjiStCode -∗ ptsN (x + 56#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 a) -∗
      gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if x + 4#64 = e then 0x40f247#64 else 0x40f218#64) ∧
          (g' .GPR)[9]! = x + 4#64 ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 9 → i ≠ 10 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (x + 56#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 a) -∗
        gbuf b cap (xjSet4 bs a (Jit.relTo a M)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Ha Hb K
  simp only [gpr32] at h8
  generalize hG : g .GPR = G0 at *
  have ha' : a < 2 ^ 31 := by omega
  rw [ptsN_eq_bytes 4 (x + 56#64)]
  xstep Hc with Ha (v := BitVec.ofNat 32 a)
  all_goals try rw [h9]
  all_goals try pside
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  xstep Hc
  have q0 : (f .GPR)[0]! = b + BitVec.ofNat 64 a := by
    simp only [gpr32, hgpr, e5, e4, e3, e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat ha', h7]; bv_omega
  have q1 : (f .GPR)[1]! = 0#64 := by
    simp only [gpr32, hgpr, e5, e4, e3, e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try simp
  have q10 : gpr32 f 10 = Jit.relTo a M := by
    rw [← xji_relTo]
    simp only [gpr32, hgpr, e5, e4, e3, e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat ha', h8]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have rf : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 10 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _ _; simp only [hgpr, e5, e4, e3, e2, e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  rw [← ptsN_eq_bytes 4 (x + 56#64)]
  iapply (xji_p4A hcfg hrip q0 q1 q10 ha hcap) $$ Hc Hb
  iintro %g4 %⟨c4, p4, -, e4⟩ Hb
  have ek : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 10 → (g4 .GPR)[i]! = G0[i]! := by
    intro i h0 h1 h2 h10
    rw [e4 i h0 h1 h2, rf i h0 h1 h2 h10]
  have s9 : (g4 .GPR)[9]! = x := by rw [ek 9 (by decide) (by decide) (by decide) (by decide), h9]
  have s6 : (g4 .GPR)[6]! = e := by rw [ek 6 (by decide) (by decide) (by decide) (by decide), h6]
  clear e4 rf
  generalize hG4 : g4 .GPR = G4 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have hr' : f .RIP = if x + 4#64 = e then 0x40f247#64 else 0x40f218#64 := by
    rw [hrip, s9, s6]; by_cases h : x + 4#64 = e
    · subst h; simp
    · have h' : (e - (x + 4#64) == 0) = false := by simp; intro h''; exact h (by bv_omega)
      rw [if_neg h, h']; rfl
  have r9 : (f .GPR)[9]! = x + 4#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, s9]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 9 → i ≠ 10 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    exact ek i ‹_› ‹_› ‹_› ‹_›
  iapply K $$ %f %⟨hcfg, hr', r9, rk⟩ Ha Hb

omit G in
theorem xji_addr4 {j : Addr} {k n : Nat} (hk : k + 1 ≤ n) (hn : n ≤ 64) :
    j + BitVec.ofNat 64 (4 * k) + 4#64 = j + BitVec.ofNat 64 (4 * n) ↔ k + 1 = n := by
  constructor
  · intro h
    have h' : BitVec.ofNat 64 (4 * (k + 1)) = BitVec.ofNat 64 (4 * n) := by
      have : j + BitVec.ofNat 64 (4 * k) + 4#64 = j + BitVec.ofNat 64 (4 * (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [this] at h; have h2 := congrArg (fun y => y - j) h; simpa using h2
    have := congrArg BitVec.toNat h'; simp at this; omega
  · intro h; subst h; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

/-- The guard loop (`0x40f218` → `0x40f247`) from the `k`-th guard on. -/
theorem xji_gloop {E : CoPset} {Φ : Byte → IP} {vs : List (BitVec 32)} {gs : List Nat} {M cap : Nat}
    {b j : Addr} (hvl : vs.length = 64) (hgl : gs.length ≤ 64)
    (hvs : vs.take gs.length = gs.map (BitVec.ofNat 32)) :
    ∀ (m k : Nat) (g : Regs) (bs : List Byte), k + m = gs.length → k < gs.length →
      Cfg g → g .RIP = 0x40f218#64 → (g .GPR)[9]! = j + BitVec.ofNat 64 (4 * k) →
      (g .GPR)[6]! = j + BitVec.ofNat 64 (4 * gs.length) → (g .GPR)[7]! = b →
      gpr32 g 8 = BitVec.ofNat 32 M → (∀ x ∈ gs, x + 4 ≤ bs.length) → bs.length < 2 ^ 31 →
      bs.length ≤ cap →
      ⊢ codeAt 0x40f1e0#64 xjiStCode -∗ bytesAt (j + 56#64) rwPerm (xjI32 vs) -∗ gbuf b cap bs -∗
        (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40f247#64 ∧
            ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 9 → i ≠ 10 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
          bytesAt (j + 56#64) rwPerm (xjI32 vs) -∗ gbuf b cap (Jit.xjPatchAllB bs M (gs.drop k)) -∗
          WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero => intro k g bs h1 h2; omega
  | succ m ih =>
    intro k g bs hkm hk hcfg hrip h9 h6 h7 h8 hb hbl hcap
    iintro #Hc Hv Hb K
    have hkv : k < vs.length := by omega
    have hvk : vs[k] = BitVec.ofNat 32 gs[k] := by
      have := congrArg (·[k]?) hvs
      simp only [List.getElem?_take, if_pos hk, List.getElem?_map] at this
      rw [List.getElem?_eq_getElem hkv, List.getElem?_eq_getElem hk] at this
      simpa using this
    ihave ⟨Ha, Kv⟩ := xjf_ints_get k hkv $$ Hv
    rw [hvk, show j + 56#64 + BitVec.ofNat 64 (4 * k) = j + BitVec.ofNat 64 (4 * k) + 56#64 by bv_omega]
    have hgk := hb gs[k] (List.getElem_mem hk)
    iapply (xji_gstep (M := M) hcfg hrip h9 h6 h7 h8 hgk hbl hcap) $$ Hc Ha Hb
    iintro %g1 %⟨c1, p1, q9, e1⟩ Ha Hb
    rw [← show j + 56#64 + BitVec.ofNat 64 (4 * k) = j + BitVec.ofNat 64 (4 * k) + 56#64 by bv_omega,
      ← hvk]
    ihave Hv := Kv $$ Ha
    have hdrop : gs.drop k = gs[k] :: gs.drop (k + 1) := by simp
    rw [hdrop, Jit.xjPatchAllB, show xjSet4 bs gs[k] (Jit.relTo gs[k] M) =
      Jit.xjSet4 bs gs[k] (Jit.relTo gs[k] M) from rfl]
    by_cases hend : k + 1 = gs.length
    · rw [if_pos ((xji_addr4 (by omega) hgl).2 hend)] at p1
      rw [show gs.drop (k + 1) = [] by simp [← hend], Jit.xjPatchAllB]
      iapply K $$ %g1 %⟨c1, p1, fun i h0 h1 h2 h9 h10 => e1 i h0 h1 h2 h9 h10⟩ Hv Hb
    · rw [if_neg (fun h => hend ((xji_addr4 (by omega) hgl).1 h))] at p1
      have r6 : (g1 .GPR)[6]! = j + BitVec.ofNat 64 (4 * gs.length) := by rw [e1 6 (by decide) (by decide) (by decide) (by decide) (by decide), h6]
      have r7 : (g1 .GPR)[7]! = b := by rw [e1 7 (by decide) (by decide) (by decide) (by decide) (by decide), h7]
      have r8 : gpr32 g1 8 = BitVec.ofNat 32 M := by
        simp only [gpr32] at h8 ⊢; rw [e1 8 (by decide) (by decide) (by decide) (by decide) (by decide), h8]
      have r9 : (g1 .GPR)[9]! = j + BitVec.ofNat 64 (4 * (k + 1)) := by
        rw [q9]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      iapply (ih (k + 1) g1 (Jit.xjSet4 bs gs[k] (Jit.relTo gs[k] M)) (by omega) (by omega) c1 p1 r9 r6 r7 r8
        (fun x hx => by simpa using hb x hx) (by simpa using hbl) (by simpa using hcap)) $$ Hc Hv Hb
      iintro %g2 %⟨c2, p2, e2⟩ Hv Hb
      iapply K $$ %g2 %⟨c2, p2, fun i h0 h1 h2 h9 h10 => by rw [e2 i h0 h1 h2 h9 h10, e1 i h0 h1 h2 h9 h10]⟩ Hv Hb

end SafeJIT.X86.Sep
