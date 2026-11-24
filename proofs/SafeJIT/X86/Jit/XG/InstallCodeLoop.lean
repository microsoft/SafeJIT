/-
`install_code`, `0x40bbf0`–`0x40bbff`: the `pc_map` copy loop.
-/
import SafeJIT.X86.Jit.XG.InstallCodeBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option maxHeartbeats 4000000 in
/-- The `pc_map` copy loop at `0x40bbf0`, from entry `k`: `rdi` the source, `rax` the
destination, `rsi` the function, `rdx` the index. -/
theorem xic_loop {E : CoPset} {Φ : Byte → IP} {p pmp dst : Addr} {ws : List (BitVec 32)} {n M D : Nat}
    (hn : ws.length = n) (hn' : n ≤ 65535) :
    ∀ m k g, n - k ≤ m → k < n → Cfg g → g .RIP = 0x40bbf0#64 → (g .GPR)[7]! = pmp → (g .GPR)[0]! = dst →
      (g .GPR)[2]! = BitVec.ofNat 64 k → (g .GPR)[6]! = p →
    ⊢ codeAt 0x40bb40#64 xicCode -∗ ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 n) -∗
      mblock pmp M (xjI32 ws) -∗ mblock dst D (xjI32 (ws.take k ++ List.replicate (n - k) 0)) -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40bbff#64 ∧ ∀ i, i ≠ 1 → i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        mblock pmp M (xjI32 ws) -∗ mblock dst D (xjI32 ws) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero => intro k g hm hk; omega
  | succ m ih =>
  intro k g hm hk hcfg hrip h7 h0 h2 h6
  iintro #Hc #Hl Hp Hd K
  have hkw : k < ws.length := by omega
  ihave ⟨Hx, Hpc⟩ := xg_mset32 hkw $$ Hp
  have hkd : k < (ws.take k ++ List.replicate (n - k) 0).length := by simp; omega
  ihave ⟨Hy, Hdc⟩ := xg_mset32 hkd $$ Hd
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (pmp + BitVec.ofNat 64 (4 * k)) ws[k]]
  xstep Hc with Hx (v := ws[k])
  all_goals try (first | rw [h7, h2, xic_shl2 _ _ (by omega)] | rw [h7, h2, xic_shl2' _ _ (by omega)])
  all_goals try pside
  have t1 : gpr32 f 1 = ws[k] := by simp [gpr32, hgpr]
  rw [ptsN_eq_bytes 4 (dst + BitVec.ofNat 64 (4 * k))]
  xstep Hc with Hy writes (bytesOf 4 ws[k])
  all_goals try (first | rw [h0, h2, xic_shl2 _ _ (by omega)] | rw [h0, h2, xic_shl2' _ _ (by omega)])
  all_goals try (rw [t1])
  all_goals try pside
  xstep Hc
  have t2 : gpr32 f 2 = BitVec.ofNat 32 (k + 1) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h2]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have r2 : (f .GPR)[2]! = BitVec.ofNat 64 (k + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h2]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have rk : ∀ i, i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = G0[i]! := by
    intro i h1 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 n)]
  xstep Hc with Hl (v := BitVec.ofNat 32 n)
  all_goals try (rw [rk 6 (by decide) (by decide), h6]; pside)
  xstep Hc
  rw [t2] at hrip
  rw [← ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 n)]
  have rk' : ∀ i, i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = G0[i]! := by
    intro i h1 h2; rw [hgpr, ← rk i h1 h2]
  ihave Hy := ptsN_of_bytes $$ Hy
  ihave Hx := ptsN_of_bytes $$ Hx
  ihave Hp := Hpc $$ %ws[k] Hx
  ihave Hd := Hdc $$ %ws[k] Hy
  rw [List.set_getElem_self, xic_set_step hk hn]
  by_cases hc : k + 1 < n
  · rw [if_pos ((xic_jg _ _ (by omega) (by omega)).2 hc)] at hrip
    iapply ih (k + 1) f (by omega) hc hcfg hrip (by rw [rk' 7 (by decide) (by decide), h7])
      (by rw [rk' 0 (by decide) (by decide), h0]) (by rw [hgpr, r2]) (by rw [rk' 6 (by decide) (by decide), h6])
      $$ Hc Hl Hp Hd
    iintro %g' %⟨hc', hr', hk'⟩ Hp Hd
    iapply K $$ %g' %⟨hc', hr', fun i h1 h2 => by rw [hk' i h1 h2, rk' i h1 h2]⟩ Hp Hd
  · rw [if_neg (fun h => hc ((xic_jg _ _ (by omega) (by omega)).1 h))] at hrip
    rw [show ws.take (k + 1) ++ List.replicate (n - (k + 1)) 0 = ws by
      rw [List.take_of_length_le (by omega), show n - (k + 1) = 0 by omega]; simp]
    iapply K $$ %f %⟨hcfg, hrip, rk'⟩ Hp Hd

end SafeJIT.X86.Sep
