/-
`gen_binop`, integer path, DIV: `CQO` (two inlined `put8`s) and `IDIV rcx` (`0x40e019` → `0x40e08f`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIDivQ

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

/-- Re-close the code buffer after a `put8`. -/
theorem xgbi10_close {j b pmp : Addr} {s : Jit.JS} {y : Byte} {cap : Nat}
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * (s.buf.length + 1))) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ (∀ bs, xjBuf j bs -∗ xjSt j pmp { s with buf := bs }) -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (s.buf.length + 1)) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap (s.buf ++ [y]) -∗
      xjSt j pmp { s with buf := s.buf ++ [y] } := by
  iintro Kb Hpb Hlen Hcap Bc
  iapply Kb
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show (s.buf ++ [y]).length = s.buf.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
/-- From the store of the first `put8` (`0x40e049`) to `0x40e053`. -/
theorem xgbi10_Dt {f : Regs} {sp j p pmp b : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e049#64) (h4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0))
    (h3 : (f .GPR)[3]! = j) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 s.buf.length) (h7 : (f .GPR)[7]! = b)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * (s.buf.length + 1)))
    (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboPool sp [] -∗ ptsN j dq rwPerm 8 p -∗ xjOs os -∗
      (∀ bs, xjBuf j bs -∗ xjSt j pmp { s with buf := bs }) -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40e053#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os [] { s with buf := s.buf ++ [0x48#8] } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Pj Hos Kb Hpb Hlen Hcap Bc K
  iapply xgbi10_Ds (E := E) (Φ := Φ) hcfg hrip h3 h0 h7 hlt (by omega) $$ Hc Hlen Bc
  iintro %f' %⟨c', r', hk'⟩ Hlen Bc
  ihave HS := xgbi10_close (pmp := pmp) hlt hcap hl $$ Kb Hpb Hlen Hcap Bc
  iapply K $$ %f' %⟨⟨c', by rw [hk' 4 (by decide), h4], by rw [hk' 3 (by decide), h3]⟩, r',
    fun k hk => hk' k (by simp [calleeSaved] at hk; omega)⟩
  unfold xgboF; iframe

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The first `put8(j, 0x48)` (`0x40e019` → `0x40e053`). -/
theorem xgbi10_D {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e019#64) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40e053#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os [] { s with buf := s.buf ++ [0x48#8] } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨HB, Kb⟩ := xgbo_xjB $$ HS
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 s.buf.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h3])
  all_goals try pside
  have e1 := hgpr
  xstep Hc with Hpb (v := b)
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3])
  all_goals try mside
  have e2 := hgpr
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, h3])
  all_goals try pside
  rw [hx0] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = G0[4]! := by simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne]
  have hk3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, h3]
  have hk0 : (f .GPR)[0]! = BitVec.ofNat 64 s.buf.length := by
    simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hk7 : (f .GPR)[7]! = b := by
    simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne]
  clear hgpr e1 e2
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hpb := ptsN_of_bytes $$ Hpb
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_neg (by simp)] at hrip
    iapply xgbi10_Dg (E := E) (Φ := Φ) (pm := pm) (os := os) ⟨hcfg, by rw [hk4, h4], hk3⟩ hrip hk0 hk7 (by omega)
      $$ Hc HR HΦ Hp Hos Hpb Hlen Hcap Bc
    iintro %f2 %b2 %⟨⟨c2, r42, r32⟩, rip2, r02, r72, hk2⟩ Hp Hos Hpb Hlen Hcap Bc
    iapply xgbi10_Dt (E := E) (Φ := Φ) (cap := xgbi10Nc s.buf.length) c2 rip2 r42 r32 r02 r72
      (by unfold xgbi10Nc; split <;> omega) (by unfold xgbi10Nc; split <;> omega) hl
      $$ Hc Hp Pj Hos Kb Hpb Hlen Hcap Bc
    iintro %f3 %⟨hR3, rip3, hk3'⟩ HF
    unfold xgboF; icases HF with ⟨H1, H2, H3, H4⟩
    iapply K $$ %f3 %⟨hR3, rip3, fun k hk => by rw [hk3' k hk, hk2 k hk, hkr k hk]⟩
    iframe
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_pos (by rw [hne2]; decide)] at hrip
    iapply xgbi10_Dt (E := E) (Φ := Φ) (cap := cap) hcfg hrip (by rw [hk4, h4]) hk3 hk0 hk7
      (by omega) (by omega) hl $$ Hc Hp Pj Hos Kb Hpb Hlen Hcap Bc
    iintro %f3 %⟨hR3, rip3, hk3'⟩ HF
    unfold xgboF; icases HF with ⟨H1, H2, H3, H4⟩
    iapply K $$ %f3 %⟨hR3, rip3, fun k hk => by rw [hk3' k hk, hkr k hk]⟩
    iframe

section emit
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `mov edx, 1; push 0; push 1; call emit` (`0x40e081` → `0x40e08f`): `IDIV rcx`. -/
theorem xgbi10_Ee {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e081#64)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xf7) (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7)
    (h9 : (f .GPR)[9]!.setWidth 8 = (if false then 1#8 else 0#8))
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40e08f#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os (1#64 :: 0#64 :: []) { s with buf := s.buf ++ Jit.emitB 0 1 0xf7 7 false 1 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hR0 : sp - 56 - BitVec.ofNat 64 (8 * 0) = R at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  xstep Hc
  have e0 := hgpr
  ihave ⟨⟨%w0, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 1)) = R - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 0#64)
  all_goals try (simp (disch := decide) only [hgpr, e0, vector_set!_getElem!_ne, h4])
  all_goals try mside
  ihave Hp := Kp $$ %(0#64) Hw
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = R - 8 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  ihave ⟨⟨%w1, Hw⟩, Kp⟩ := xgbo_push (sp := sp) (l := 0#64 :: []) (by simp) $$ Hp
  rw [show sp - 56 - BitVec.ofNat 64 (8 * ((0#64 :: [] : List (BitVec 64)).length + 1)) = R - 8 - 8 by
    rw [← hR0]; (try simp) <;> bv_omega]
  xstep Hc with Hw writes (bytesOf 8 1#64)
  all_goals try (rw [g4])
  all_goals try mside
  ihave Hp := Kp $$ %(1#64) Hw
  have r4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * (([] : List (BitVec 64)).length + 2)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
    rw [← hR0]; (try simp) <;> bv_omega
  have rk : ∀ i, i ≠ 4 → i ≠ 2 → (f .GPR)[i]! = G0[i]! := by
    intro i h4 h2
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  iapply (xgbo_ec (l := []) (va := 1#64) (vd := 0#64) (pfx := 0) (w := 1) (opc := 0xf7) (reg := 7)
    (rm := 1) (mem := false) (disp := 0) (by decide) ⟨hcfg, r4, by rw [rk 3 (by decide) (by decide), h3]⟩ hrip
    (by simp) hal hsl (by rw [rk 7 (by decide) (by decide), h7]) (by rw [rk 6 (by decide) (by decide), h6]) r2
    (by rw [rk 1 (by decide) (by decide), h1]) (by rw [rk 8 (by decide) (by decide), h8])
    (by rw [rk 9 (by decide) (by decide), h9])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hl) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f' %⟨hR', hp', hk'⟩ HF
  unfold xgboF
  icases HF with ⟨H1, H2, H3, H4⟩
  iapply K $$ %f' %⟨hR', hp', fun k hk => by
    rw [hk' k hk, rk k (by simp [calleeSaved] at hk; omega) (by simp [calleeSaved] at hk; omega)]⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- From the store of the second `put8` (`0x40e064`) to after `call emit` (`0x40e08f`). -/
theorem xgbi10_Et {f : Regs} {pm : Perm} {sp j p pmp b : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e064#64) (h4 : (f .GPR)[4]! = sp - 56 - BitVec.ofNat 64 (8 * 0))
    (h3 : (f .GPR)[3]! = j) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 s.buf.length) (h2 : (f .GPR)[2]! = b)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * (s.buf.length + 1)))
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 17 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboPool sp [] -∗ ptsN j dq rwPerm 8 p -∗ xjOs os -∗
      (∀ bs, xjBuf j bs -∗ xjSt j pmp { s with buf := bs }) -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40e08f#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os (1#64 :: 0#64 :: [])
          { s with buf := s.buf ++ [0x99#8] ++ Jit.emitB 0 1 0xf7 7 false 1 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hp Pj Hos Kb Hpb Hlen Hcap Bc K
  iapply xgbi10_Es (E := E) (Φ := Φ) hcfg hrip h3 h0 h2 hlt (by omega) $$ Hc Hlen Bc
  iintro %f' %⟨c', r', hk', r7, r6, r1, r8, r9⟩ Hlen Bc
  ihave HS := xgbi10_close (pmp := pmp) hlt hcap (by omega) $$ Kb Hpb Hlen Hcap Bc
  iapply xgbi10_Ee (E := E) (Φ := Φ) (pm := pm) (s := { s with buf := s.buf ++ [0x99#8] })
    ⟨c', by rw [hk' 4 (by decide) (by decide) (by decide) (by decide) (by decide), h4],
      by rw [hk' 3 (by decide) (by decide) (by decide) (by decide) (by decide), h3]⟩ r' r7 r6 r1 r8 r9 hal hsl
    (by simp; omega) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f2 %⟨hR2, rip2, hk2⟩ HF
  iapply K $$ %f2 %⟨hR2, rip2, fun k hk => by
    have : k ≠ 1 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 := by simp [calleeSaved] at hk; omega
    rw [hk2 k hk, hk' k this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2]⟩ HF

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The second `put8(j, 0x99)` and `IDIV rcx` (`0x40e053` → `0x40e08f`). -/
theorem xgbi10_E {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e053#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 17 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40e08f#64 ∧ ∀ k ∈ calleeSaved, (f' .GPR)[k]! = (f .GPR)[k]!⌝ -∗
        xgboF sp j p pmp dq os (1#64 :: 0#64 :: [])
          { s with buf := s.buf ++ [0x99#8] ++ Jit.emitB 0 1 0xf7 7 false 1 0 } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  ihave ⟨HB, Kb⟩ := xgbo_xjB $$ HS
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 s.buf.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h3])
  all_goals try pside
  have e1 := hgpr
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3])
  all_goals try pside
  rw [hx0] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = G0[4]! := by simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne]
  have hk3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h3]
  have hk0 : (f .GPR)[0]! = BitVec.ofNat 64 s.buf.length := by
    simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne]
  clear hgpr e1
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    iapply xgbi10_Eg (E := E) (Φ := Φ) (pm := pm) (os := os) ⟨hcfg, by rw [hk4, h4], hk3⟩ hrip hk0 (by omega)
      $$ Hc HR HΦ Hp Hos Hpb Hlen Hcap Bc
    iintro %f2 %b2 %⟨⟨c2, r42, r32⟩, rip2, r02, r22, hk2⟩ Hp Hos Hpb Hlen Hcap Bc
    iapply xgbi10_Et (E := E) (Φ := Φ) (cap := xgbi10Nc s.buf.length) c2 rip2 r42 r32 r02 r22
      (by unfold xgbi10Nc; split <;> omega) (by unfold xgbi10Nc; split <;> omega) hal hsl hl
      $$ Hc HR HΦ Hp Pj Hos Kb Hpb Hlen Hcap Bc
    iintro %f3 %⟨hR3, rip3, hk3'⟩ HF
    unfold xgboF; icases HF with ⟨H1, H2, H3, H4⟩
    iapply K $$ %f3 %⟨hR3, rip3, fun k hk => by rw [hk3' k hk, hk2 k hk, hkr k hk]⟩
    iframe
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    rw [ptsN_eq_bytes 8 (j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xgbi10_Et (E := E) (Φ := Φ) (cap := cap) hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk4, h4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, hk0])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self])
      (by omega) (by omega) hal hsl hl $$ Hc HR HΦ Hp Pj Hos Kb Hpb Hlen Hcap Bc
    iintro %f3 %⟨hR3, rip3, hk3'⟩ HF
    unfold xgboF; icases HF with ⟨H1, H2, H3, H4⟩
    iapply K $$ %f3 %⟨hR3, rip3, fun k hk => by
      have : k ≠ 2 := by simp [calleeSaved] at hk; omega
      rw [hk3' k hk, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkr k hk⟩
    iframe

end emit

end SafeJIT.X86.Sep
