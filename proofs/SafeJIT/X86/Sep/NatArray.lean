/-
`nat_array` (at `0x4070f0`) in the separation logic, on top of `to_number_spec`,
`array_new_spec`, `gc_add_spec` and `js_error_lit`.
-/
import SafeJIT.X86.Sep.NatBase
import SafeJIT.X86.Sep.Intf.Array

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `nat_array`, `0x4070f0`–`0x407190`. -/
def arrCode : List Byte :=
  [0x53, 0x85, 0xf6, 0x7e, 0x73, 0x48, 0x8b, 0x3f, 0xe8, 0x83, 0xfc, 0xff, 0xff, 0xf2, 0x48, 0x0f,
   0x2c, 0xd0, 0x66, 0x0f, 0xef, 0xc9, 0x66, 0x0f, 0x2f, 0xc1, 0x89, 0xd7, 0x72, 0x76, 0xf2, 0x0f,
   0x10, 0x0d, 0x22, 0x24, 0x01, 0x00, 0x66, 0x0f, 0x2f, 0xc8, 0x72, 0x68, 0x89, 0xd0, 0x66, 0x0f,
   0xef, 0xc9, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xf2, 0x48, 0x0f, 0x2a, 0xc8, 0x66, 0x0f, 0x2e, 0xc8,
   0x0f, 0x9a, 0xc0, 0x0f, 0x45, 0xc1, 0x84, 0xc0, 0x75, 0x4a, 0x81, 0xfa, 0x00, 0xe1, 0xf5, 0x05,
   0x77, 0x42, 0xe8, 0xd9, 0xed, 0xff, 0xff, 0x48, 0x89, 0xc7, 0x48, 0x89, 0xc3, 0xe8, 0xbe, 0xdd,
   0xff, 0xff, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfc, 0xff, 0x48, 0x09, 0xd8, 0x5b,
   0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0xbf, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xfa, 0xff, 0x89, 0xf3, 0xe8, 0x07, 0xfc, 0xff, 0xff, 0x31, 0xff, 0x85, 0xdb, 0x74, 0xc3, 0xe9,
   0x79, 0xff, 0xff, 0xff, 0xbf, 0x80, 0x8a, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0x60, 0xee, 0xff, 0xff]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

theorem nat_array_code : textCode ⊢ codeAt 0x4070f0#64 arrCode := textCode_code (by decide +kernel)

theorem na_msg {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x418a80#64 .discard pm (sb "RangeError: Invalid array length" ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem na_max {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x419538#64 .discard pm (qword 0x4197d78400000000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

/-- The rest of `nat_array`'s frame below `sp - 16`. -/
abbrev naR (nj : Nat) (sp : Addr) : IP := slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj - 2)

/-- A callee's block of `w` words below `sp - 16`, and the rest. -/
theorem na_blk {sp : Addr} {nj : Nat} (w : Nat) (hw : w + 2 ≤ natWx nj)
    (_hsl : 8 * natWx nj ≤ sp.toNat) :
    naR nj sp ⊣⊢ slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj - 2 - w) ∗
      slots (sp - 16 - BitVec.ofNat 64 (8 * w)) w := by
  have h := slots_split (a := sp - BitVec.ofNat 64 (8 * natWx nj))
    (b := sp - 16 - BitVec.ofNat 64 (8 * w)) (natWx nj - 2 - w) w (by bv_omega)
  rwa [Nat.sub_add_cancel (by omega)] at h

section heap
variable [HG : HeapGS]
variable [SafeJIT.Holds js_error_lit.Stmt] [SafeJIT.Holds to_number_spec.Stmt]
  [SafeJIT.Holds array_new_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x407184`: an invalid length: a `RangeError`. Never returns. -/
theorem na_err {E : CoPset} {Φ : Byte → IP} {sp : Addr} {nj : Nat} {pm : Perm} {f : Regs}
    (hcfg : Cfg f) (hsl : 8 * natWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hrip : f .RIP = 0x407184#64) (h4 : (f .GPR)[4]! = sp - 8) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x4070f0#64 arrCode -∗ naR nj sp -∗ slots (sp - 16) 1 -∗
      rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc A B HW
  ihave %hpm := rtCtx_pm $$ HC
  ihave #Hm := na_msg $$ HC
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  ihave ⟨-, A⟩ := (na_blk 196 (by unfold natWx seWx tnWx tsWx; omega) hsl).1 $$ A
  generalize hF : f .GPR = F0 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407190#64 := ⟨_, rfl⟩
  xstep Hc
  xstep Hc
  have e2 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = sp - 16 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]; bv_omega
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = 0x418a80#64 := by
    rw [hgpr]; simp (disch := decide) only [e2, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, -, -, -, Hb, Hd, -⟩
  have M := js_error_lit' (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (os := os) (pf := pm) (dqf := .discard) (fs := sb "RangeError: Invalid array length") hcfg hrip rfl
  rw [h4c, h7c] at M
  ihave A := (show slots (sp - 16 - BitVec.ofNat 64 (8 * 196)) 196 ⊢ slots (sp - 16 - 1568) 196
    from .rfl) $$ A
  iapply M (by bv_omega) (by unfold natWx seWx tnWx tsWx at hsl; bv_omega) hpm (by decide) (by decide)
    (by decide) $$ HC A Hos HSt Hm Hb Hd HΦ B

/-- The continuation of `nat_array` after `to_number` returns to `ra`. -/
abbrev naK (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra b3 : Addr) (nj : Nat) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = sp - 8 ∧ (f' .GPR)[3]! = b3 ∧
      ∀ i ∈ calleeSaved, i ≠ 3 → (f' .GPR)[i]! = Gr[i]!⌝ -∗
    naR nj sp -∗ slots (sp - 16) 1 -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `call to_number` (at `0x4070f8` or `0x407174`). -/
theorem na_call {E : CoPset} {Φ : Byte → IP} {f : Regs} {nj : Nat} {pm : Perm} {sp x ra b3 : Addr}
    {Gr : Vector (BitVec 64) 16}
    (hr : (f .RIP = 0x4070f8#64 ∧ ra = 0x4070fd#64) ∨ (f .RIP = 0x407174#64 ∧ ra = 0x407179#64))
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = sp - 8) (h7 : (f .GPR)[7]! = x)
    (h3 : (f .GPR)[3]! = b3) (hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 8 * natWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x4070f0#64 arrCode -∗ □ valOk x -∗
      naR nj sp -∗ slots (sp - 16) 1 -∗ rtWorld -∗ joinSt nj -∗ naK E Φ Gr sp ra b3 nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx A B HW HJ K
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  ihave ⟨R, A⟩ := (na_blk (tnWx nj) (by unfold natWx seWx; omega) hsl).1 $$ A
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 16 := by rw [h4]; bv_omega
  rcases hr with ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩
  all_goals
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = (f .RIP) + 5 := ⟨_, rfl⟩
    rw [hrip] at hra1; simp only [BitVec.reduceAdd] at hra1
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals nat_noniris (try (rw [hs8]))
    all_goals nat_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h7c := (g 7 (by decide)).trans h7
    have M := to_number_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (nj := nj) hcfg hrip rfl (by rw [h4c]; bv_omega)
      (by rw [h4c]; unfold natWx seWx at hsl; bv_omega)
    rw [h4c, h7c] at M
    iapply M $$ HC HΦ Hx A HW HJ B
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨A, HW, HJ⟩ B
    ihave B := nat_slot $$ B
    ihave R := (na_blk (tnWx nj) (by unfold natWx seWx; omega) hsl).2 $$ [R A]
    · iframe R A
    iapply K $$ %f3 [] R B HW HJ
    ipureintro
    refine ⟨hcfg3, by rw [hrip3, hra1], by rw [h43]; bv_omega,
      (hk3 3 (by decide)).trans ((g 3 (by decide)).trans h3),
      fun i hi h3' => (hk3 i hi).trans ((g i (by simp [calleeSaved] at hi; omega)).trans (hk i hi h3'))⟩

/-- `nat_array`'s final continuation (with its frame). -/
abbrev naF (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) (nj : Nat) : IP :=
  iprop(∀ f', ⌜XRet Gr sp ra f'⌝ -∗ □ valOk (f' .GPR)[0]! -∗ naR nj sp -∗ slots (sp - 16) 1 -∗
    slots (sp - 8) 1 -∗ rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x407142`: `array_new(len)`, `gc_add` it and return it. -/
theorem na_new {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * natWx nj ≤ sp.toNat)
    (hrip : f .RIP = 0x407142#64) (h4 : (f .GPR)[4]! = sp - 8)
    (h7 : (f .GPR)[7]!.toNat ≤ 100000000)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x4070f0#64 arrCode -∗ naR nj sp -∗ slots (sp - 16) 1 -∗
      bytesQ (sp - 8) (.own 1) rwPerm (qword Gr[3]!) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ naF E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc A B S1 HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  ihave ⟨R, A⟩ := (na_blk 18 (by unfold natWx seWx tnWx tsWx; omega) hsl).1 $$ A
  ihave A := (show slots (sp - 16 - BitVec.ofNat 64 (8 * 18)) 18 ⊢ slots (sp - 16 - 144) 18
    from .rfl) $$ A
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 16 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407147#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  obtain ⟨n, hn⟩ : ∃ n, (f .GPR)[7]!.toNat = n := ⟨_, rfl⟩
  have M := array_new_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    hcfg hrip rfl (by rw [g 7 (by decide)]; exact h7)
  rw [h4c, hn] at M
  iapply M $$ HC HΦ A HW B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%hp, Hty, Hr, Hnb, A, HW⟩ B
  subst hra1
  ihave B := nat_slot $$ B
  ihave ⟨⟨%w1, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 16) w1]
  have hk3' : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3
    rw [hk3 i hi, g i (by simp [calleeSaved] at hi; omega)]; exact hk i hi h3
  rw [show sp - 16 + 8 = sp - 8 by bv_omega] at h43
  clear hk3 g h4c hgpr M
  generalize hp0 : (f3 .GPR)[0]! = p at *
  ihave ⟨HH, HWk⟩ := rtWorld_heap $$ HW
  ihave Hty := (show ptsN p (.own 1) rwPerm 4 1#32 ⊢ ptsN p (.own 1) rwPerm 4 Kind.arr.code
    from .rfl) $$ Hty
  ihave HB : objBody p .arr $$ [Hr]
  · unfold objBody arrBody; iexists _; iframe Hr; iapply valOks_undef
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc; xstep Hc
  have hs8' : (f3 .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h43]; bv_omega
  have q7 : (f3 .GPR)[7]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hp0]
  have q3 : (f3 .GPR)[3]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hp0]
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3; rw [hgpr]
    simp [calleeSaved] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk3' _ (by decide) (by decide))
  clear hgpr
  generalize hF4 : f3 .GPR = F4 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x407152#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra2)
  all_goals nat_noniris (try (rw [hs8']))
  all_goals nat_noniris (try (subst hra2; mside))
  rw [bytesOf_qword ra2]
  have g : ∀ i, i ≠ 4 → (f3 .GPR)[i]! = F4[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have r4 : (f3 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8']
  have GA := gc_add_spec (LS := []) (k := .arr) (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl trivial (by rw [g 7 (by decide), q7]; exact hp)
  rw [r4, g 7 (by decide), q7] at GA
  iapply GA $$ Ht HH Hty [] HB Hnb B
  · simp only [objRest]; iempintro
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨HH, Ho⟩ B
  subst hra2
  ihave HW := HWk $$ HH
  ihave #Hv := objAt_valOk $$ Ho
  have t4 : (f4 .GPR)[4]! = sp - 8 := by rw [h44]; bv_omega
  have t3 : (f4 .GPR)[3]! = p := by rw [hk4 3 (by decide), g 3 (by decide), q3]
  have tk : ∀ i ∈ calleeSaved, i ≠ 3 → (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi h3
    rw [hk4 i hi, g i (by simp [calleeSaved] at hi; omega)]; exact qk i hi h3
  clear hk4 h44 g qk q3 q7 r4 GA hgpr hs8'
  generalize hF5 : f4 .GPR = F5 at *
  xstep Hc; xstep Hc
  have u0 : (f4 .GPR)[0]! = objTag ||| p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, t3]; rfl
  have g : ∀ i, i ≠ 0 → (f4 .GPR)[i]! = F5[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF6 : f4 .GPR = F6 at *
  xstep Hc with S1 (v := Gr[3]!)
  all_goals nat_noniris (try (rw [g 4 (by decide), t4]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e1 := hgpr
  xstep Hc with Hra (v := ra)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, g 4 (by decide), t4]))
  all_goals nat_noniris (first | rw [show sp - 8 + 8#64 = sp by bv_omega] | rw [show sp - 8 + 8 = sp by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])))
  have hret : XRet Gr sp ra f4 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
        g 4 (by decide), t4]
      bv_omega
    · intro j hj
      rw [hgpr]
      by_cases h3 : j = 3
      · subst h3; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · have hj' := hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj'
        rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega |
          (simp (disch := decide) only [vector_set!_getElem!_ne];
           exact (g _ (by decide)).trans (tk _ hj h3))
  have hr0 : (f4 .GPR)[0]! = objTag ||| p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u0]
  ihave #Hv := (show valOk (objTag ||| p) ⊢ valOk (f4 .GPR)[0]! by rw [hr0]) $$ Hv
  ihave S1 := nat_slot $$ S1
  ihave B := nat_slot $$ B
  ihave R := (na_blk 18 (by unfold natWx seWx tnWx tsWx; omega) hsl).2 $$ [R A]
  · iframe R; iexact A
  iapply K $$ %f4 %hret Hv R B S1 HW HJ Hra

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x4070fd`, after `to_number`: check that the `double` is an integral length in
`[0, 1e8]`. -/
theorem na_chk {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * natWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hrip : f .RIP = 0x4070fd#64) (h4 : (f .GPR)[4]! = sp - 8)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x4070f0#64 arrCode -∗ naR nj sp -∗ slots (sp - 16) 1 -∗
      bytesQ (sp - 8) (.own 1) rwPerm (qword Gr[3]!) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ naF E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc A B S1 HW HJ Hra K
  ihave #Hmx := na_max $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  generalize hF : f .GPR = F0 at *
  xstep Hc
  obtain ⟨D, hD⟩ : ∃ D, (f .GPR)[2]! = D := ⟨_, rfl⟩
  have q : ∀ i, i ≠ 2 → (f .GPR)[i]! = F0[i]! := by
    intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF1 : f .GPR = F1 at *
  xstep Hc; xstep Hc
  have hd : gpr32 f 2 = D.setWidth 32 := by unfold gpr32; rw [hgpr, hD]
  xstep Hc
  rw [hd] at hgpr
  have q4 : F1[4]! = sp - 8 := (q 4 (by decide)).trans h4
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → F1[i]! = Gr[i]! := fun i hi h3 =>
    (q i (by simp [calleeSaved] at hi; omega)).trans (hk i hi h3)
  clear q hk h4 hF1
  xstep Hc
  split at hrip
  · iapply (na_err hcfg hsl hal hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]))
      $$ HC HΦ Hc A B HW
  have r7 : (f .GPR)[7]! = BitVec.setWidth 64 (BitVec.setWidth 32 D) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have r : ∀ i, i ≠ 7 → (f .GPR)[i]! = F1[i]! := by
    intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF2 : f .GPR = F2 at *
  xstep Hc with Hmx (v := 0x4197d78400000000#64)
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  xstep Hc; xstep Hc
  split at hrip
  · iapply (na_err hcfg hsl hal hrip (by rw [hgpr, r 4 (by decide), q4])) $$ HC HΦ Hc A B HW
  have hd : gpr32 f 2 = D.setWidth 32 := by unfold gpr32; rw [hgpr, r 2 (by decide), hD]
  xstep Hc
  rw [hd] at hgpr
  have s4 : ∀ i, i ≠ 0 → i ≠ 1 → (f .GPR)[i]! = F2[i]! := by
    intro i h0 h1; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF3 : f .GPR = F3 at *
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have t4 : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s4 4 (by decide) (by decide), r 4 (by decide), q4]
  have t7 : (f .GPR)[7]! = BitVec.setWidth 64 (BitVec.setWidth 32 D) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s4 7 (by decide) (by decide), r7]
  have t2 : (f .GPR)[2]! = D := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s4 2 (by decide) (by decide), r 2 (by decide), hD]
  have tk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3; rw [hgpr]
    simp [calleeSaved] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (simp (disch := decide) only [vector_set!_getElem!_ne]; rw [s4 _ (by decide) (by decide), r _ (by decide)]; exact qk _ (by decide) (by decide))
  clear hgpr
  split at hrip <;> split at hrip
  all_goals first | (iapply (na_err hcfg hsl hal hrip t4) $$ HC HΦ Hc A B HW; done) | skip
  all_goals
    have hd : gpr32 f 2 = D.setWidth 32 := by unfold gpr32; rw [t2]
    generalize hF4 : f .GPR = F4 at *
    xstep Hc
    rw [hd] at hzf hcf
    xstep Hc
    split at hrip
    · iapply (na_err hcfg hsl hal hrip (by rw [hgpr, t4])) $$ HC HΦ Hc A B HW
    rename_i hja
    have h7 : (f .GPR)[7]!.toNat ≤ 100000000 := by
      rw [hgpr, t7]
      generalize BitVec.setWidth 32 D = x at hja ⊢
      have hx : x ≤ 100000000#32 := by revert hja; bv_decide
      rw [BitVec.le_def] at hx
      simp only [BitVec.toNat_setWidth] at hx ⊢
      simp at hx ⊢; omega
    iapply (na_new hpr' hcfg hsl hrip (by rw [hgpr, t4]) h7
      (by intro i hi h3; rw [hgpr]; exact tk i hi h3)) $$ HC HΦ Hc A B S1 HW HJ Hra K

/-- `NatSpec`'s continuation, with the arguments, as `naF`. -/
theorem na_fin {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {dq : DFrac} {ps : Perm} {vs : List (BitVec 64)}
    (_hsl : 8 * natWx nj ≤ sp.toNat) :
    bytesQ Gr[7]! dq ps (wordsBytes vs) ∗
      retK E Φ sp ra dq' pm' Gr (fun f' => iprop(□ valOk (f' .GPR)[0]! ∗
        bytesQ Gr[7]! dq ps (wordsBytes vs) ∗
        slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj) ∗ rtWorld ∗ joinSt nj)) ⊢
      naF E Φ Gr sp ra dq' pm' nj := by
  iintro ⟨Ha, K⟩
  iintro %f' %hr #Hv R S0 S1 HW HJ Hra
  iapply K $$ %f' %hr [-Hra] Hra
  isplitr; · iexact Hv
  iframe Ha HW HJ
  ihave S := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).2 $$ [S0 S1]
  · iframe S0; iexact S1
  iapply (nat_top (sp := sp) (b := sp - 16) 2 (by rfl) (by unfold natWx; omega)).2
  iframe R; iexact S

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem nat_array_ns : NatSpec Layout.natArray := by
  intro HG E Φ ra dq' pm' f nj pm ps dq vs hcfg hrip hpr' hal hsl hnj hlen h6 h7 hps
  replace hrip : f .RIP = 0x4070f0#64 := hrip
  iintro #HC #HΦ #Hvs Ha Hs HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := nat_array_code $$ Ht
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  have hal' : sp.toNat % 16 = 8 := hal
  ihave ⟨R, S⟩ := (nat_top (sp := sp) (b := sp - 16) 2 (by rfl) (by unfold natWx; omega)).1 $$ Hs
  ihave ⟨S0, S1⟩ := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).1 $$ S
  ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (sp - 8) w1]
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hsp]))
  all_goals nat_noniris pside
  rw [bytesOf_qword Gr[3]!]
  have hT : gpr32 f 6 = BitVec.ofNat 32 vs.length := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, h6]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have h4 : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]
  have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = Gr[i]! := by
    intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF0 : f .GPR = F0 at *
  xstep Hc; xstep Hc
  rw [hT] at hrip
  split at hrip
  · xstep Hc
    have e1 := hgpr
    have hT' : gpr32 f 6 = BitVec.ofNat 32 vs.length := by
      unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      simpa [gpr32, hF0] using hT
    xstep Hc
    rw [hT'] at hgpr
    ihave K := na_fin hsl $$ [Ha K]
    · iframe Ha; iexact K
    ihave #Hu := nat_undef
    iapply (na_call (b3 := BitVec.setWidth 64 (BitVec.ofNat 32 vs.length)) (Gr := Gr) (.inr ⟨hrip, rfl⟩) hcfg
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
      (by
        intro i hi h3; rw [hgpr]
        simp [calleeSaved] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | omega | (simp (disch := decide) only [vector_set!_getElem!_ne]; exact g _ (by decide)))
      hal' hsl) $$ HC HΦ Hc Hu R S0 HW HJ
    iintro %f3 %⟨hcfg3, hrip3, h43, -, hk3⟩ R S0 HW HJ
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc; xstep Hc; xstep Hc
    have t4 : (f3 .GPR)[4]! = sp - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h43]
    have tk : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi h3; rw [hgpr]
      simp [calleeSaved] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | omega | (simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk3 _ (by decide) (by decide))
    have t7 : (f3 .GPR)[7]!.toNat ≤ 100000000 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp
    clear hgpr
    generalize hF5 : f3 .GPR = F5 at *
    split at hrip
    · iapply (na_new hpr' hcfg hsl hrip (by rw [hF5]; exact t4) (by rw [hF5]; exact t7)
        (by rw [hF5]; exact tk)) $$ HC HΦ Hc R S0 S1 HW HJ Hra K
    · xstep Hc
      iapply (na_chk hpr' hcfg hsl hal' hrip (by rw [hgpr]; exact t4)
        (by intro i hi h3; rw [hgpr]; exact tk i hi h3)) $$ HC HΦ Hc R S0 S1 HW HJ Hra K
  rename_i hne
  have hl : 0 < vs.length := by
    rcases Nat.eq_zero_or_pos vs.length with h | h
    · exfalso; apply hne; left; simp [h]
    · exact h
  ihave ⟨#Hx, Hp, Hcl⟩ := nat_arg0 vs Gr[7]! hl $$ [Ha]
  · iframe Ha; iexact Hvs
  rw [ptsN_eq_bytes 8 Gr[7]!, bytesOf_qword]
  xstep Hc with Hp (v := vs[0])
  all_goals nat_noniris (try (rw [g 7 (by decide)]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit hps (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  rw [← bytesOf_qword vs[0], ← ptsN_eq_bytes 8 Gr[7]!]
  ihave Ha := Hcl $$ Hp
  ihave K := na_fin hsl $$ [Ha K]
  · iframe Ha; iexact K
  iapply (na_call (b3 := Gr[3]!) (Gr := Gr) (.inl ⟨hrip, rfl⟩) hcfg
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g 3 (by decide))
    (by
      intro i hi h3; rw [hgpr]
      simp [calleeSaved] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | omega | (simp (disch := decide) only [vector_set!_getElem!_ne]; exact g _ (by decide)))
    hal' hsl) $$ HC HΦ Hc Hx R S0 HW HJ
  iintro %f3 %⟨hcfg3, hrip3, h43, -, hk3⟩ R S0 HW HJ
  iapply (na_chk hpr' hcfg3 hsl hal' hrip3 h43 hk3) $$ HC HΦ Hc R S0 S1 HW HJ Hra K

end heap
end SafeJIT.X86.Sep
