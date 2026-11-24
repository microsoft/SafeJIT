/-
`nat_push` (at `0x407e20`) in the separation logic, on top of `rt_set_elem_spec` and
`js_error_lit`.
-/
import SafeJIT.X86.Sep.NatBase
import SafeJIT.X86.Sep.Intf.SetElem

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `nat_push`, `0x407e20`–`0x407e98`. -/
def pushCode : List Byte :=
  [0x55, 0x53, 0x48, 0x83, 0xec, 0x08, 0x85, 0xf6, 0x7e, 0x25, 0x48, 0x8b, 0x07, 0x48, 0x89, 0xc2,
   0x48, 0xc1, 0xea, 0x30, 0x48, 0x81, 0xfa, 0xfc, 0xff, 0x00, 0x00, 0x75, 0x12, 0x48, 0xbb, 0xff,
   0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x48, 0x21, 0xc3, 0x83, 0x3b, 0x01, 0x74, 0x11, 0xbf,
   0x9a, 0x84, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0x95, 0xe1, 0xff, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0xba, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0x83, 0xfe, 0x01, 0x74, 0x04, 0x48,
   0x8b, 0x57, 0x08, 0x48, 0xbd, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xf9, 0xff, 0x8b, 0x73, 0x04,
   0x48, 0x89, 0xc7, 0x48, 0x09, 0xee, 0xe8, 0xc5, 0xfd, 0xff, 0xff, 0x8b, 0x43, 0x04, 0x48, 0x83,
   0xc4, 0x08, 0x5b, 0x48, 0x09, 0xe8, 0x5d, 0xc3]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

theorem nat_push_code : textCode ⊢ codeAt 0x407e20#64 pushCode := textCode_code (by decide +kernel)

theorem np_msg {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x41849a#64 .discard pm (sb "TypeError: push: not an array" ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

/-- The 196 words below `sp - 32` that `js_error` needs. -/
theorem np_js {sp : Addr} {nj : Nat} (_hsl : 8 * natWx nj ≤ sp.toNat) :
    slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj - 4) ⊢ slots (sp - 32 - 1568) 196 := by
  have h := slots_split (a := sp - BitVec.ofNat 64 (8 * natWx nj)) (b := sp - 32 - 1568)
    (natWx nj - 4 - 196) 196 (by unfold natWx seWx tnWx tsWx at *; bv_omega)
  rw [Nat.sub_add_cancel (by unfold natWx seWx tnWx tsWx; omega)] at h
  iintro H
  ihave ⟨-, H⟩ := h.1 $$ H
  iexact H

/-- `rt_set_elem`'s block below `sp - 32`, and the rest. -/
theorem np_se {sp : Addr} {nj : Nat} (_hsl : 8 * natWx nj ≤ sp.toNat) :
    slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj - 4) ⊣⊢
      slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj - 4 - seWx nj) ∗
      slots (sp - 32 - BitVec.ofNat 64 (8 * seWx nj)) (seWx nj) := by
  have h := slots_split (a := sp - BitVec.ofNat 64 (8 * natWx nj))
    (b := sp - 32 - BitVec.ofNat 64 (8 * seWx nj))
    (natWx nj - 4 - seWx nj) (seWx nj) (by unfold natWx seWx tnWx tsWx at *; bv_omega)
  rwa [Nat.sub_add_cancel (by unfold natWx seWx tnWx tsWx; omega)] at h

section heap
variable [HG : HeapGS]

/-- The length field of a live array, with the rest of the world. -/
theorem np_arrLen {a : Addr} :
    ⊢ objAt a .arr -∗ rtWorld -∗ ∃ n : Nat, ⌜n < 2 ^ 28⌝ ∗ ptsN (a + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗
      (ptsN (a + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR⟩
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  ihave ⟨%vs, Hr, Hvs⟩ := (show objBody a .arr ⊢ iprop(∃ vs, arrRaw a vs ∗ [∗list] v ∈ vs, valOk v)
    from .rfl) $$ Hb
  unfold arrRaw
  icases Hr with ⟨%cap, %d, %rest, %hc, Hlen, Hr⟩
  iexists vs.length
  isplitr; · ipureintro; omega
  iframe Hlen
  iintro Hlen
  ihave HH := Hcl $$ [Hlen Hr Hvs]
  · unfold objBody arrBody arrRaw; iexists vs; iframe Hvs
    iexists cap, d, rest; iframe
    ipureintro; exact hc
  iexists os; iframe

variable [SafeJIT.Holds js_error_lit.Stmt] [SafeJIT.Holds rt_set_elem_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x407e4f`: `push` on a non-array: a `TypeError`. Never returns. -/
theorem np_err {E : CoPset} {Φ : Byte → IP} {sp : Addr} {nj : Nat} {pm : Perm} {f : Regs}
    (hcfg : Cfg f) (hsl : 8 * natWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hrip : f .RIP = 0x407e4f#64) (h4 : (f .GPR)[4]! = sp - 24) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407e20#64 pushCode -∗
      slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj - 4) -∗ slots (sp - 32) 1 -∗ rtWorld -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc A B HW
  ihave %hpm := rtCtx_pm $$ HC
  ihave #Hm := np_msg $$ HC
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  ihave A := np_js hsl $$ A
  generalize hF : f .GPR = F0 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407e5b#64 := ⟨_, rfl⟩
  xstep Hc
  xstep Hc
  have e2 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = sp - 32 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]; bv_omega
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = 0x41849a#64 := by
    rw [hgpr]; simp (disch := decide) only [e2, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, -, -, -, Hb, Hd, -⟩
  have M := js_error_lit' (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (os := os) (pf := pm) (dqf := .discard) (fs := sb "TypeError: push: not an array") hcfg hrip rfl
  rw [h4c, h7c] at M
  iapply M (by bv_omega) (by unfold natWx seWx tnWx tsWx at hsl; bv_omega) hpm (by decide) (by decide)
    (by decide) $$ HC A Hos HSt Hm Hb Hd HΦ B

/-- The continuation of `nat_push` after `rt_set_elem` returns, with its frame. -/
abbrev npK (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) (nj : Nat) : IP :=
  iprop(∀ f', ⌜XRet Gr sp ra f'⌝ -∗ □ valOk (f' .GPR)[0]! -∗
    slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj - 4) -∗ slots (sp - 32) 1 -∗
    slots (sp - 16) 1 -∗ slots (sp - 8) 1 -∗ rtWorld -∗
    joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x407e73`: `rt_set_elem(a, len, w)`, then return the new length. -/
theorem np_set {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {p a w : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hsl : 8 * natWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hrip : f .RIP = 0x407e73#64) (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = p)
    (h0 : (f .GPR)[0]! = a) (h2 : (f .GPR)[2]! = w)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407e20#64 pushCode -∗ □ objAt p .arr -∗ □ valOk a -∗ □ valOk w -∗
      slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj - 4) -∗ slots (sp - 32) 1 -∗
      bytesQ (sp - 16) (.own 1) rwPerm (qword Gr[3]!) -∗ bytesQ (sp - 8) (.own 1) rwPerm (qword Gr[5]!) -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ npK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Ho #Ha #Hw R S0 S2 S3 HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave ⟨%n, %hn, Hn, Hcl⟩ := np_arrLen $$ Ho HW
  generalize hF : f .GPR = F0 at *
  xstep Hc
  rw [ptsN_eq_bytes 4 (p + 4#64)]
  xstep Hc with Hn (v := BitVec.ofNat 32 n)
  all_goals nat_noniris (try (simp (disch := decide) only [h3]))
  all_goals nat_noniris pside
  rw [← ptsN_eq_bytes 4 (p + 4#64)]
  ihave HW := Hcl $$ Hn
  have e1 := hgpr
  xstep Hc; xstep Hc
  have hs8 : (f .GPR)[4]! - 8 = sp - 32 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]; bv_omega
  have h7c : (f .GPR)[7]! = a := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
  have h6c : (f .GPR)[6]! = BitVec.setWidth 64 (BitVec.ofNat 32 n) ||| 0xfff9000000000000#64 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h2c : (f .GPR)[2]! = w := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h2]
  have h3c : (f .GPR)[3]! = p := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]
  have h5c : (f .GPR)[5]! = 0xfff9000000000000#64 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hkc : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5'; rw [hgpr]
    simp [calleeSaved] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk _ (by decide) (by decide) (by decide))
  clear e1 hgpr
  ihave ⟨S0, -⟩ := slots_succ.1 $$ S0
  icases S0 with ⟨%w0, S0⟩
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  generalize hF1 : f .GPR = F1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407e8b#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F1[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h4d : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have M := rt_set_elem_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (nj := nj) hcfg hrip rfl (by rw [h4d]; bv_omega)
    (by rw [h4d]; unfold natWx at hsl; bv_omega)
  rw [h4d, (g 7 (by decide)).trans h7c, (g 6 (by decide)).trans h6c, (g 2 (by decide)).trans h2c] at M
  ihave ⟨R, R'⟩ := (np_se hsl).1 $$ R
  ihave #Hi := int_valOk (v := BitVec.setWidth 64 (BitVec.ofNat 32 n) ||| 0xfff9000000000000#64)
    (by bv_decide)
  iapply M $$ HC HΦ Ha Hi Hw R' HW HJ S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%hr0, R', HW, HJ⟩ S0
  ihave S0 := nat_slot $$ S0
  ihave R := (np_se hsl).2 $$ [R R']
  · iframe R R'
  subst hra1
  clear M
  have hk4 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = F1[i]! := by
    intro i hi; rw [hk3 i hi, g i (by simp [calleeSaved] at hi; omega)]
  have h3e : (f3 .GPR)[3]! = p := (hk4 3 (by decide)).trans h3c
  have h5e : (f3 .GPR)[5]! = 0xfff9000000000000#64 := (hk4 5 (by decide)).trans h5c
  have hke : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5'; rw [hk4 i hi]; exact hkc i hi h3' h5'
  rw [show sp - 32 + 8 = sp - 24 by bv_omega] at h43
  clear hk4 hk3 g hkc h3c h5c h7c h6c h2c hs8 h4d hgpr
  ihave ⟨%n', %hn', Hn, Hcl⟩ := np_arrLen $$ Ho HW
  generalize hF3 : f3 .GPR = F3 at *
  rw [ptsN_eq_bytes 4 (p + 4#64)]
  xstep Hc with Hn (v := BitVec.ofNat 32 n')
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3e]))
  all_goals nat_noniris pside
  rw [← ptsN_eq_bytes 4 (p + 4#64)]
  ihave HW := Hcl $$ Hn
  xstep Hc
  have e1 := hgpr
  xstep Hc with S2 (v := Gr[3]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h43]))
  all_goals nat_noniris (try (rw [show sp - 24 + 8#64 = sp - 16 by bv_omega]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc with S3 (v := Gr[5]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e2, e3, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h43]))
  all_goals nat_noniris (try (rw [show sp - 24 + 8#64 + 8 = sp - 8 by bv_omega]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e4 := hgpr
  xstep Hc with Hra (v := ra)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e2, e3, e4, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h43]))
  all_goals nat_noniris (first | rw [show sp - 24 + 8#64 + 8 + 8 = sp by bv_omega] | rw [show sp - 24 + 8#64 + 8 + 8#64 = sp by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])))
  have hret : XRet Gr sp ra f3 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h43]
      bv_omega
    · intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact hke _ (by decide) (by decide) (by decide)
  have hr0 : (f3 .GPR)[0]! = BitVec.setWidth 64 (BitVec.ofNat 32 n') ||| 0xfff9000000000000#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5e]
  ihave #Hv := int_valOk (v := (f3 .GPR)[0]!) (by rw [hr0]; bv_decide)
  ihave S2 := nat_slot $$ S2
  ihave S3 := nat_slot $$ S3
  iapply K $$ %f3 %hret Hv R S0 S2 S3 HW HJ Hra

/-- `NatSpec`'s continuation, with the arguments and the unused word at `sp - 24`, as `npK`. -/
theorem np_fin {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {dq : DFrac} {ps : Perm} {vs : List (BitVec 64)}
    (hsl : 8 * natWx nj ≤ sp.toNat) :
    bytesQ Gr[7]! dq ps (wordsBytes vs) ∗ slots (sp - 24) 1 ∗
      retK E Φ sp ra dq' pm' Gr (fun f' => iprop(□ valOk (f' .GPR)[0]! ∗
        bytesQ Gr[7]! dq ps (wordsBytes vs) ∗
        slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj) ∗ rtWorld ∗ joinSt nj)) ⊢
      npK E Φ Gr sp ra dq' pm' nj := by
  iintro ⟨Ha, S1, K⟩
  iintro %f' %hr #Hv R S0 S2 S3 HW HJ Hra
  iapply K $$ %f' %hr [-Hra] Hra
  isplitr; · iexact Hv
  iframe Ha HW HJ
  ihave S := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).2 $$ [S2 S3]
  · iframe S2; iexact S3
  ihave S := (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).2 $$ [S1 S]
  · iframe S1; iexact S
  ihave S := (slots_split (a := sp - 32) (b := sp - 24) 1 3 (by bv_omega)).2 $$ [S0 S]
  · iframe S0; iexact S
  iapply (nat_top (sp := sp) (b := sp - 32) 4 (by rfl) (by unfold natWx; omega)).2
  iframe R; iexact S

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem nat_push_ns : NatSpec Layout.natPush := by
  intro HG E Φ ra dq' pm' f nj pm ps dq vs hcfg hrip hpr' hal hsl hnj hlen h6 h7 hps
  replace hrip : f .RIP = 0x407e20#64 := hrip
  iintro #HC #HΦ #Hvs Ha Hs HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := nat_push_code $$ Ht
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  ihave ⟨R, S⟩ := (nat_top (sp := sp) (b := sp - 32) 4 (by rfl) (by unfold natWx; omega)).1 $$ Hs
  ihave ⟨S0, S⟩ := (slots_split (a := sp - 32) (b := sp - 24) 1 3 (by bv_omega)).1 $$ S
  ihave ⟨S1, S⟩ := (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).1 $$ S
  ihave ⟨S2, S3⟩ := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).1 $$ S
  ihave ⟨⟨%w2, S2⟩, -⟩ := slots_succ.1 $$ S2
  ihave ⟨⟨%w3, S3⟩, -⟩ := slots_succ.1 $$ S3
  rw [ptsN_eq_bytes 8 (sp - 8) w3, ptsN_eq_bytes 8 (sp - 16) w2]
  xstep Hc with S3 writes (bytesOf 8 Gr[5]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hsp]))
  all_goals nat_noniris pside
  have e1 := hgpr
  xstep Hc with S2 writes (bytesOf 8 Gr[3]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, hsp]))
  all_goals nat_noniris (try (rw [show sp - 8 - 8 = sp - 16 by bv_omega]))
  all_goals nat_noniris pside
  rw [bytesOf_qword Gr[5]!, bytesOf_qword Gr[3]!]
  xstep Hc
  have hT : gpr32 f 6 = BitVec.ofNat 32 vs.length := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, h6]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  xstep Hc; xstep Hc
  rw [hT] at hrip
  have h4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = Gr[i]! := by
    intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hT hgpr
  have hal' : sp.toNat % 16 = 8 := hal
  split at hrip
  · iapply (np_err (nj := nj) hcfg hsl hal' hrip h4) $$ HC HΦ Hc R S0 HW
  rename_i hne
  have hl : 0 < vs.length := by
    rcases Nat.eq_zero_or_pos vs.length with h | h
    · exfalso; apply hne; left; simp [h]
    · exact h
  ihave ⟨#Hx, Hp, Hcl⟩ := nat_arg0 vs Gr[7]! hl $$ [Ha]
  · iframe Ha; iexact Hvs
  rw [ptsN_eq_bytes 8 Gr[7]!, bytesOf_qword]
  generalize hF : f .GPR = F0 at *
  xstep Hc with Hp (v := vs[0])
  all_goals nat_noniris (try (rw [g 7 (by decide)]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit hps (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  ihave Ha := Hcl $$ Hp
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have h4a : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  split at hrip
  · iapply (np_err (nj := nj) hcfg hsl hal' hrip h4a) $$ HC HΦ Hc R S0 HW
  rename_i ho
  have hx : vs[0] >>> 48 = 0xFFFC#64 := by revert ho; generalize vs[0] = v; bv_decide
  clear ho
  ihave Hv' := (show valOk vs[0] ⊢ iprop(⌜IsNum vs[0]⌝ ∨ ⌜IsSpecial vs[0]⌝ ∨
    ∃ k, ⌜vs[0] >>> 48 = 0xFFFC#64⌝ ∗ objAt (vs[0] &&& ptrMask) k) from .rfl) $$ Hx
  icases Hv' with (%hn | %hs | ⟨%k, -, #Ho⟩)
  · exfalso; unfold IsNum at hn; revert hx hn; generalize vs[0] = v; bv_decide
  · exfalso; obtain ⟨hs, -⟩ := hs; revert hx hs; generalize vs[0] = v; bv_decide
  have h0a : (f .GPR)[0]! = vs[0] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have ga : ∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = F0[i]! := by
    intro i h0 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF1 : f .GPR = F1 at *
  xstep Hc; xstep Hc
  have h3p : (f .GPR)[3]! = vs[0] &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0a]
    first | rfl | (unfold ptrMask; bv_decide)
  have gb : ∀ i, i ≠ 3 → (f .GPR)[i]! = F1[i]! := by
    intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hp : vs[0] &&& ptrMask = p at *
  ihave ⟨%dqt, Htt, Hret⟩ := rtWorld_ty $$ HW Ho
  rw [ptsN_eq_bytes 4 p]
  generalize hF2 : f .GPR = F2 at *
  xstep Hc with Htt (v := k.code)
  all_goals nat_noniris (try (rw [h3p]))
  all_goals nat_noniris pside
  rw [← ptsN_eq_bytes 4 p]
  ihave HW := Hret $$ Htt
  xstep Hc
  have hF2e : f .GPR = F2 := hgpr
  have gc : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 3 → i ≠ 4 → F2[i]! = Gr[i]! := by
    intro i h0 h2 h3 h4'; rw [gb i h3, ga i h0 h2, g i h4']
  have h4c : F2[4]! = sp - 24 := by rw [gb 4 (by decide), ga 4 (by decide) (by decide), h4]
  have h0c : F2[0]! = vs[0] := by rw [gb 0 (by decide), h0a]
  clear gb ga g h4a h0a h4
  split at hrip
  case isFalse =>
    iapply (np_err (nj := nj) hcfg hsl hal' hrip (by rw [hF2e]; exact h4c)) $$ HC HΦ Hc R S0 HW
  rename_i hb
  have hk : k = .arr := by
    cases k <;> simp only [Kind.code] at hb <;> first | rfl | (exfalso; revert hb; decide)
  subst hk
  clear hb hgpr
  xstep Hc
  have hT : gpr32 f 6 = BitVec.ofNat 32 vs.length := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne,
      gc 6 (by decide) (by decide) (by decide) (by decide), h6]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e1 := hgpr
  xstep Hc; xstep Hc
  rw [hT] at hrip
  have hk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5'; rw [hgpr]
    simp [calleeSaved] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (simp (disch := decide) only [vector_set!_getElem!_ne]; exact gc _ (by decide) (by decide) (by decide) (by decide))
  have h4d : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4c]
  have h3d : (f .GPR)[3]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3p]
  have h0d : (f .GPR)[0]! = vs[0] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0c]
  have h7d : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    exact gc 7 (by decide) (by decide) (by decide) (by decide)
  have h2d : (f .GPR)[2]! = 0xfffa000000000003#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  clear hT e1 hgpr
  split at hrip
  · ihave #Hu := nat_undef
    ihave K := np_fin (E := E) (Φ := Φ) (sp := sp) (ra := ra) (dq' := dq') (pm' := pm') (nj := nj)
      (Gr := Gr) (dq := dq) (ps := ps) (vs := vs) hsl $$ [Ha S1 K]
    · iframe Ha S1; iexact K
    iapply (np_set hpr' hcfg hsl hal' hrip h4d h3d h0d h2d hk) $$ HC HΦ Hc Ho Hx Hu R S0 S2 S3 HW HJ Hra K
  rename_i hne
  have hl : 1 < vs.length := by
    rcases Nat.lt_or_ge 1 vs.length with h | h
    · exact h
    · exfalso; apply hne; have : vs.length = 1 := by omega
      simp [this]
  ihave ⟨#Hy, Hp, Hcl⟩ := nat_arg1 vs Gr[7]! hl $$ [Ha]
  · iframe Ha; iexact Hvs
  rw [ptsN_eq_bytes 8 (Gr[7]! + 8), bytesOf_qword vs[1]]
  generalize hF3 : f .GPR = F3 at *
  xstep Hc with Hp (v := vs[1])
  all_goals nat_noniris (try (rw [h7d]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit hps (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  ihave Ha := Hcl $$ Hp
  ihave K := np_fin (E := E) (Φ := Φ) (sp := sp) (ra := ra) (dq' := dq') (pm' := pm') (nj := nj)
    (Gr := Gr) (dq := dq) (ps := ps) (vs := vs) hsl $$ [Ha S1 K]
  · iframe Ha S1; iexact K
  have gd : ∀ i, i ≠ 2 → (f .GPR)[i]! = F3[i]! := by
    intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply (np_set hpr' hcfg hsl hal' hrip ((gd 4 (by decide)).trans h4d) ((gd 3 (by decide)).trans h3d)
    ((gd 0 (by decide)).trans h0d) (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
    (fun i hi h3' h5' => (gd i (by simp [calleeSaved] at hi; omega)).trans (hk i hi h3' h5')))
    $$ HC HΦ Hc Ho Hx Hy R S0 S2 S3 HW HJ Hra K

end heap
end SafeJIT.X86.Sep
