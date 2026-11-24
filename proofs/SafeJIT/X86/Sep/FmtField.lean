/-
`field` (`src/libc/fmt.c`) in separation logic.
-/
import SafeJIT.X86.Sep.Intf.Fmt
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `field`, `0x408ae0`–`0x408cc0`. -/
def fieldCode : List Byte :=
  [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x4d, 0x89, 0xc5, 0x41, 0x54, 0x55, 0x53, 0x48, 0x89, 0xfb,
   0x48, 0x83, 0xec, 0x58, 0x48, 0x8b, 0x6e, 0x08, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00,
   0x48, 0x89, 0x74, 0x24, 0x08, 0x48, 0x89, 0x54, 0x24, 0x10, 0x4c, 0x01, 0xc0, 0x48, 0x89, 0x4c,
   0x24, 0x20, 0x48, 0x01, 0xc8, 0x4c, 0x89, 0x4c, 0x24, 0x28, 0x48, 0x39, 0xe8, 0x0f, 0x82, 0x9d,
   0x00, 0x00, 0x00, 0x31, 0xed, 0x48, 0x8b, 0x54, 0x24, 0x20, 0x48, 0x8b, 0x74, 0x24, 0x10, 0x48,
   0x89, 0xdf, 0xe8, 0x29, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x44, 0x24, 0x08, 0x66, 0x0f, 0x6f, 0x05,
   0x4c, 0x06, 0x01, 0x00, 0x8b, 0x08, 0x85, 0xc9, 0x75, 0x10, 0x48, 0x8b, 0x44, 0x24, 0x08, 0x8b,
   0x50, 0x04, 0x85, 0xd2, 0x0f, 0x85, 0x0d, 0x01, 0x00, 0x00, 0x0f, 0x29, 0x44, 0x24, 0x30, 0x0f,
   0x29, 0x44, 0x24, 0x40, 0x4d, 0x85, 0xed, 0x74, 0x27, 0x4c, 0x8d, 0x64, 0x24, 0x30, 0x66, 0x90,
   0x41, 0xbe, 0x20, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe6, 0x48, 0x89, 0xdf, 0x4d, 0x39, 0xf5, 0x4d,
   0x0f, 0x46, 0xf5, 0x4c, 0x89, 0xf2, 0xe8, 0xd5, 0xfe, 0xff, 0xff, 0x4d, 0x29, 0xf5, 0x75, 0xe0,
   0x48, 0x8b, 0x94, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x74, 0x24, 0x28, 0x48, 0x89, 0xdf,
   0xe8, 0xbb, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x44, 0x24, 0x08, 0x8b, 0x00, 0x85, 0xc0, 0x75, 0x67,
   0x48, 0x83, 0xc4, 0x58, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0x41, 0x5f, 0xc3, 0x90,
   0x48, 0x29, 0xc5, 0x48, 0x8b, 0x44, 0x24, 0x08, 0x48, 0x83, 0x38, 0x00, 0x0f, 0x85, 0x53, 0xff,
   0xff, 0xff, 0x66, 0x0f, 0x6f, 0x05, 0xa6, 0x05, 0x01, 0x00, 0x49, 0x89, 0xef, 0x4c, 0x8d, 0x64,
   0x24, 0x30, 0x0f, 0x29, 0x44, 0x24, 0x30, 0x0f, 0x29, 0x44, 0x24, 0x40, 0x0f, 0x1f, 0x40, 0x00,
   0xb8, 0x20, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe6, 0x48, 0x89, 0xdf, 0x49, 0x39, 0xc7, 0x49, 0x0f,
   0x46, 0xc7, 0x49, 0x89, 0xc6, 0x48, 0x89, 0xc2, 0xe8, 0x53, 0xfe, 0xff, 0xff, 0x4d, 0x29, 0xf7,
   0x75, 0xde, 0xe9, 0x0e, 0xff, 0xff, 0xff, 0x66, 0x0f, 0x6f, 0x05, 0x61, 0x05, 0x01, 0x00, 0x0f,
   0x29, 0x44, 0x24, 0x30, 0x0f, 0x29, 0x44, 0x24, 0x40, 0x48, 0x85, 0xed, 0x74, 0x82, 0x4c, 0x8d,
   0x64, 0x24, 0x30, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x41, 0xbd, 0x20, 0x00, 0x00, 0x00, 0x4c, 0x89,
   0xe6, 0x48, 0x89, 0xdf, 0x4c, 0x39, 0xed, 0x4c, 0x0f, 0x46, 0xed, 0x4c, 0x89, 0xea, 0xe8, 0x0d,
   0xfe, 0xff, 0xff, 0x4c, 0x29, 0xed, 0x75, 0xe0, 0x48, 0x83, 0xc4, 0x58, 0x5b, 0x5d, 0x41, 0x5c,
   0x41, 0x5d, 0x41, 0x5e, 0x41, 0x5f, 0xc3, 0x0f, 0x29, 0x44, 0x24, 0x30, 0x0f, 0x29, 0x44, 0x24,
   0x40, 0x48, 0x85, 0xed, 0x0f, 0x84, 0xe0, 0xfe, 0xff, 0xff, 0x49, 0x89, 0xef, 0x4c, 0x8d, 0x64,
   0x24, 0x30, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x41, 0xbe, 0x20, 0x00, 0x00, 0x00, 0x4c, 0x89,
   0xe6, 0x48, 0x89, 0xdf, 0x0f, 0x29, 0x44, 0x24, 0x10, 0x4d, 0x39, 0xf7, 0x4d, 0x0f, 0x46, 0xf7,
   0x4c, 0x89, 0xf2, 0xe8, 0xb8, 0xfd, 0xff, 0xff, 0x4d, 0x29, 0xf7, 0x66, 0x0f, 0x6f, 0x44, 0x24,
   0x10, 0x75, 0xd5, 0xe9, 0xa2, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]

variable [G : EngineGS]

theorem field_code : textCode ⊢ codeAt 0x408ae0#64 fieldCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds SafeJIT.X86.Sep.out_spec.Stmt]

theorem cmov_cond (x : BitVec 64) :
    (BitVec.ofBool (x.usubOverflow 32#64) = 1#1 ∨ BitVec.ofBool (x - 32#64 == 0) = 1#1) ↔ x ≤ 32#64 := by
  bv_decide

/-- `cmp $32; cmovbe`: the chunk size `min x 32`. -/
theorem cmov_min32 {x : BitVec 64} :
    (if BitVec.ofBool (x.usubOverflow 32#64) = 1#1 ∨ BitVec.ofBool (x - 32#64 == 0) = 1#1 then x else 32#64) =
      BitVec.ofNat 64 (min x.toNat 32) := by
  apply BitVec.eq_of_toNat_eq
  by_cases h : x.toNat ≤ 32
  · rw [if_pos ((cmov_cond x).2 (by bv_omega))]
    simp; omega
  · rw [if_neg (fun hc => h (by have := (cmov_cond x).1 hc; bv_omega))]
    simp; omega

theorem xmm0_lo {n : Nat} (z : Vector (BitVec 512) n) (hn : 0 < n) (v : BitVec 128) :
    ((z.set! 0 (setXmm z[0]! v))[0]!).extractLsb' 0 128 = v := by
  rw [vector_set!_getElem!_self _ _ _ hn]
  unfold setXmm
  generalize z[0]! = a
  bv_decide

section fd
variable {E : CoPset} {Φ : Byte → IP} {sp : Addr}

/-- A call of `out` from `field`'s frame (RSP `sp - 136` before the call). -/
theorem fd_out {o : Addr} {os : OS} {acc : List Byte} {r : Nat} {dq : DFrac} {p : Perm}
    {bs : List Byte} {ra1 : Addr} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x408a60#64)
    (h4 : (f .GPR)[4]! = sp - 144) (h7 : (f .GPR)[7]! = o) (hlen : bs.length = (f .GPR)[2]!.toNat)
    (hpr : p.r = true) (hr : bs.length ≤ r) :
    ⊢ textCode -∗ slots (sp - 256) 14 -∗ bytesQ (sp - 144) (.own 1) rwPerm (qword ra1) -∗
      osIs os -∗ sinkAt os o acc r -∗ bytesQ (f .GPR)[6]! dq p bs -∗
      (∀ f' os', ⌜XRet (f .GPR) (sp - 144) ra1 f'⌝ -∗ ⌜SameFds os os'⌝ -∗
        slots (sp - 256) 14 -∗ word8 (sp - 144) -∗ osIs os' -∗ sinkAt os' o (acc ++ bs) (r - bs.length) -∗
        bytesQ (f .GPR)[6]! dq p bs -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Ht Hs H0 Hos Hk Hb K
  have M := out_spec (E := E) (Φ := Φ) (os := os) (acc := acc) (dq := dq) (p := p) (bs := bs) (r := r)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hlen hpr hr
  rw [h4, h7, show sp - 144 - 112 = sp - 256 by bv_omega] at M
  iapply M $$ Ht Hs Hos Hk Hb H0
  iintro %f' %hx ⟨%os', %hs, Hs, Hos, Hk, Hb⟩ H0
  iapply K $$ %f' %os' %hx %hs Hs [H0] Hos Hk Hb
  iexists ra1; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H0

/-- The continuation of a padding loop of `field` exiting to `X`. -/
abbrev padK (E : CoPset) (Φ : Byte → IP) (sp o X : Addr) (S : List Nat) (G0 : Vector (BitVec 64) 16)
    (os : OS) (acc : List Byte) (r m : Nat) (c : Byte) : IP :=
  iprop(∀ f' os', ⌜Cfg f' ∧ f' .RIP = X ∧ (f' .GPR)[4]! = sp - 136 ∧ (f' .GPR)[3]! = o ∧
      (f' .GPR)[12]! = sp - 88 ∧ (∀ j ∈ S, (f' .GPR)[j]! = G0[j]!) ∧ SameFds os os'⌝ -∗
    slots (sp - 256) 14 -∗ word8 (sp - 144) -∗ bytesAt (sp - 88) rwPerm (List.replicate 32 c) -∗
    osIs os' -∗ sinkAt os' o (acc ++ List.replicate m c) (r - m) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- `field`'s first padding loop (`0x408bf0`, spaces before the prefix) with `m` bytes to go. -/
def padA (E : CoPset) (Φ : Byte → IP) (sp o : Addr) (G0 : Vector (BitVec 64) 16) (c : Byte) (m : Nat) :
    Prop :=
  ∀ (os : OS) (acc : List Byte) (r : Nat) (f : Regs), m ≤ r → Cfg f → f .RIP = 0x408bf0#64 →
    (f .GPR)[4]! = sp - 136 → (f .GPR)[3]! = o → (f .GPR)[12]! = sp - 88 →
    (f .GPR)[15]! = BitVec.ofNat 64 m → (∀ j ∈ [5, 13], (f .GPR)[j]! = G0[j]!) →
    ⊢ codeAt 0x408ae0#64 fieldCode -∗ textCode -∗ slots (sp - 256) 14 -∗ word8 (sp - 144) -∗
      bytesAt (sp - 88) rwPerm (List.replicate 32 c) -∗ osIs os -∗ sinkAt os o acc r -∗
      padK E Φ sp o 0x408b25#64 [5, 13] G0 os acc r m c -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 4000000 in
theorem padA_iter {o : Addr} {G0 : Vector (BitVec 64) 16} {c : Byte} (m : Nat) (hm0 : 0 < m)
    (hm : m < 2 ^ 64) (hnext : 32 < m → padA E Φ sp o G0 c (m - 32)) : padA E Φ sp o G0 c m := by
  intro os acc r f hr hcfg hrip h4 h3 h12 h15 hS
  generalize hG : f .GPR = Gr at *
  iintro #Hc #Ht Hs Hra Hbuf Hos Hk K
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [cmov_min32, h15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at hgpr
  ihave ⟨%w0, H0⟩ := Hra
  rw [ptsN_eq_bytes 8 (sp - 144) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408c0d#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 136 - 8 = sp - 144 by bv_omega]
  all_goals try (subst hra1; mside)
  have g : ∀ j, j ≠ 0 → j ≠ 2 → j ≠ 4 → j ≠ 6 → j ≠ 7 → j ≠ 14 → (f .GPR)[j]! = Gr[j]! := by
    intro j j0 j2 j4 j6 j7 j14; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j0.symm, vector_set!_getElem!_ne _ _ _ _ j2.symm,
      vector_set!_getElem!_ne _ _ _ _ j4.symm, vector_set!_getElem!_ne _ _ _ _ j6.symm,
      vector_set!_getElem!_ne _ _ _ _ j7.symm, vector_set!_getElem!_ne _ _ _ _ j14.symm]
  have k4 : (f .GPR)[4]! = sp - 144 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k2 : (f .GPR)[2]! = BitVec.ofNat 64 (min m 32) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = sp - 88 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h12
  have k7 : (f .GPR)[7]! = o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h3
  have k14 : (f .GPR)[14]! = BitVec.ofNat 64 (min m 32) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave ⟨Hb1, Hb2⟩ := (bytesAt_rep_add (sp - 88) c (min m 32) (32 - min m 32)).1 $$ [Hbuf]
  · rw [show min m 32 + (32 - min m 32) = 32 by omega]; iexact Hbuf
  ihave H0 : bytesQ (sp - 144) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply (fd_out (bs := List.replicate (min m 32) c) (dq := .own 1) (p := rwPerm) hcfg hrip k4 k7
    (by rw [k2, List.length_replicate, BitVec.toNat_ofNat]; omega) rfl
    (by rw [List.length_replicate]; omega)) $$ Ht Hs H0 Hos Hk [Hb1]
  · rw [k6]; iexact Hb1
  iintro %f' %os' %hx %hs Hs Hra Hos Hk Hb1
  ihave Hbuf := (bytesAt_rep_add (sp - 88) c (min m 32) (32 - min m 32)).2 $$ [Hb1 Hb2]
  · isplitl [Hb1]
    · rw [k6]; iexact Hb1
    · iexact Hb2
  rw [show min m 32 + (32 - min m 32) = 32 by omega]
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  clear hcfg hrip
  rename_i hcfg0 hrip0
  have hcfg := hcfg'
  have hrip : f' .RIP = 0x408c0d#64 := by rw [hrip', hra1]
  clear hgpr hzmm
  generalize hG1 : f' .GPR = G1 at *
  xstep Hc
  xstep Hc
  have gg : ∀ j ∈ [3, 5, 12, 13], G1[j]! = Gr[j]! := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;>
      (rw [hcs' _ (by decide)]; exact g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have e15 : G1[15]! = BitVec.ofNat 64 m := by
    rw [hcs' 15 (by decide), g 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h15]
  have e14 : G1[14]! = BitVec.ofNat 64 (min m 32) := by rw [hcs' 14 (by decide), k14]
  rw [e15, e14] at hrip hgpr
  have r4 : (G1.set! 15 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[4]! = sp - 136 := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4']; bv_omega
  have r3 : (G1.set! 15 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[3]! = o := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gg 3 (by decide), h3]
  have r12 : (G1.set! 15 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[12]! = sp - 88 := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gg 12 (by decide), h12]
  have rS : ∀ j ∈ [5, 13], (G1.set! 15 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[j]! = G0[j]! := by
    intro j hj
    have hj' := hj
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj'
    rw [vector_set!_getElem!_ne _ _ _ _ (by omega), gg j (by rcases hj' with rfl | rfl <;> decide)]
    exact hS j hj
  have r15 : (G1.set! 15 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[15]! =
      BitVec.ofNat 64 (m - min m 32) := by
    simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  generalize G1.set! 15 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)) = G2 at hgpr r4 r3 r12 rS r15
  by_cases hlt : 32 < m
  · have hn : min m 32 = 32 := by omega
    rw [if_pos ((ofBool_sub_eq_zero hm (by omega)).2 (by omega))] at hrip
    rw [hn] at r15
    ihave Hk : sinkAt os' o (acc ++ List.replicate 32 c) (r - 32) $$ [Hk]
    · rw [List.length_replicate, hn]; iexact Hk
    iapply (hnext hlt os' (acc ++ List.replicate 32 c) (r - 32) f' (by omega) hcfg hrip
      (by rw [hgpr, r4]) (by rw [hgpr, r3]) (by rw [hgpr, r12]) (by rw [hgpr, r15])
      (by rw [hgpr]; exact rS)) $$ Hc Ht Hs Hra Hbuf Hos Hk
    iintro %f2 %os2 %⟨c1, c2, c3, c4, c5, c6, hs2⟩ Hs Hra Hbuf Hos Hk
    iapply K $$ %f2 %os2 %⟨c1, c2, c3, c4, c5, c6, hs.trans hs2⟩ Hs Hra Hbuf Hos [Hk]
    rw [List.append_assoc, List.replicate_append_replicate, show 32 + (m - 32) = m by omega,
      show r - 32 - (m - 32) = r - m by omega]
    iexact Hk
  · have hn : min m 32 = m := by omega
    rw [hn, if_neg (fun h => absurd ((ofBool_sub_eq_zero hm hm).1 h) (by omega))] at hrip
    xstep Hc
    iapply K $$ %f' %os' %⟨hcfg, hrip, by rw [hgpr, r4], by rw [hgpr, r3], by rw [hgpr, r12],
      by rw [hgpr]; exact rS, hs⟩ Hs Hra Hbuf Hos [Hk]
    rw [List.length_replicate, hn]; iexact Hk

theorem padA_all {o : Addr} {G0 : Vector (BitVec 64) 16} {c : Byte} :
    ∀ k m, 0 < m → m ≤ 32 * k → m < 2 ^ 64 → padA E Φ sp o G0 c m := by
  intro k
  induction k with
  | zero => intro m h0 h; omega
  | succ k ih =>
    intro m h0 h hm
    exact padA_iter m h0 hm fun hlt => ih (m - 32) (by omega) (by omega) (by omega)
/-- `field`'s zero padding loop (`0x408b70`, the `zeros` zeros) with `m` bytes to go. -/
def padB (E : CoPset) (Φ : Byte → IP) (sp o : Addr) (G0 : Vector (BitVec 64) 16) (c : Byte) (m : Nat) :
    Prop :=
  ∀ (os : OS) (acc : List Byte) (r : Nat) (f : Regs), m ≤ r → Cfg f → f .RIP = 0x408b70#64 →
    (f .GPR)[4]! = sp - 136 → (f .GPR)[3]! = o → (f .GPR)[12]! = sp - 88 →
    (f .GPR)[13]! = BitVec.ofNat 64 m → (∀ j ∈ [5], (f .GPR)[j]! = G0[j]!) →
    ⊢ codeAt 0x408ae0#64 fieldCode -∗ textCode -∗ slots (sp - 256) 14 -∗ word8 (sp - 144) -∗
      bytesAt (sp - 88) rwPerm (List.replicate 32 c) -∗ osIs os -∗ sinkAt os o acc r -∗
      padK E Φ sp o 0x408b90#64 [5] G0 os acc r m c -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 4000000 in
theorem padB_iter {o : Addr} {G0 : Vector (BitVec 64) 16} {c : Byte} (m : Nat) (hm0 : 0 < m)
    (hm : m < 2 ^ 64) (hnext : 32 < m → padB E Φ sp o G0 c (m - 32)) : padB E Φ sp o G0 c m := by
  intro os acc r f hr hcfg hrip h4 h3 h12 h13 hS
  generalize hG : f .GPR = Gr at *
  iintro #Hc #Ht Hs Hra Hbuf Hos Hk K
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [cmov_min32, h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at hgpr
  ihave ⟨%w0, H0⟩ := Hra
  rw [ptsN_eq_bytes 8 (sp - 144) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408b8b#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 136 - 8 = sp - 144 by bv_omega]
  all_goals try (subst hra1; mside)
  have g : ∀ j, j ≠ 2 → j ≠ 4 → j ≠ 6 → j ≠ 7 → j ≠ 14 → (f .GPR)[j]! = Gr[j]! := by
    intro j j2 j4 j6 j7 j14; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j2.symm, vector_set!_getElem!_ne _ _ _ _ j4.symm, vector_set!_getElem!_ne _ _ _ _ j6.symm, vector_set!_getElem!_ne _ _ _ _ j7.symm, vector_set!_getElem!_ne _ _ _ _ j14.symm]
  have k4 : (f .GPR)[4]! = sp - 144 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k2 : (f .GPR)[2]! = BitVec.ofNat 64 (min m 32) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = sp - 88 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h12
  have k7 : (f .GPR)[7]! = o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h3
  have k14 : (f .GPR)[14]! = BitVec.ofNat 64 (min m 32) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave ⟨Hb1, Hb2⟩ := (bytesAt_rep_add (sp - 88) c (min m 32) (32 - min m 32)).1 $$ [Hbuf]
  · rw [show min m 32 + (32 - min m 32) = 32 by omega]; iexact Hbuf
  ihave H0 : bytesQ (sp - 144) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply (fd_out (bs := List.replicate (min m 32) c) (dq := .own 1) (p := rwPerm) hcfg hrip k4 k7
    (by rw [k2, List.length_replicate, BitVec.toNat_ofNat]; omega) rfl
    (by rw [List.length_replicate]; omega)) $$ Ht Hs H0 Hos Hk [Hb1]
  · rw [k6]; iexact Hb1
  iintro %f' %os' %hx %hs Hs Hra Hos Hk Hb1
  ihave Hbuf := (bytesAt_rep_add (sp - 88) c (min m 32) (32 - min m 32)).2 $$ [Hb1 Hb2]
  · isplitl [Hb1]
    · rw [k6]; iexact Hb1
    · iexact Hb2
  rw [show min m 32 + (32 - min m 32) = 32 by omega]
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  clear hcfg hrip
  rename_i hcfg0 hrip0
  have hcfg := hcfg'
  have hrip : f' .RIP = 0x408b8b#64 := by rw [hrip', hra1]
  clear hgpr hzmm
  generalize hG1 : f' .GPR = G1 at *
  xstep Hc
  xstep Hc
  have gg : ∀ j ∈ [3, 5, 12, 15], G1[j]! = Gr[j]! := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;>
      (rw [hcs' _ (by decide)]; exact g _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have e13 : G1[13]! = BitVec.ofNat 64 m := by
    rw [hcs' 13 (by decide), g 13 (by decide) (by decide) (by decide) (by decide) (by decide), h13]
  have e14 : G1[14]! = BitVec.ofNat 64 (min m 32) := by rw [hcs' 14 (by decide), k14]
  rw [e13, e14] at hrip hgpr
  have r4 : (G1.set! 13 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[4]! = sp - 136 := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4']; bv_omega
  have r3 : (G1.set! 13 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[3]! = o := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gg 3 (by decide), h3]
  have r12 : (G1.set! 13 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[12]! = sp - 88 := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gg 12 (by decide), h12]
  have rS : ∀ j ∈ [5], (G1.set! 13 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[j]! = G0[j]! := by
    intro j hj
    have hj' := hj
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj'
    rw [vector_set!_getElem!_ne _ _ _ _ (by omega), gg j (by rcases hj' with rfl; decide)]
    exact hS j hj
  have r13 : (G1.set! 13 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[13]! =
      BitVec.ofNat 64 (m - min m 32) := by
    simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  generalize G1.set! 13 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)) = G2 at hgpr r4 r3 r12 rS r13
  by_cases hlt : 32 < m
  · have hn : min m 32 = 32 := by omega
    rw [if_pos ((ofBool_sub_eq_zero hm (by omega)).2 (by omega))] at hrip
    rw [hn] at r13
    ihave Hk : sinkAt os' o (acc ++ List.replicate 32 c) (r - 32) $$ [Hk]
    · rw [List.length_replicate, hn]; iexact Hk
    iapply (hnext hlt os' (acc ++ List.replicate 32 c) (r - 32) f' (by omega) hcfg hrip
      (by rw [hgpr, r4]) (by rw [hgpr, r3]) (by rw [hgpr, r12]) (by rw [hgpr, r13])
      (by rw [hgpr]; exact rS)) $$ Hc Ht Hs Hra Hbuf Hos Hk
    iintro %f2 %os2 %⟨c1, c2, c3, c4, c5, c6, hs2⟩ Hs Hra Hbuf Hos Hk
    iapply K $$ %f2 %os2 %⟨c1, c2, c3, c4, c5, c6, hs.trans hs2⟩ Hs Hra Hbuf Hos [Hk]
    rw [List.append_assoc, List.replicate_append_replicate, show 32 + (m - 32) = m by omega,
      show r - 32 - (m - 32) = r - m by omega]
    iexact Hk
  · have hn : min m 32 = m := by omega
    rw [hn, if_neg (fun h => absurd ((ofBool_sub_eq_zero hm hm).1 h) (by omega))] at hrip
    iapply K $$ %f' %os' %⟨hcfg, hrip, by rw [hgpr, r4], by rw [hgpr, r3], by rw [hgpr, r12],
      by rw [hgpr]; exact rS, hs⟩ Hs Hra Hbuf Hos [Hk]
    rw [List.length_replicate, hn]; iexact Hk

theorem padB_all {o : Addr} {G0 : Vector (BitVec 64) 16} {c : Byte} :
    ∀ k m, 0 < m → m ≤ 32 * k → m < 2 ^ 64 → padB E Φ sp o G0 c m := by
  intro k
  induction k with
  | zero => intro m h0 h; omega
  | succ k ih =>
    intro m h0 h hm
    exact padB_iter m h0 hm fun hlt => ih (m - 32) (by omega) (by omega) (by omega)

/-- `field`'s last padding loop (`0x408c38`, spaces after the body) with `m` bytes to go. -/
def padD (E : CoPset) (Φ : Byte → IP) (sp o : Addr) (G0 : Vector (BitVec 64) 16) (c : Byte) (m : Nat) :
    Prop :=
  ∀ (os : OS) (acc : List Byte) (r : Nat) (f : Regs), m ≤ r → Cfg f → f .RIP = 0x408c38#64 →
    (f .GPR)[4]! = sp - 136 → (f .GPR)[3]! = o → (f .GPR)[12]! = sp - 88 →
    (f .GPR)[5]! = BitVec.ofNat 64 m → (∀ j ∈ ([] : List Nat), (f .GPR)[j]! = G0[j]!) →
    ⊢ codeAt 0x408ae0#64 fieldCode -∗ textCode -∗ slots (sp - 256) 14 -∗ word8 (sp - 144) -∗
      bytesAt (sp - 88) rwPerm (List.replicate 32 c) -∗ osIs os -∗ sinkAt os o acc r -∗
      padK E Φ sp o 0x408c58#64 ([] : List Nat) G0 os acc r m c -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 4000000 in
theorem padD_iter {o : Addr} {G0 : Vector (BitVec 64) 16} {c : Byte} (m : Nat) (hm0 : 0 < m)
    (hm : m < 2 ^ 64) (hnext : 32 < m → padD E Φ sp o G0 c (m - 32)) : padD E Φ sp o G0 c m := by
  intro os acc r f hr hcfg hrip h4 h3 h12 h5 hS
  generalize hG : f .GPR = Gr at *
  iintro #Hc #Ht Hs Hra Hbuf Hos Hk K
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [cmov_min32, h5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at hgpr
  ihave ⟨%w0, H0⟩ := Hra
  rw [ptsN_eq_bytes 8 (sp - 144) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408c53#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 136 - 8 = sp - 144 by bv_omega]
  all_goals try (subst hra1; mside)
  have g : ∀ j, j ≠ 2 → j ≠ 4 → j ≠ 6 → j ≠ 7 → j ≠ 13 → (f .GPR)[j]! = Gr[j]! := by
    intro j j2 j4 j6 j7 j13; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j2.symm, vector_set!_getElem!_ne _ _ _ _ j4.symm, vector_set!_getElem!_ne _ _ _ _ j6.symm, vector_set!_getElem!_ne _ _ _ _ j7.symm, vector_set!_getElem!_ne _ _ _ _ j13.symm]
  have k4 : (f .GPR)[4]! = sp - 144 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k2 : (f .GPR)[2]! = BitVec.ofNat 64 (min m 32) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = sp - 88 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h12
  have k7 : (f .GPR)[7]! = o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h3
  have k13 : (f .GPR)[13]! = BitVec.ofNat 64 (min m 32) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave ⟨Hb1, Hb2⟩ := (bytesAt_rep_add (sp - 88) c (min m 32) (32 - min m 32)).1 $$ [Hbuf]
  · rw [show min m 32 + (32 - min m 32) = 32 by omega]; iexact Hbuf
  ihave H0 : bytesQ (sp - 144) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply (fd_out (bs := List.replicate (min m 32) c) (dq := .own 1) (p := rwPerm) hcfg hrip k4 k7
    (by rw [k2, List.length_replicate, BitVec.toNat_ofNat]; omega) rfl
    (by rw [List.length_replicate]; omega)) $$ Ht Hs H0 Hos Hk [Hb1]
  · rw [k6]; iexact Hb1
  iintro %f' %os' %hx %hs Hs Hra Hos Hk Hb1
  ihave Hbuf := (bytesAt_rep_add (sp - 88) c (min m 32) (32 - min m 32)).2 $$ [Hb1 Hb2]
  · isplitl [Hb1]
    · rw [k6]; iexact Hb1
    · iexact Hb2
  rw [show min m 32 + (32 - min m 32) = 32 by omega]
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  clear hcfg hrip
  rename_i hcfg0 hrip0
  have hcfg := hcfg'
  have hrip : f' .RIP = 0x408c53#64 := by rw [hrip', hra1]
  clear hgpr hzmm
  generalize hG1 : f' .GPR = G1 at *
  xstep Hc
  xstep Hc
  have gg : ∀ j ∈ [3, 12, 14, 15], G1[j]! = Gr[j]! := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;>
      (rw [hcs' _ (by decide)]; exact g _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have e5 : G1[5]! = BitVec.ofNat 64 m := by
    rw [hcs' 5 (by decide), g 5 (by decide) (by decide) (by decide) (by decide) (by decide), h5]
  have e13 : G1[13]! = BitVec.ofNat 64 (min m 32) := by rw [hcs' 13 (by decide), k13]
  rw [e5, e13] at hrip hgpr
  have r4 : (G1.set! 5 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[4]! = sp - 136 := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4']; bv_omega
  have r3 : (G1.set! 5 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[3]! = o := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gg 3 (by decide), h3]
  have r12 : (G1.set! 5 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[12]! = sp - 88 := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gg 12 (by decide), h12]
  have rS : ∀ j ∈ ([] : List Nat), (G1.set! 5 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[j]! = G0[j]! := by
    intro j hj; simp at hj
  have r5 : (G1.set! 5 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[5]! =
      BitVec.ofNat 64 (m - min m 32) := by
    simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  generalize G1.set! 5 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)) = G2 at hgpr r4 r3 r12 rS r5
  by_cases hlt : 32 < m
  · have hn : min m 32 = 32 := by omega
    rw [if_pos ((ofBool_sub_eq_zero hm (by omega)).2 (by omega))] at hrip
    rw [hn] at r5
    ihave Hk : sinkAt os' o (acc ++ List.replicate 32 c) (r - 32) $$ [Hk]
    · rw [List.length_replicate, hn]; iexact Hk
    iapply (hnext hlt os' (acc ++ List.replicate 32 c) (r - 32) f' (by omega) hcfg hrip
      (by rw [hgpr, r4]) (by rw [hgpr, r3]) (by rw [hgpr, r12]) (by rw [hgpr, r5])
      (by rw [hgpr]; exact rS)) $$ Hc Ht Hs Hra Hbuf Hos Hk
    iintro %f2 %os2 %⟨c1, c2, c3, c4, c5, c6, hs2⟩ Hs Hra Hbuf Hos Hk
    iapply K $$ %f2 %os2 %⟨c1, c2, c3, c4, c5, c6, hs.trans hs2⟩ Hs Hra Hbuf Hos [Hk]
    rw [List.append_assoc, List.replicate_append_replicate, show 32 + (m - 32) = m by omega,
      show r - 32 - (m - 32) = r - m by omega]
    iexact Hk
  · have hn : min m 32 = m := by omega
    rw [hn, if_neg (fun h => absurd ((ofBool_sub_eq_zero hm hm).1 h) (by omega))] at hrip
    iapply K $$ %f' %os' %⟨hcfg, hrip, by rw [hgpr, r4], by rw [hgpr, r3], by rw [hgpr, r12],
      by rw [hgpr]; exact rS, hs⟩ Hs Hra Hbuf Hos [Hk]
    rw [List.length_replicate, hn]; iexact Hk

theorem padD_all {o : Addr} {G0 : Vector (BitVec 64) 16} {c : Byte} :
    ∀ k m, 0 < m → m ≤ 32 * k → m < 2 ^ 64 → padD E Φ sp o G0 c m := by
  intro k
  induction k with
  | zero => intro m h0 h; omega
  | succ k ih =>
    intro m h0 h hm
    exact padD_iter m h0 hm fun hlt => ih (m - 32) (by omega) (by omega) (by omega)


/-- The continuation of `field`'s third padding loop, which spills `xmm0` to `sp - 120`. -/
abbrev padKC (E : CoPset) (Φ : Byte → IP) (sp o : Addr) (G0 : Vector (BitVec 64) 16) (V : BitVec 128)
    (os : OS) (acc : List Byte) (r m : Nat) (c : Byte) : IP :=
  iprop(∀ f' os' W', ⌜Cfg f' ∧ f' .RIP = 0x408b5a#64 ∧ (f' .GPR)[4]! = sp - 136 ∧ (f' .GPR)[3]! = o ∧
      (f' .GPR)[12]! = sp - 88 ∧ (∀ j ∈ [5, 13], (f' .GPR)[j]! = G0[j]!) ∧
      ((f' .ZMM)[0]!).extractLsb' 0 128 = V ∧ SameFds os os'⌝ -∗
    slots (sp - 256) 14 -∗ word8 (sp - 144) -∗ bytesAt (sp - 88) rwPerm (List.replicate 32 c) -∗
    bytesAt (sp - 120) rwPerm (bytesOf 16 W') -∗
    osIs os' -∗ sinkAt os' o (acc ++ List.replicate m c) (r - m) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- `field`'s third padding loop (`0x408c88`, zeros before the body) with `m` bytes to go. -/
def padC (E : CoPset) (Φ : Byte → IP) (sp o : Addr) (G0 : Vector (BitVec 64) 16) (V : BitVec 128)
    (c : Byte) (m : Nat) : Prop :=
  ∀ (os : OS) (acc : List Byte) (r : Nat) (W : BitVec 128) (f : Regs), sp.toNat % 16 = 8 → m ≤ r → Cfg f →
    f .RIP = 0x408c88#64 → (f .GPR)[4]! = sp - 136 → (f .GPR)[3]! = o → (f .GPR)[12]! = sp - 88 →
    (f .GPR)[15]! = BitVec.ofNat 64 m → (∀ j ∈ [5, 13], (f .GPR)[j]! = G0[j]!) →
    ((f .ZMM)[0]!).extractLsb' 0 128 = V →
    ⊢ codeAt 0x408ae0#64 fieldCode -∗ textCode -∗ slots (sp - 256) 14 -∗ word8 (sp - 144) -∗
      bytesAt (sp - 88) rwPerm (List.replicate 32 c) -∗ bytesAt (sp - 120) rwPerm (bytesOf 16 W) -∗
      osIs os -∗ sinkAt os o acc r -∗
      padKC E Φ sp o G0 V os acc r m c -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 4000000 in
theorem padC_iter {o : Addr} {G0 : Vector (BitVec 64) 16} {V : BitVec 128} {c : Byte} (m : Nat)
    (hm0 : 0 < m) (hm : m < 2 ^ 64) (hnext : 32 < m → padC E Φ sp o G0 V c (m - 32)) :
    padC E Φ sp o G0 V c m := by
  intro os acc r W f hal hr hcfg hrip h4 h3 h12 h15 hS hV
  generalize hG : f .GPR = Gr at *
  iintro #Hc #Ht Hs Hra Hbuf Hsp Hos Hk K
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Hsp writes (bytesOf 16 V)
  all_goals try rw [hV]
  all_goals try rw [h4, show sp - 136 + 16#64 = sp - 120 by bv_omega]
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat]; omega
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp)
  · simpa using writes_store (μ := μ) (a := sp - 120) (n := 16) V
  · exact hdat.store (by simp) (by decide) V
  xstep Hc
  xstep Hc
  xstep Hc
  rw [cmov_min32, h15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at hgpr
  ihave ⟨%w0, H0⟩ := Hra
  rw [ptsN_eq_bytes 8 (sp - 144) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408ca8#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [h4, show sp - 136 - 8 = sp - 144 by bv_omega]
  all_goals try (subst hra1; mside)
  have g : ∀ j, j ≠ 2 → j ≠ 4 → j ≠ 6 → j ≠ 7 → j ≠ 14 → (f .GPR)[j]! = Gr[j]! := by
    intro j j2 j4 j6 j7 j14; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j2.symm,
      vector_set!_getElem!_ne _ _ _ _ j4.symm, vector_set!_getElem!_ne _ _ _ _ j6.symm,
      vector_set!_getElem!_ne _ _ _ _ j7.symm, vector_set!_getElem!_ne _ _ _ _ j14.symm]
  have k4 : (f .GPR)[4]! = sp - 144 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have k2 : (f .GPR)[2]! = BitVec.ofNat 64 (min m 32) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = sp - 88 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h12
  have k7 : (f .GPR)[7]! = o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h3
  have k14 : (f .GPR)[14]! = BitVec.ofNat 64 (min m 32) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave ⟨Hb1, Hb2⟩ := (bytesAt_rep_add (sp - 88) c (min m 32) (32 - min m 32)).1 $$ [Hbuf]
  · rw [show min m 32 + (32 - min m 32) = 32 by omega]; iexact Hbuf
  ihave H0 : bytesQ (sp - 144) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply (fd_out (bs := List.replicate (min m 32) c) (dq := .own 1) (p := rwPerm) hcfg hrip k4 k7
    (by rw [k2, List.length_replicate, BitVec.toNat_ofNat]; omega) rfl
    (by rw [List.length_replicate]; omega)) $$ Ht Hs H0 Hos Hk [Hb1]
  · rw [k6]; iexact Hb1
  iintro %f' %os' %hx %hs Hs Hra Hos Hk Hb1
  ihave Hbuf := (bytesAt_rep_add (sp - 88) c (min m 32) (32 - min m 32)).2 $$ [Hb1 Hb2]
  · isplitl [Hb1]
    · rw [k6]; iexact Hb1
    · iexact Hb2
  rw [show min m 32 + (32 - min m 32) = 32 by omega]
  obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
  clear hcfg hrip
  rename_i hcfg0 hrip0
  have hcfg := hcfg'
  have hrip : f' .RIP = 0x408ca8#64 := by rw [hrip', hra1]
  clear hgpr hzmm
  generalize hG1 : f' .GPR = G1 at *
  have h4'' : G1[4] + 16#64 = sp - 120 := by
    have e : G1[4] = G1[4]! := by simp
    rw [e, h4']; bv_omega
  xstep Hc
  xstep Hc with Hsp (v := leBytes 16 fun j => (bytesOf 16 V).getD j 0)
  all_goals try erw [h4'']
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat]; omega
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.load hfit (n := 16) (off := 0) (by simp)
  · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp)
  rw [leBytes_bytesOf 16 V] at hzmm
  xstep Hc
  have hV' : ((f' .ZMM)[0]!).extractLsb' 0 128 = V := by rw [hzmm]; exact xmm0_lo _ (by decide) V
  have gg : ∀ j ∈ [3, 5, 12, 13], G1[j]! = Gr[j]! := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;>
      (rw [hcs' _ (by decide)]; exact g _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have e15 : G1[15]! = BitVec.ofNat 64 m := by
    rw [hcs' 15 (by decide), g 15 (by decide) (by decide) (by decide) (by decide) (by decide), h15]
  have e14 : G1[14]! = BitVec.ofNat 64 (min m 32) := by rw [hcs' 14 (by decide), k14]
  rw [e15, e14] at hrip hgpr
  have r4 : (G1.set! 15 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[4]! = sp - 136 := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4']; bv_omega
  have r3 : (G1.set! 15 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[3]! = o := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gg 3 (by decide), h3]
  have r12 : (G1.set! 15 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[12]! = sp - 88 := by
    simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gg 12 (by decide), h12]
  have rS : ∀ j ∈ [5, 13], (G1.set! 15 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[j]! = G0[j]! := by
    intro j hj
    have hj' := hj
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj'
    rw [vector_set!_getElem!_ne _ _ _ _ (by omega), gg j (by rcases hj' with rfl | rfl <;> decide)]
    exact hS j hj
  have r15 : (G1.set! 15 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)))[15]! =
      BitVec.ofNat 64 (m - min m 32) := by
    simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  generalize G1.set! 15 (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)) = G2 at hgpr r4 r3 r12 rS r15
  by_cases hlt : 32 < m
  · have hn : min m 32 = 32 := by omega
    rw [if_pos ((ofBool_sub_eq_zero hm (by omega)).2 (by omega))] at hrip
    rw [hn] at r15
    ihave Hk : sinkAt os' o (acc ++ List.replicate 32 c) (r - 32) $$ [Hk]
    · rw [List.length_replicate, hn]; iexact Hk
    iapply (hnext hlt os' (acc ++ List.replicate 32 c) (r - 32) V f' hal (by omega) hcfg hrip
      (by rw [hgpr, r4]) (by rw [hgpr, r3]) (by rw [hgpr, r12]) (by rw [hgpr, r15])
      (by rw [hgpr]; exact rS) hV') $$ Hc Ht Hs Hra Hbuf Hsp Hos Hk
    iintro %f2 %os2 %W2 %⟨c1, c2, c3, c4, c5, c6, c7, hs2⟩ Hs Hra Hbuf Hsp Hos Hk
    iapply K $$ %f2 %os2 %W2 %⟨c1, c2, c3, c4, c5, c6, c7, hs.trans hs2⟩ Hs Hra Hbuf Hsp Hos [Hk]
    rw [List.append_assoc, List.replicate_append_replicate, show 32 + (m - 32) = m by omega,
      show r - 32 - (m - 32) = r - m by omega]
    iexact Hk
  · have hn : min m 32 = m := by omega
    rw [hn, if_neg (fun h => absurd ((ofBool_sub_eq_zero hm hm).1 h) (by omega))] at hrip
    xstep Hc
    have hV'' : ((f' .ZMM)[0]!).extractLsb' 0 128 = V := by rw [hzmm]; exact xmm0_lo _ (by decide) V
    iapply K $$ %f' %os' %V %⟨hcfg, hrip, by rw [hgpr, r4], by rw [hgpr, r3], by rw [hgpr, r12],
      by rw [hgpr]; exact rS, hV'', hs⟩ Hs Hra Hbuf Hsp Hos [Hk]
    rw [List.length_replicate, hn]; iexact Hk

theorem padC_all {o : Addr} {G0 : Vector (BitVec 64) 16} {V : BitVec 128} {c : Byte} :
    ∀ k m, 0 < m → m ≤ 32 * k → m < 2 ^ 64 → padC E Φ sp o G0 V c m := by
  intro k
  induction k with
  | zero => intro m h0 h; omega
  | succ k ih =>
    intro m h0 h hm
    exact padC_iter m h0 hm fun hlt => ih (m - 32) (by omega) (by omega) (by omega)

end fd

/-- `field`'s spilled registers and unused slots between its prologue and epilogue (RSP `sp - 136`). -/
abbrev fdFr (sp : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(word8 (sp - 136) ∗ ptsN (sp - 128) (.own 1) rwPerm 8 Gr[6]! ∗ ptsN (sp - 104) (.own 1) rwPerm 8 Gr[1]! ∗
    ptsN (sp - 96) (.own 1) rwPerm 8 Gr[9]! ∗ word8 (sp - 56) ∗
    ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! ∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! ∗
    ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! ∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! ∗
    ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! ∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]!)

/-- The caller's resources that `field` hands back. -/
abbrev fdU (sp : Addr) (Gr : Vector (BitVec 64) 16) (left zero : BitVec 32) (width : BitVec 64)
    (dqp : DFrac) (pp : Perm) (pre : List Byte) (dqb : DFrac) (pb : Perm) (body : List Byte)
    (dqn : DFrac) (pn : Perm) : IP :=
  iprop(specAt Gr[6]! left zero width ∗ bytesQ Gr[2]! dqp pp pre ∗ bytesQ Gr[9]! dqb pb body ∗
    ptsN (sp + 8) dqn pn 8 (BitVec.ofNat 64 body.length))

/-- `field`'s return continuation. -/
abbrev fdK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (os : OS) (acc : List Byte) (r : Nat) (left zero : BitVec 32)
    (width : BitVec 64) (dqp : DFrac) (pp : Perm) (pre : List Byte) (zeros : Nat) (dqb : DFrac) (pb : Perm)
    (body : List Byte) (dqn : DFrac) (pn : Perm) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(∃ os', ⌜SameFds os os'⌝ ∗
    slots (sp - 256) 32 ∗ osIs os' ∗
    sinkAt os' Gr[7]! (acc ++ fieldOut left zero width pre zeros body)
      (r - (fieldOut left zero width pre zeros body).length) ∗
    specAt Gr[6]! left zero width ∗ bytesQ Gr[2]! dqp pp pre ∗
    bytesQ Gr[9]! dqb pb body ∗ ptsN (sp + 8) dqn pn 8 (BitVec.ofNat 64 body.length)))

theorem fd_close {sp : Addr} {Gr : Vector (BitVec 64) 16} :
    fdFr sp Gr ∗ slots (sp - 256) 14 ∗ word8 (sp - 144) ∗ slots (sp - 120) 2 ∗ slots (sp - 88) 4 ⊢
      slots (sp - 256) 32 := by
  iintro ⟨⟨H136, H128, H104, H96, H56, Hp3, Hp5, Hp12, Hp13, Hp14, Hp15⟩, Hs, H144, H120, Hbuf⟩
  ihave H144 := slots_of_word $$ H144
  ihave H136 := slots_of_word $$ H136
  ihave H128 := slots_of_ptsN $$ H128
  ihave H104 := slots_of_ptsN $$ H104
  ihave H96 := slots_of_ptsN $$ H96
  ihave H56 := slots_of_word $$ H56
  ihave Hp3 := slots_of_ptsN $$ Hp3
  ihave Hp5 := slots_of_ptsN $$ Hp5
  ihave Hp12 := slots_of_ptsN $$ Hp12
  ihave Hp13 := slots_of_ptsN $$ Hp13
  ihave Hp14 := slots_of_ptsN $$ Hp14
  ihave Hp15 := slots_of_ptsN $$ Hp15
  ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs H144
  ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs H136
  ihave Hs := slots_cat 16 1 (by bv_omega) $$ Hs H128
  ihave Hs := slots_cat 17 2 (by bv_omega) $$ Hs H120
  ihave Hs := slots_cat 19 1 (by bv_omega) $$ Hs H104
  ihave Hs := slots_cat 20 1 (by bv_omega) $$ Hs H96
  ihave Hs := slots_cat 21 4 (by bv_omega) $$ Hs Hbuf
  ihave Hs := slots_cat 25 1 (by bv_omega) $$ Hs H56
  ihave Hs := slots_cat 26 1 (by bv_omega) $$ Hs Hp3
  ihave Hs := slots_cat 27 1 (by bv_omega) $$ Hs Hp5
  ihave Hs := slots_cat 28 1 (by bv_omega) $$ Hs Hp12
  ihave Hs := slots_cat 29 1 (by bv_omega) $$ Hs Hp13
  ihave Hs := slots_cat 30 1 (by bv_omega) $$ Hs Hp14
  ihave Hs := slots_cat 31 1 (by bv_omega) $$ Hs Hp15
  iexact Hs

/-- 16 spaces. -/
def spc16 : BitVec 128 := 0x20202020202020202020202020202020#128
/-- 16 `'0'`s. -/
def zer16 : BitVec 128 := 0x30303030303030303030303030303030#128

theorem spc16_bytes : bytesOf 16 spc16 = List.replicate 16 32 := by decide
theorem zer16_bytes : bytesOf 16 zer16 = List.replicate 16 48 := by decide
theorem spc16_le : (leBytes 16 fun j => (List.replicate 16 (32 : Byte)).getD j 0) = spc16 := by decide
theorem zer16_le : (leBytes 16 fun j => (List.replicate 16 (48 : Byte)).getD j 0) = zer16 := by decide

theorem fd_anyBytes_open (a : Addr) (n : Nat) :
    anyBytes a n ⊢ ∃ bs : List Byte, ⌜bs.length = n⌝ ∗ bytesAt a rwPerm bs := by
  unfold anyBytes; exact .rfl

set_option maxHeartbeats 4000000 in
/-- `movaps %xmm0, 0x30(%rsp); movaps %xmm0, 0x40(%rsp)`: fill `field`'s pad buffer. -/
theorem fd_fill {E : CoPset} {Φ : Byte → IP} {sp : Addr} {V : BitVec 128} {c : Byte}
    (hV : bytesOf 16 V = List.replicate 16 c) {pc : Addr}
    (hpc : pc = 0x408b5a#64 ∨ pc = 0x408be2#64 ∨ pc = 0x408c1f#64 ∨ pc = 0x408c67#64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 136) (hal : sp.toNat % 16 = 8)
    (hx : ((f .ZMM)[0]!).extractLsb' 0 128 = V) :
    ⊢ codeAt 0x408ae0#64 fieldCode -∗ slots (sp - 88) 4 -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = pc + 10 ∧ f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM⌝ -∗
        bytesAt (sp - 88) rwPerm (List.replicate 32 c) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs K
  ihave ⟨H1, H2⟩ := (slots_split (b := sp - 72) 2 2 (by bv_omega)).1 $$ Hs
  ihave H1 := slots_any 2 _ $$ H1
  ihave H2 := slots_any 2 _ $$ H2
  ihave ⟨%b1, %hb1, H1⟩ := fd_anyBytes_open _ _ $$ H1
  ihave ⟨%b2, %hb2, H2⟩ := fd_anyBytes_open _ _ $$ H2
  generalize hZ : f .ZMM = Z at *
  generalize hG : f .GPR = G0 at *
  rcases hpc with rfl | rfl | rfl | rfl
  all_goals
    xstep Hc with H1 writes (bytesOf 16 V)
    all_goals try rw [hx]
    all_goals try rw [h4, show sp - 136 + 48#64 = sp - 88 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]; omega
    · simpa using (huser 0 (by simp [hb1])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb1])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb1])
    · simpa [hb1] using writes_store (μ := μ) (a := sp - 88) (n := 16) V
    · exact hdat.store hb1 (by decide) V
    · simp [hb1]
    xstep Hc with H2 writes (bytesOf 16 V)
    all_goals try rw [hx]
    all_goals try rw [h4, show sp - 136 + 64#64 = sp - 72 by bv_omega]
    · apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]; omega
    · simpa using (huser 0 (by simp [hb2])).canonical
    · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hb2])
    · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hb2])
    · simpa [hb2] using writes_store (μ := μ) (a := sp - 72) (n := 16) V
    · exact hdat.store hb2 (by decide) V
    · simp [hb2]
    rw [hV]
    ihave Hb := (bytesAt_rep_add (sp - 88) c 16 16).2 $$ [H1 H2]
    · isplitl [H1]; · iexact H1
      rw [show sp - 88 + BitVec.ofNat 64 16 = sp - 72 by bv_omega]; iexact H2
    iapply K $$ %f %⟨hcfg, by rw [hrip]; rfl, by rw [hgpr], by rw [hzmm]⟩ Hb

section fdm
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {Gr : Vector (BitVec 64) 16}
  {os : OS} {acc : List Byte} {r : Nat} {left zero : BitVec 32} {width : BitVec 64}
  {dqp : DFrac} {pp : Perm} {pre : List Byte} {zeros : Nat} {dqb : DFrac} {pb : Perm} {body : List Byte}
  {dqn : DFrac} {pn : Perm}

set_option maxHeartbeats 4000000 in
/-- `field`'s epilogue (at `0x408bb0` and `0x408c58`). -/
theorem fd_epi (hpr' : pm'.r = true) {os1 : OS} (hs : SameFds os os1) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x408bb0#64 ∨ f .RIP = 0x408c58#64) (h4 : (f .GPR)[4]! = sp - 136) :
    ⊢ codeAt 0x408ae0#64 fieldCode -∗ fdFr sp Gr -∗ slots (sp - 256) 14 -∗ word8 (sp - 144) -∗
      slots (sp - 120) 2 -∗ slots (sp - 88) 4 -∗ osIs os1 -∗
      sinkAt os1 Gr[7]! (acc ++ fieldOut left zero width pre zeros body)
        (r - (fieldOut left zero width pre zeros body).length) -∗
      fdU sp Gr left zero width dqp pp pre dqb pb body dqn pn -∗ bytesQ sp dq' pm' (qword ra) -∗
      fdK E Φ sp ra dq' pm' Gr os acc r left zero width dqp pp pre zeros dqb pb body dqn pn -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc ⟨H136, H128, H104, H96, H56, Hp3, Hp5, Hp12, Hp13, Hp14, Hp15⟩ Hs Hra H120 Hbuf Hos Hk HU Hr K
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!, ptsN_eq_bytes 8 (sp - 40) Gr[5]!, ptsN_eq_bytes 8 (sp - 32) Gr[12]!,
    ptsN_eq_bytes 8 (sp - 24) Gr[13]!, ptsN_eq_bytes 8 (sp - 16) Gr[14]!, ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
  rcases hrip with hrip | hrip
  all_goals
    xstep Hc
    xstep Hc with Hp3 (v := Gr[3]!)
    all_goals try (rw [h4, show (sp - 136 + 88#64 : BitVec 64) = sp - 48 by bv_omega])
    all_goals try mside
    xstep Hc with Hp5 (v := Gr[5]!)
    all_goals try (rw [h4, show (sp - 136 + 88#64 + 8 : BitVec 64) = sp - 40 by bv_omega])
    all_goals try mside
    xstep Hc with Hp12 (v := Gr[12]!)
    all_goals try (rw [h4, show (sp - 136 + 88#64 + 8 + 8 : BitVec 64) = sp - 32 by bv_omega])
    all_goals try mside
    xstep Hc with Hp13 (v := Gr[13]!)
    all_goals try (rw [h4, show (sp - 136 + 88#64 + 8 + 8 + 8 : BitVec 64) = sp - 24 by bv_omega])
    all_goals try mside
    xstep Hc with Hp14 (v := Gr[14]!)
    all_goals try (rw [h4, show (sp - 136 + 88#64 + 8 + 8 + 8 + 8 : BitVec 64) = sp - 16 by bv_omega])
    all_goals try mside
    xstep Hc with Hp15 (v := Gr[15]!)
    all_goals try (rw [h4, show (sp - 136 + 88#64 + 8 + 8 + 8 + 8 + 8 : BitVec 64) = sp - 8 by bv_omega])
    all_goals try mside
    xstep Hc with Hr (v := ra)
    all_goals try (rw [h4, show (sp - 136 + 88#64 + 8 + 8 + 8 + 8 + 8 + 8 : BitVec 64) = sp by bv_omega])
    all_goals try exact hdat.load8 hfit
    all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
    ihave Hp3 := ptsN_of_bytes $$ Hp3
    ihave Hp5 := ptsN_of_bytes $$ Hp5
    ihave Hp12 := ptsN_of_bytes $$ Hp12
    ihave Hp13 := ptsN_of_bytes $$ Hp13
    ihave Hp14 := ptsN_of_bytes $$ Hp14
    ihave Hp15 := ptsN_of_bytes $$ Hp15
    ihave Hs := fd_close (sp := sp) (Gr := Gr) $$ [H136 H128 H104 H96 H56 Hp3 Hp5 Hp12 Hp13 Hp14 Hp15 Hs Hra H120 Hbuf]
    · isplitl [H136 H128 H104 H96 H56 Hp3 Hp5 Hp12 Hp13 Hp14 Hp15]
      · unfold fdFr; iframe
      iframe
    have hx : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, fun i hi => ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [h4]; bv_omega
      · rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    iapply K $$ %f %hx [Hs Hos Hk HU] Hr
    iexists os1
    isplitr; · ipureintro; exact hs
    iframe

end fdm

end SafeJIT.X86.Sep
