/-
`fmt_e`: calls of `out` and the four padding loops.
-/
import SafeJIT.X86.Sep.FmtEBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.out_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.field_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.stdio_write_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_set_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_shl_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_mulpow_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.bn_divsmall_spec.Stmt]

/-- The callee area of `fmt_e` around a call of `out`. -/
theorem e_slots_out (P : EP) :
    slots (P.S - 280) 35 ⊢ slots (P.S - 280) 20 ∗ slots (P.S - 120) 14 ∗ word8 (P.S - 8) := by
  iintro Hs
  ihave ⟨Hs, H1⟩ := (slots_split (b := P.S - 8) 34 1 (by bvo)).1 $$ Hs
  ihave ⟨Hs, H2⟩ := (slots_split (b := P.S - 120) 20 14 (by bvo)).1 $$ Hs
  ihave H1 := slots1_word _ $$ H1
  iframe

/-- A call of `out` from `fmt_e`'s body (RSP `S - 8` after the call). -/
theorem e_out {P : EP} {os : OS} {acc : List Byte} {r : Nat} {dq : DFrac} {p : Perm}
    {bs : List Byte} {ra1 : Addr} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x408a60#64)
    (h4 : (f .GPR)[4]! = P.S - 8) (h7 : (f .GPR)[7]! = P.o) (hlen : bs.length = (f .GPR)[2]!.toNat)
    (hpr : p.r = true) (hr : bs.length ≤ r) :
    ⊢ textCode -∗ slots (P.S - 280) 20 -∗ slots (P.S - 120) 14 -∗ bytesQ (P.S - 8) (.own 1) rwPerm (qword ra1) -∗
      osIs os -∗ sinkAt os P.o acc r -∗ bytesQ (f .GPR)[6]! dq p bs -∗
      (∀ f' os', ⌜XRet (f .GPR) (P.S - 8) ra1 f'⌝ -∗ ⌜SameFds os os'⌝ -∗
        slots (P.S - 280) 35 -∗ osIs os' -∗ sinkAt os' P.o (acc ++ bs) (r - bs.length) -∗
        bytesQ (f .GPR)[6]! dq p bs -∗ WP (AExpr.run f') @ Stuckness.NotStuck; P.E {{ P.Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro Ht Hs0 Hs Hra Hos Hk Hb K
  have M := out_spec (E := P.E) (Φ := P.Φ) (os := os) (acc := acc) (dq := dq) (p := p) (bs := bs) (r := r)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hlen hpr hr
  rw [h4, h7, show P.S - 8 - 112 = P.S - 120 by bvo] at M
  iapply M $$ Ht Hs Hos Hk Hb Hra
  iintro %f' %hx ⟨%os', %hs, Hs, Hos, Hk, Hb⟩ Hra
  ihave Hra : slots (P.S - 8) 1 $$ [Hra]
  · iapply slots_of_ptsN (w := ra1); rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
  ihave Hs := slots_cat 20 14 (by bvo) $$ Hs0 Hs
  ihave Hs := slots_cat 34 1 (by bvo) $$ Hs Hra
  iapply K $$ %f' %os' %hx %hs Hs Hos Hk Hb

/-- The continuation of one of `fmt_e`'s padding loops exiting to `X`, emitting `m` copies of `c`. -/
abbrev epK (P : EP) (X : Addr) (Ks : List Nat) (G0 : Vector (BitVec 64) 16) (os : OS) (acc : List Byte)
    (r m : Nat) (c : Byte) : IP :=
  iprop(∀ f' os', ⌜Cfg f' ∧ f' .RIP = X ∧ (f' .GPR)[4]! = P.S ∧ (f' .GPR)[15]! = P.o ∧
      (f' .GPR)[3]! = P.S + 64 ∧ (∀ j ∈ Ks, (f' .GPR)[j]! = G0[j]!) ∧ SameFds os os'⌝ -∗
    slots (P.S - 280) 35 -∗ word8 (P.S + 8) -∗ word8 (P.S + 16) -∗
    bytesAt (P.S + 64) rwPerm (List.replicate 32 c) -∗ osIs os' -∗ sinkAt os' P.o (acc ++ List.replicate m c) (r - m) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; P.E {{ P.Φ }})

/-- The pad loops at `0x409368` and `0x409440` (count in RCX, spilled around the call). -/
def epadA (P : EP) (G0 : Vector (BitVec 64) 16) (c : Byte) (pc X : Addr) (m : Nat) : Prop :=
  ∀ (os : OS) (acc : List Byte) (r : Nat) (f : Regs), m ≤ r → Cfg f → f .RIP = pc →
    (f .GPR)[4]! = P.S → (f .GPR)[15]! = P.o → (f .GPR)[3]! = P.S + 64 →
    (f .GPR)[1]! = BitVec.ofNat 64 m → (∀ j ∈ [5, 12, 13, 14], (f .GPR)[j]! = G0[j]!) →
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ slots (P.S - 280) 35 -∗ word8 (P.S + 8) -∗ word8 (P.S + 16) -∗
      bytesAt (P.S + 64) rwPerm (List.replicate 32 c) -∗ osIs os -∗ sinkAt os P.o acc r -∗
      epK P X [5, 12, 13, 14] G0 os acc r m c -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
theorem epadA_iter {P : EP} {G0 : Vector (BitVec 64) 16} {c : Byte} {pc X : Addr}
    (hpc : (pc, X) = (0x409368#64, 0x409062#64) ∨ (pc, X) = (0x409440#64, 0x409087#64))
    (m : Nat) (hm0 : 0 < m) (hm : m < 2 ^ 64) (hnext : 32 < m → epadA P G0 c pc X (m - 32)) :
    epadA P G0 c pc X m := by
  intro os acc r f hr hcfg hrip h4 h15 h3 h1 hS
  generalize hG : f .GPR = Gr at *
  iintro #Hc #Ht Hs ⟨%w8, H8⟩ ⟨%w16, H16⟩ Hbuf Hos Hk K
  rw [ptsN_eq_bytes 8 (P.S + 8) w8, ptsN_eq_bytes 8 (P.S + 16) w16]
  ihave ⟨Hs0, Hs, ⟨%w0, H0⟩⟩ := e_slots_out P $$ Hs
  rw [ptsN_eq_bytes 8 (P.S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = pc + 36 := ⟨_, rfl⟩
  rcases hpc with hpc | hpc <;> simp only [Prod.mk.injEq] at hpc <;> obtain ⟨rfl, rfl⟩ := hpc
  all_goals
    simp only [BitVec.reduceAdd] at hra1
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc with H16 writes (bytesOf 8 (BitVec.ofNat 64 m))
    all_goals try rw [h4]
    all_goals try rw [h1]
    all_goals try mside
    xstep Hc
    xstep Hc
    rw [h1, cmov_min32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at hgpr
    xstep Hc
    xstep Hc with H8 writes (bytesOf 8 (BitVec.ofNat 64 (min m 32)))
    all_goals try rw [h4]
    all_goals try (pfxreg; done)
    all_goals try mside
    xstep Hc with H0 writes (bytesOf 8 ra1)
    all_goals try rw [h4]
    all_goals try (subst hra1; mside)
    have k4 : (f .GPR)[4]! = P.S - 8 := by pfxreg; rw [h4]
    have k2 : (f .GPR)[2]! = BitVec.ofNat 64 (min m 32) := by pfxreg
    have k6 : (f .GPR)[6]! = P.S + 64 := by pfxreg; exact h3
    have k7 : (f .GPR)[7]! = P.o := by pfxreg; exact h15
    have kS : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[j]! = Gr[j]! := by
      intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> pfxreg
    ihave ⟨Hb1, Hb2⟩ := (bytesAt_rep_add (P.S + 64) c (min m 32) (32 - min m 32)).1 $$ [Hbuf]
    · rw [show min m 32 + (32 - min m 32) = 32 by omega]; iexact Hbuf
    ihave H0 : bytesQ (P.S - 8) (.own 1) rwPerm (qword ra1) $$ [H0]
    · rw [← bytesOf_qword]; iexact H0
    iapply (e_out (P := P) (bs := List.replicate (min m 32) c) (dq := .own 1) (p := rwPerm) hcfg hrip k4 k7
      (by rw [k2, List.length_replicate, BitVec.toNat_ofNat]; omega) rfl
      (by rw [List.length_replicate]; omega)) $$ Ht Hs0 Hs H0 Hos Hk [Hb1]
    · rw [k6]; iexact Hb1
    iintro %f' %os' %hx %hs Hs Hos Hk Hb1
    ihave Hbuf := (bytesAt_rep_add (P.S + 64) c (min m 32) (32 - min m 32)).2 $$ [Hb1 Hb2]
    · isplitl [Hb1]
      · rw [k6]; iexact Hb1
      · iexact Hb2
    rw [show min m 32 + (32 - min m 32) = 32 by omega]
    obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
    clear hcfg hrip
    rename_i hcfg0 hrip0
    have hcfg := hcfg'
    have hrip : f' .RIP = ra1 := hrip'
    rw [hra1] at hrip
    clear hgpr hzmm
    generalize hG1 : f' .GPR = G1 at *
    have gg : ∀ j ∈ [3, 5, 12, 13, 14, 15], G1[j]! = Gr[j]! := by
      intro j hj
      have hj' : j ∈ calleeSaved := by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hcs' j hj', kS j hj]
    have e4 : G1[4]! = P.S := by rw [h4']; bvo
    xstep Hc with H8 (v := BitVec.ofNat 64 (min m 32))
    all_goals try rw [e4]
    all_goals try mside
    xstep Hc with H16 (v := BitVec.ofNat 64 m)
    all_goals try rw [e4]
    all_goals try mside
    xstep Hc
    xstep Hc
    generalize hG2 : (G1.set! 0 (BitVec.ofNat 64 (min m 32))).set! 1
      (BitVec.ofNat 64 m - BitVec.ofNat 64 (min m 32)) = G2 at hgpr
    have r4 : G2[4]! = P.S := by
      rw [← hG2]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact e4
    have r15 : G2[15]! = P.o := by
      rw [← hG2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gg 15 (by decide), h15]
    have r3 : G2[3]! = P.S + 64 := by
      rw [← hG2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gg 3 (by decide), h3]
    have rS : ∀ j ∈ [5, 12, 13, 14], G2[j]! = G0[j]! := by
      intro j hj; have hj' := hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj'
      rw [← hG2]
      rcases hj' with rfl | rfl | rfl | rfl <;>
        (simp (disch := decide) only [vector_set!_getElem!_ne]; rw [gg _ (by decide)]; exact hS _ (by decide))
    have r1 : G2[1]! = BitVec.ofNat 64 (m - min m 32) := by
      rw [← hG2]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp; omega
    ihave H8 : word8 (P.S + 8) $$ [H8]
    · iexists _; rw [ptsN_eq_bytes]; iexact H8
    ihave H16 : word8 (P.S + 16) $$ [H16]
    · iexists _; rw [ptsN_eq_bytes]; iexact H16
    by_cases hlt : 32 < m
    · have hn : min m 32 = 32 := by omega
      rw [if_pos ((ofBool_sub_eq_zero hm (by omega)).2 (by omega))] at hrip
      rw [hn] at r1
      ihave Hk : sinkAt os' P.o (acc ++ List.replicate 32 c) (r - 32) $$ [Hk]
      · rw [List.length_replicate, hn]; iexact Hk
      iapply (hnext hlt os' (acc ++ List.replicate 32 c) (r - 32) f' (by omega) hcfg hrip
        (by rw [hgpr, r4]) (by rw [hgpr, r15]) (by rw [hgpr, r3]) (by rw [hgpr, r1])
        (by rw [hgpr]; exact rS)) $$ Hc Ht Hs H8 H16 Hbuf Hos Hk
      iintro %f2 %os2 %⟨c1, c2, c3, c4, c5, c6, hs2⟩ Hs H8 H16 Hbuf Hos Hk
      iapply K $$ %f2 %os2 %⟨c1, c2, c3, c4, c5, c6, hs.trans hs2⟩ Hs H8 H16 Hbuf Hos [Hk]
      rw [List.append_assoc, List.replicate_append_replicate, show 32 + (m - 32) = m by omega,
        show r - 32 - (m - 32) = r - m by omega]
      iexact Hk
    · have hn : min m 32 = m := by omega
      rw [hn, if_neg (fun h => absurd ((ofBool_sub_eq_zero hm hm).1 h) (by omega))] at hrip
      xstep Hc
      iapply K $$ %f' %os' %⟨hcfg, hrip, by rw [hgpr, r4], by rw [hgpr, r15], by rw [hgpr, r3],
        by rw [hgpr]; exact rS, hs⟩ Hs H8 H16 Hbuf Hos [Hk]
      rw [List.length_replicate, hn]; iexact Hk

theorem epadA_all {P : EP} {G0 : Vector (BitVec 64) 16} {c : Byte} {pc X : Addr}
    (hpc : (pc, X) = (0x409368#64, 0x409062#64) ∨ (pc, X) = (0x409440#64, 0x409087#64)) :
    ∀ k m, 0 < m → m ≤ 32 * k → m < 2 ^ 64 → epadA P G0 c pc X m := by
  intro k
  induction k with
  | zero => intro m h0 h; omega
  | succ k ih =>
    intro m h0 h hm
    exact epadA_iter hpc m h0 hm fun hlt => ih (m - 32) (by omega) (by omega) (by omega)

set_option hygiene false in
/-- Register facts after `epadB_iter`'s call. -/
macro "gfin" : tactic => `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
  vector_set!_getElem!_self, gC, h4', h1, h3, h15]; first | done | bvo | exact hS _ (by decide) |
  (apply BitVec.eq_of_toNat_eq; simp; omega)))

/-- The pad loops at `0x409318` (count R12, chunk R13) and `0x4093e0` (count RBP, chunk R12). -/
def epadB (P : EP) (G0 : Vector (BitVec 64) 16) (c : Byte) (pc X : Addr) (cr : Nat) (Ks : List Nat) (m : Nat) :
    Prop :=
  ∀ (os : OS) (acc : List Byte) (r : Nat) (f : Regs), m ≤ r → Cfg f → f .RIP = pc →
    (f .GPR)[4]! = P.S → (f .GPR)[15]! = P.o → (f .GPR)[3]! = P.S + 64 →
    (f .GPR)[cr]! = BitVec.ofNat 64 m → (∀ j ∈ Ks, (f .GPR)[j]! = G0[j]!) →
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ slots (P.S - 280) 35 -∗ word8 (P.S + 8) -∗ word8 (P.S + 16) -∗
      bytesAt (P.S + 64) rwPerm (List.replicate 32 c) -∗ osIs os -∗ sinkAt os P.o acc r -∗
      epK P X Ks G0 os acc r m c -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

set_option maxHeartbeats 8000000 in
theorem epadB_iter {P : EP} {G0 : Vector (BitVec 64) 16} {c : Byte} {pc X : Addr} {cr kr : Nat} {Ks : List Nat}
    (hpc : (pc, X, cr, kr, Ks) = (0x409318#64, 0x4090c0#64, 12, 13, [5, 14]) ∨
      (pc, X, cr, kr, Ks) = (0x4093e0#64, 0x4090dd#64, 5, 12, [13, 14]))
    (m : Nat) (hm0 : 0 < m) (hm : m < 2 ^ 64) (hnext : 32 < m → epadB P G0 c pc X cr Ks (m - 32)) :
    epadB P G0 c pc X cr Ks m := by
  intro os acc r f hr hcfg hrip h4 h15 h3 h1 hS
  generalize hG : f .GPR = Gr at *
  iintro #Hc #Ht Hs H8 H16 Hbuf Hos Hk K
  ihave ⟨Hs0, Hs, ⟨%w0, H0⟩⟩ := e_slots_out P $$ Hs
  rw [ptsN_eq_bytes 8 (P.S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = pc + 27 := ⟨_, rfl⟩
  rcases hpc with hpc | hpc <;> simp only [Prod.mk.injEq] at hpc <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpc
  all_goals
    simp only [BitVec.reduceAdd] at hra1
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    rw [h1, cmov_min32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at hgpr
    xstep Hc
    xstep Hc with H0 writes (bytesOf 8 ra1)
    all_goals try rw [h4]
    all_goals try (subst hra1; mside)
    have k4 : (f .GPR)[4]! = P.S - 8 := by pfxreg; rw [h4]
    have k2 : (f .GPR)[2]! = BitVec.ofNat 64 (min m 32) := by pfxreg
    have k6 : (f .GPR)[6]! = P.S + 64 := by pfxreg; exact h3
    have k7 : (f .GPR)[7]! = P.o := by pfxreg; exact h15
    ihave ⟨Hb1, Hb2⟩ := (bytesAt_rep_add (P.S + 64) c (min m 32) (32 - min m 32)).1 $$ [Hbuf]
    · rw [show min m 32 + (32 - min m 32) = 32 by omega]; iexact Hbuf
    ihave H0 : bytesQ (P.S - 8) (.own 1) rwPerm (qword ra1) $$ [H0]
    · rw [← bytesOf_qword]; iexact H0
    iapply (e_out (P := P) (bs := List.replicate (min m 32) c) (dq := .own 1) (p := rwPerm) hcfg hrip k4 k7
      (by rw [k2, List.length_replicate, BitVec.toNat_ofNat]; omega) rfl
      (by rw [List.length_replicate]; omega)) $$ Ht Hs0 Hs H0 Hos Hk [Hb1]
    · rw [k6]; iexact Hb1
    iintro %f' %os' %hx %hs Hs Hos Hk Hb1
    ihave Hbuf := (bytesAt_rep_add (P.S + 64) c (min m 32) (32 - min m 32)).2 $$ [Hb1 Hb2]
    · isplitl [Hb1]
      · rw [k6]; iexact Hb1
      · iexact Hb2
    rw [show min m 32 + (32 - min m 32) = 32 by omega]
    obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
    clear hcfg hrip
    rename_i hcfg0 hrip0
    have hcfg := hcfg'
    have hrip : f' .RIP = ra1 := hrip'
    rw [hra1] at hrip
    have gC : ∀ j ∈ calleeSaved, (f' .GPR)[j]! = (f .GPR)[j]! := hcs'
    rw [hgpr] at gC
    clear hzmm hgpr hcs'
    xstep Hc
    xstep Hc
    simp (disch := decide) only [gC, vector_set!_getElem!_ne, vector_set!_getElem!_self, h1] at hrip
    by_cases hlt : 32 < m
    · have hn : min m 32 = 32 := by omega
      rw [if_pos ((ofBool_sub_eq_zero hm (by omega)).2 (by omega))] at hrip
      ihave Hk : sinkAt os' P.o (acc ++ List.replicate 32 c) (r - 32) $$ [Hk]
      · rw [List.length_replicate, hn]; iexact Hk
      iapply (hnext hlt os' (acc ++ List.replicate 32 c) (r - 32) f' (by omega) hcfg hrip
        (by gfin) (by gfin) (by gfin) (by gfin)
        (by intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
            rcases hj with rfl | rfl <;> gfin)) $$ Hc Ht Hs H8 H16 Hbuf Hos Hk
      iintro %f2 %os2 %⟨c1, c2, c3, c4, c5, c6, hs2⟩ Hs H8 H16 Hbuf Hos Hk
      iapply K $$ %f2 %os2 %⟨c1, c2, c3, c4, c5, c6, hs.trans hs2⟩ Hs H8 H16 Hbuf Hos [Hk]
      rw [List.append_assoc, List.replicate_append_replicate, show 32 + (m - 32) = m by omega,
        show r - 32 - (m - 32) = r - m by omega]
      iexact Hk
    · have hn : min m 32 = m := by omega
      rw [hn, if_neg (fun h => absurd ((ofBool_sub_eq_zero hm hm).1 h) (by omega))] at hrip
      xstep Hc
      iapply K $$ %f' %os' %⟨hcfg, hrip, by gfin, by gfin, by gfin,
        by intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
           rcases hj with rfl | rfl <;> gfin, hs⟩ Hs H8 H16 Hbuf Hos [Hk]
      rw [List.length_replicate, hn]; iexact Hk

theorem epadB_all {P : EP} {G0 : Vector (BitVec 64) 16} {c : Byte} {pc X : Addr} {cr kr : Nat} {Ks : List Nat}
    (hpc : (pc, X, cr, kr, Ks) = (0x409318#64, 0x4090c0#64, 12, 13, [5, 14]) ∨
      (pc, X, cr, kr, Ks) = (0x4093e0#64, 0x4090dd#64, 5, 12, [13, 14])) :
    ∀ k m, 0 < m → m ≤ 32 * k → m < 2 ^ 64 → epadB P G0 c pc X cr Ks m := by
  intro k
  induction k with
  | zero => intro m h0 h; omega
  | succ k ih =>
    intro m h0 h hm
    exact epadB_iter hpc m h0 hm fun hlt => ih (m - 32) (by omega) (by omega) (by omega)
