/-
`fmt_e`: the fraction digits loop (`0x409270`).
-/
import SafeJIT.X86.Sep.FmtEOut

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

/-- A call of `__stdio_write` from `fmt_e`'s body (RSP `S - 8` after the call). -/
theorem e_write {P : EP} {os : OS} {fd u af : BitVec 32} {pos : Nat} {dq : DFrac} {p : Perm}
    {bs : List Byte} {ra1 fp : Addr} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40a450#64)
    (h4 : (f .GPR)[4]! = P.S - 8) (h7 : (f .GPR)[7]! = fp) (hout : OutFd os fd)
    (hlen : bs.length = (f .GPR)[2]!.toNat) (hpr : p.r = true) :
    ⊢ textCode -∗ slots (P.S - 280) 34 -∗ bytesQ (P.S - 8) (.own 1) rwPerm (qword ra1) -∗
      osIs os -∗ fileAt fp fd u af pos -∗ bytesQ (f .GPR)[6]! dq p bs -∗
      (∀ f' os' pos', ⌜XRet (f .GPR) (P.S - 8) ra1 f' ∧ SameFds os os'⌝ -∗
        slots (P.S - 280) 35 -∗ osIs os' -∗ fileAt fp fd u af pos' -∗
        bytesQ (f .GPR)[6]! dq p bs -∗ WP (AExpr.run f') @ Stuckness.NotStuck; P.E {{ P.Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro Ht Hs Hra Hos HF Hb K
  ihave ⟨Hs0, Hs⟩ := (slots_split (b := P.S - 88) 24 10 (by bvo)).1 $$ Hs
  have M := stdio_write_spec (E := P.E) (Φ := P.Φ) (os := os) (fd := fd) (u := u) (af := af) (pos := pos)
    (dq := dq) (p := p) (bs := bs) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hout hlen hpr
  rw [h4, h7, show P.S - 8 - 80 = P.S - 88 by bvo] at M
  iapply M $$ Ht Hs Hos HF Hb Hra
  iintro %f' %hx ⟨%os', %pos', %hs, Hs, Hos, HF, Hb⟩ Hra
  ihave Hra : slots (P.S - 8) 1 $$ [Hra]
  · iapply slots_of_ptsN (w := ra1); rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
  ihave Hs := slots_cat 24 10 (by bvo) $$ Hs0 Hs
  ihave Hs := slots_cat 34 1 (by bvo) $$ Hs Hra
  iapply K $$ %f' %os' %pos' %⟨hx, hs⟩ Hs Hos HF Hb

/-- The digit loop at `pc`, `i` of `k` digits done. -/
def eDLat (P : EP) (Pn neg nt fl k : Nat) (w : List Byte) (zero : BitVec 32) (pc : Addr) (i : Nat) : Prop :=
  ∀ (os : OS) (acc : List Byte) (r B : Nat) (f : Regs), Cfg f → f .RIP = pc →
    (f .GPR)[4]! = P.S → (f .GPR)[15]! = P.o → (f .GPR)[14]! = P.spc →
    (f .GPR)[3]! = BitVec.ofNat 64 i → (f .GPR)[13]! = BitVec.ofNat 64 k →
    (f .GPR)[12]! = BitVec.ofNat 64 Pn → (P.left ≠ 0 → (f .GPR)[5]! = BitVec.ofNat 64 fl) →
    (k - i) + (Pn - k) + nt + fl ≤ B → B ≤ r → r < 2 ^ 64 →
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ eOR P Pn neg nt w -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }}

/-- The digit loop's head `0x4092b0`. -/
abbrev eDL (P : EP) (Pn neg nt fl k : Nat) (w : List Byte) (zero : BitVec 32) (i : Nat) : Prop :=
  eDLat P Pn neg nt fl k w zero 0x4092b0#64 i

set_option maxHeartbeats 8000000 in
/-- The digit loop's exit tests `0x4092ab` and `0x4092eb`. -/
theorem eDL_tail {P : EP} (hP : EOk P) {Pn neg nt fl k : Nat} {w : List Byte} {zero : BitVec 32}
    (hw : EW P nt w) (hk : k ≤ 779) (hkP : k ≤ Pn) (hPn : Pn < 2 ^ 64) {pc : Addr}
    (hpc : pc = 0x4092ab#64 ∨ pc = 0x4092eb#64) (i : Nat) (hi : i ≤ k)
    (hnext : i < k → eDL P Pn neg nt fl k w zero i) : eDLat P Pn neg nt fl k w zero pc i := by
  intro os acc r B f hcfg hrip h4 h15 h14 h3 h13 h12 h5 hB hBr hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht #Hro HO Hos Hk HS K
  rcases hpc with rfl | rfl
  all_goals
    xstep Hc
    xstep Hc
    rw [h3, h13] at hrip
    have hk64 : k < 2 ^ 64 := by omega
    by_cases heq : i = k
    · subst heq
      simp at hrip
      xstep Hc
      have e : BitVec.ofNat 64 Pn - BitVec.ofNat 64 i = BitVec.ofNat 64 (Pn - i) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
      iapply (e_zp2 hP (fl := fl) (z := Pn - i) hw hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15)
        (by pfxreg; exact h14) (by pfxreg; rw [h12, h3, e]) (fun h => by pfxreg; exact h5 h) (by omega) hBr hr) $$
        Hc Ht Hro HO Hos Hk HS K
    · rw [(ofBool_sub_eq_zero (by omega) hk64).2 heq] at hrip
      simp at hrip
      iapply (hnext (by omega) os acc r B f hcfg hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15)
        (by rw [hgpr]; exact h14) (by rw [hgpr]; exact h3) (by rw [hgpr]; exact h13) (by rw [hgpr]; exact h12)
        (fun h => by rw [hgpr]; exact h5 h) hB hBr hr) $$ Hc Ht Hro HO Hos Hk HS K

set_option maxHeartbeats 8000000 in
theorem eDL_iter {P : EP} (hP : EOk P) {Pn neg nt fl k : Nat} {w : List Byte} {zero : BitVec 32}
    (hw : EW P nt w) (hk : k ≤ 779) (hkP : k ≤ Pn) (hPn : Pn < 2 ^ 64) (i : Nat) (hi : i < k)
    (hnext : i + 1 < k → eDL P Pn neg nt fl k w zero (i + 1)) : eDL P Pn neg nt fl k w zero i := by
  intro os acc r B f hcfg hrip h4 h15 h14 h3 h13 h12 h5 hB hBr hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht #Hro ⟨Hs, HR, H8, H16, H28, H32, H40, H48, H64, HD⟩ Hos Hk HS K
  ihave ⟨%ds, %hds, HD⟩ := fd_anyBytes_open _ _ $$ HD
  have ea : G0[3]! + 4486369#64 = eDig + BitVec.ofNat 64 (i + 1) := by
    rw [h3, show eDig = 0x4474e0#64 from rfl, BitVec.ofNat_add]; generalize BitVec.ofNat 64 i = x; bv_omega
  xstep Hc with HD (v := ds.getD (i + 1) 0)
  all_goals try rw [ea]
  · exact (huser _ (by omega)).canonical
  · exact hdat.load1 (by omega)
  · exact hdat.readable hfit rfl (by omega)
  ihave ⟨%ho, %fp, Hfp, Hlen, HT⟩ := sinkAt_open $$ Hk
  rw [ptsN_eq_bytes 8 P.o fp]
  xstep Hc with Hfp (v := fp)
  all_goals try rw [h15]
  all_goals try mside
  xstep Hc
  xstep Hc
  ihave ⟨H64, H65⟩ := (e_any_split (P.S + 64) 1 31).1 $$ H64
  ihave ⟨%bs, %hbs, H64⟩ := fd_anyBytes_open _ _ $$ H64
  obtain ⟨c0, rfl⟩ : ∃ c, bs = [c] := by
    match bs, hbs with
    | [c], _ => exact ⟨c, rfl⟩
  have eb : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (ds.getD (i + 1) 0) + 48#64))) = ds.getD (i + 1) 0 + 48#8 := by
    generalize ds.getD (i + 1) 0 = d; bv_decide
  have ea2 : G0[4]! + 64#64 = P.S + 64 + BitVec.ofNat 64 0 := by rw [h4]; simp
  xstep Hc with H64 writes ([c0].set 0 (ds.getD (i + 1) 0 + 48#8))
  all_goals try rw [eb]
  all_goals try rw [ea2]
  all_goals try exact (huser _ (by simp)).canonical
  all_goals try exact hdat.readable hfit rfl (by simp)
  all_goals try exact hdat.writable hfit rfl (by simp)
  all_goals try exact writes_store1 (by simp) _
  all_goals try exact hdat.store1 (by simp) (by simp) _
  rw [List.set_cons_zero]
  ihave HD := anyBytes_of hds $$ HD
  xstep Hc
  xstep Hc
  generalize hbv : ds.getD (i + 1) 0 + 48#8 = b at *
  have hr1 : 1 ≤ r := by omega
  have hi1 : i + 1 ≤ k := by omega
  have hB1 : (k - (i + 1)) + (Pn - k) + nt + fl ≤ B - 1 := by omega
  have hE := eEnd_step (P := P) (acc1 := acc) (r1 := r) (d := [b]) (B' := B - 1) (W := P.W) (W' := P.W)
    (B := B) (SameFds.refl os) (by simp; omega) (fun h => .inl h)
  simp only [List.length_singleton] at hE
  ihave K := hE $$ K
  have eL : BitVec.ofNat 64 (acc ++ [b]).length = BitVec.ofNat 64 (acc.length + 1) := by simp
  by_cases hf : fp = 0
  · subst hf
    rw [if_neg (by decide)] at hrip
    icases HT with (⟨%-, HBf⟩ | ⟨%hne, -⟩)
    rotate_left
    · exact absurd rfl hne
    icases HBf with ⟨%buf, %cap, %ws, Hbuf, Hcap, %⟨hlr, hws, hpre⟩, Hws⟩
    rw [ptsN_eq_bytes 8 (P.o + 8 + 8 + 8), ptsN_eq_bytes 8 (P.o + 8 + 8) cap, ptsN_eq_bytes 8 (P.o + 8) buf]
    xstep Hc with Hlen (v := BitVec.ofNat 64 acc.length)
    all_goals try rw [h15, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
    all_goals try mside
    xstep Hc
    xstep Hc with Hcap (v := cap)
    all_goals try rw [h15, show P.o + 16#64 = P.o + 8 + 8 by bv_omega]
    all_goals try mside
    xstep Hc
    have hL1 : (BitVec.ofNat 64 (acc.length + 1)).toNat = acc.length + 1 := by
      rw [BitVec.toNat_ofNat]; omega
    ihave H64 := anyBytes_of (n := 1) (by simp) $$ H64
    ihave H64 : anyBytes (P.S + 64) 32 $$ [H64 H65]
    · iapply (e_any_split (P.S + 64) 1 31).2; iframe
    by_cases hc : acc.length + 1 < cap.toNat
    · obtain ⟨hk1, hlr', hws', hpre'⟩ := sinkBuf_put_st b hr1 hlr hws hpre hc
      rw [if_neg (by simp only [BitVec.usubOverflow, hL1, hc]; decide)] at hrip
      xstep Hc with Hbuf (v := buf)
      all_goals try rw [h15, show P.o + 8#64 = P.o + 8 by bv_omega]
      all_goals try mside
      xstep Hc with Hws writes (ws.set acc.length b)
      all_goals try rw [eb]
      all_goals try exact (huser _ hk1).canonical
      all_goals try exact hdat.readable hfit rfl (by omega)
      all_goals try exact hdat.writable hfit rfl (by omega)
      all_goals try exact writes_store1 hk1 _
      all_goals try exact hdat.store1 (by omega) hk1 _
      xstep Hc with Hlen (v := BitVec.ofNat 64 acc.length)
      all_goals try rw [h15, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
      all_goals try mside
      xstep Hc
      xstep Hc with Hlen writes (bytesOf 8 (BitVec.ofNat 64 (acc.length + 1)))
      all_goals try rw [h15, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
      all_goals try mside
      ihave Hlen := ptsN_of_bytes $$ Hlen
      ihave Hfp : ptsN P.o sinkQ rwPerm 8 0 $$ [Hfp]
      · rw [ptsN_eq_bytes]; iexact Hfp
      ihave Hcap : ptsN (P.o + 8 + 8) sinkQ rwPerm 8 cap $$ [Hcap]
      · rw [ptsN_eq_bytes]; iexact Hcap
      ihave Hbuf : ptsN (P.o + 8) sinkQ rwPerm 8 buf $$ [Hbuf]
      · rw [ptsN_eq_bytes]; iexact Hbuf
      ihave Hk := sinkAt_buf (os := os) (r := r - 1) ho hlr' hws' hpre' $$ [Hfp Hlen Hbuf Hcap Hws]
      · rw [eL]; iframe
      iapply (eDL_tail hP hw hk hkP hPn (.inr rfl) (i + 1) hi1 hnext os (acc ++ [b]) (r - 1) (B - 1) f hcfg hrip
        (by pfxreg; exact h4) (by pfxreg; exact h15) (by pfxreg; exact h14) (by pfxreg; rw [h3, BitVec.ofNat_add])
        (by pfxreg; exact h13) (by pfxreg; exact h12) (fun h => by pfxreg; exact h5 h) hB1 (by omega) (by omega)) $$
        Hc Ht Hro [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      · unfold eOR; iframe
    · obtain ⟨hlr', hws', hpre'⟩ := sinkBuf_put_skip b hr1 hlr hws hpre hc
      rw [if_pos (by simp only [BitVec.usubOverflow, hL1, hc]; decide)] at hrip
      xstep Hc with Hlen writes (bytesOf 8 (BitVec.ofNat 64 (acc.length + 1)))
      all_goals try rw [h15, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
      all_goals try mside
      ihave Hlen := ptsN_of_bytes $$ Hlen
      ihave Hfp : ptsN P.o sinkQ rwPerm 8 0 $$ [Hfp]
      · rw [ptsN_eq_bytes]; iexact Hfp
      ihave Hcap : ptsN (P.o + 8 + 8) sinkQ rwPerm 8 cap $$ [Hcap]
      · rw [ptsN_eq_bytes]; iexact Hcap
      ihave Hbuf : ptsN (P.o + 8) sinkQ rwPerm 8 buf $$ [Hbuf]
      · rw [ptsN_eq_bytes]; iexact Hbuf
      ihave Hk := sinkAt_buf (os := os) (r := r - 1) ho hlr' hws' hpre' $$ [Hfp Hlen Hbuf Hcap Hws]
      · rw [eL]; iframe
      iapply (eDL_tail hP hw hk hkP hPn (.inl rfl) (i + 1) hi1 hnext os (acc ++ [b]) (r - 1) (B - 1) f hcfg hrip
        (by pfxreg; exact h4) (by pfxreg; exact h15) (by pfxreg; exact h14) (by pfxreg; rw [h3, BitVec.ofNat_add])
        (by pfxreg; exact h13) (by pfxreg; exact h12) (fun h => by pfxreg; exact h5 h) hB1 (by omega) (by omega)) $$
        Hc Ht Hro [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
      · unfold eOR; iframe
  · rw [if_pos (by rw [show (fp == 0) = false by simpa using hf]; rfl)] at hrip
    icases HT with (⟨%h, -⟩ | ⟨%hne, Hw1, Hw2, %fd, %u, %af, %pos, %hout, HF⟩)
    · exact absurd h hf
    xstep Hc
    xstep Hc
    ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.S - 8) 34 1 (by bvo)).1 $$ Hs
    ihave ⟨%w0, Hra⟩ := slots1_word _ $$ Hs2
    rw [ptsN_eq_bytes 8 (P.S - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40929f#64 := ⟨_, rfl⟩
    xstep Hc with Hra writes (bytesOf 8 ra1)
    all_goals try rw [h4]
    all_goals try (subst hra1; mside)
    ihave Hra : bytesQ (P.S - 8) (.own 1) rwPerm (qword ra1) $$ [Hra]
    · rw [← bytesOf_qword]; iexact Hra
    have q6 : (f .GPR)[6]! = P.S + 64 := by pfxreg; rw [h4]; bv_omega
    have q2 : (f .GPR)[2]! = 1#64 := by pfxreg
    have k3 : (f .GPR)[3]! = BitVec.ofNat 64 (i + 1) := by pfxreg; rw [h3, BitVec.ofNat_add]
    have k5 : P.left ≠ 0 → (f .GPR)[5]! = BitVec.ofNat 64 fl := fun h => by pfxreg; exact h5 h
    have k12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn := by pfxreg; exact h12
    have k13 : (f .GPR)[13]! = BitVec.ofNat 64 k := by pfxreg; exact h13
    have k14 : (f .GPR)[14]! = P.spc := by pfxreg; exact h14
    have k15 : (f .GPR)[15]! = P.o := by pfxreg; exact h15
    iapply (e_write (P := P) (bs := [b]) (dq := .own 1) (p := rwPerm) (fp := fp) hcfg hrip
      (by pfxreg; rw [h4]) (by pfxreg) hout (by rw [q2]; rfl) rfl) $$ Ht Hs Hra Hos HF [H64]
    · rw [q6]; iexact H64
    iintro %f' %os' %pos' %⟨hx, hs⟩ Hs Hos HF H64
    obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
    rw [hra1] at hrip'
    have m3 := (hcs' 3 (by decide)).trans k3
    have m5 := fun h => (hcs' 5 (by decide)).trans (k5 h)
    have m12 := (hcs' 12 (by decide)).trans k12
    have m13 := (hcs' 13 (by decide)).trans k13
    have m14 := (hcs' 14 (by decide)).trans k14
    have m15 := (hcs' 15 (by decide)).trans k15
    rw [q6]
    ihave H64 := anyBytes_of (n := 1) (by simp) $$ H64
    ihave H64 : anyBytes (P.S + 64) 32 $$ [H64 H65]
    · iapply (e_any_split (P.S + 64) 1 31).2; iframe
    clear hgpr hzmm
    clear hcfg hrip
    rename_i hcfg0 hrip0
    have hcfg := hcfg'
    have hrip := hrip'
    generalize hG1 : f' .GPR = G1 at *
    have e4 : G1[4]! = P.S := by rw [h4']; bvo
    rw [ptsN_eq_bytes 8 (P.o + 8 + 8 + 8)]
    xstep Hc with Hlen (v := BitVec.ofNat 64 acc.length)
    all_goals try rw [m15, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
    all_goals try mside
    xstep Hc
    xstep Hc with Hlen writes (bytesOf 8 (BitVec.ofNat 64 (acc.length + 1)))
    all_goals try rw [m15, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
    all_goals try mside
    ihave Hlen := ptsN_of_bytes $$ Hlen
    ihave Hfp : ptsN P.o sinkQ rwPerm 8 fp $$ [Hfp]
    · rw [ptsN_eq_bytes]; iexact Hfp
    ihave Hk := sinkAt_file (os := os') (acc := acc ++ [b]) (r := r - 1) ho hf (hout.of_same hs) $$ [Hfp Hlen Hw1 Hw2 HF]
    · rw [eL]; iframe
    have hE2 := eEnd_step (P := P) (acc1 := acc ++ [b]) (r1 := r - 1) (d := []) (B' := B - 1)
      (W := P.W) (W' := P.W) (B := B - 1) hs (by simp) (fun h => .inl h)
    simp only [List.append_nil, List.length_nil, Nat.sub_zero] at hE2
    ihave K := hE2 $$ K
    iapply (eDL_tail hP hw hk hkP hPn (.inl rfl) (i + 1) hi1 hnext os' (acc ++ [b]) (r - 1) (B - 1) f' hcfg hrip
      (by pfxreg; exact e4) (by pfxreg; exact m15) (by pfxreg; exact m14) (by pfxreg; exact m3)
      (by pfxreg; exact m13) (by pfxreg; exact m12) (fun h => by pfxreg; exact m5 h) hB1 (by omega) (by omega)) $$
      Hc Ht Hro [Hs HR H8 H16 H28 H32 H40 H48 H64 HD] Hos Hk HS K
    · unfold eOR; iframe

theorem cmova_min (x y : BitVec 64) :
    (if BitVec.ofBool (x.usubOverflow y) = 0#1 ∧ BitVec.ofBool (x - y == 0) = 0#1 then y else x) =
      BitVec.ofNat 64 (min x.toNat y.toNat) := by
  have hc : (BitVec.ofBool (x.usubOverflow y) = 0#1 ∧ BitVec.ofBool (x - y == 0) = 0#1) ↔ y < x := by
    bv_decide
  apply BitVec.eq_of_toNat_eq
  by_cases h : y < x
  · rw [if_pos (hc.2 h)]; rw [BitVec.lt_def] at h; simp; omega
  · rw [if_neg (fun h' => h (hc.1 h'))]; rw [BitVec.lt_def] at h; simp; omega

theorem sext_nd {nd : Nat} (h1 : 2 ≤ nd) (h2 : nd ≤ 780) :
    BitVec.signExtend 64 (BitVec.ofNat 32 nd) - 1#64 = BitVec.ofNat 64 (nd - 1) := by
  have hx1 : 2#32 ≤ BitVec.ofNat 32 nd := by rw [BitVec.le_def]; simp; omega
  have hx2 : BitVec.ofNat 32 nd ≤ 780#32 := by rw [BitVec.le_def]; simp; omega
  have e : BitVec.signExtend 64 (BitVec.ofNat 32 nd) - 1#64 = BitVec.setWidth 64 (BitVec.ofNat 32 nd) - 1#64 := by
    generalize BitVec.ofNat 32 nd = x at *; bv_decide
  rw [e]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem eDL_all {P : EP} (hP : EOk P) {Pn neg nt fl k : Nat} {w : List Byte} {zero : BitVec 32}
    (hw : EW P nt w) (hk : k ≤ 779) (hkP : k ≤ Pn) (hPn : Pn < 2 ^ 64) :
    ∀ m i, i + m + 1 = k → eDL P Pn neg nt fl k w zero i := by
  intro m
  induction m with
  | zero => intro i hi; exact eDL_iter hP hw hk hkP hPn i (by omega) fun h => absurd h (by omega)
  | succ m ih => intro i hi; exact eDL_iter hP hw hk hkP hPn i (by omega) fun _ => ih (i + 1) (by omega)

set_option maxHeartbeats 8000000 in
/-- `0x409270`: the fraction digits `1 .. min (nd - 1) Pn` of the `nd` digits, then the zeros. -/
theorem e_digs {P : EP} (hP : EOk P) {Pn neg nt fl nd : Nat} {w : List Byte} (hw : EW P nt w) {f : Regs}
    {os : OS} {acc : List Byte} {r B : Nat} {zero : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = 0x409270#64)
    (h4 : (f .GPR)[4]! = P.S) (h15 : (f .GPR)[15]! = P.o) (h14 : (f .GPR)[14]! = P.spc)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 Pn) (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nd)
    (h5 : P.left ≠ 0 → (f .GPR)[5]! = BitVec.ofNat 64 fl) (hnd : nd ≤ 780) (hP1 : 1 ≤ Pn)
    (hB : Pn + nt + fl ≤ B) (hBr : B ≤ r) (hr : r < 2 ^ 64) :
    ⊢ codeAt 0x408d90#64 feCode -∗ textCode -∗ □ padRo P.pm -∗ eOR P Pn neg nt w -∗ osIs os -∗
      sinkAt os P.o acc r -∗ specAt P.spc P.left zero P.width -∗ eEnd P B P.W os acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  iintro #Hc #Ht #Hro HO Hos Hk HS K
  have h13' : gpr32 f 13 = BitVec.ofNat 32 nd := h13
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  rw [h13'] at hrip
  by_cases hn1 : nd ≤ 1
  · rw [if_pos (by rcases (by omega : nd = 0 ∨ nd = 1) with rfl | rfl <;> decide)] at hrip
    iapply (e_zp2 hP (fl := fl) (z := Pn) hw hcfg hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h15)
      (by rw [hgpr]; exact h14) (by rw [hgpr]; exact h12) (fun h => by rw [hgpr]; exact h5 h) hB hBr hr) $$
      Hc Ht Hro HO Hos Hk HS K
  · have hx1 : 2#32 ≤ BitVec.ofNat 32 nd := by rw [BitVec.le_def]; simp; omega
    have hx2 : BitVec.ofNat 32 nd ≤ 780#32 := by rw [BitVec.le_def]; simp; omega
    rw [if_neg (by generalize BitVec.ofNat 32 nd = x at *; bv_decide)] at hrip
    have g13 : gpr32 f 13 = BitVec.ofNat 32 nd := by rw [gpr32, hgpr]; exact h13
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have k13 : (f .GPR)[13]! = BitVec.ofNat 64 (min (nd - 1) Pn) := by
      pfxreg; rw [g13, h12, sext_nd (by omega) hnd, cmova_min]; congr 1; simp; omega
    have k3 : (f .GPR)[3]! = BitVec.ofNat 64 0 := by pfxreg; try rfl
    iapply (eDL_all hP (fl := fl) (zero := zero) hw (k := min (nd - 1) Pn) (by omega) (by omega) (by omega)
      (min (nd - 1) Pn - 1) 0 (by omega) os acc r B f hcfg hrip (by pfxreg; exact h4) (by pfxreg; exact h15)
      (by pfxreg; exact h14) k3 k13 (by pfxreg; exact h12) (fun h => by pfxreg; exact h5 h) (by omega) hBr hr) $$
      Hc Ht Hro HO Hos Hk HS K

end SafeJIT.X86.Sep
