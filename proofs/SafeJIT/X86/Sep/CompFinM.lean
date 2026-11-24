/-
The middle of `finish_function` (`0x403d33`): fill in the function object from the `FnState`,
allocate its feedback buffer, and continue with `ff_end`.
-/
import SafeJIT.X86.Sep.CompFinB
import SafeJIT.X86.Sep.CompFinC
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompIdentKw

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Owning bytes at `a` shows `a` is a user address. -/
theorem xff_si_eq {m : AMem} {ns obs nt} :
    stateInterp (GF := EngineS) m ns obs nt = memInterp m := rfl

theorem xff_bytes_user {E : CoPset} {f : Regs} {Φ : Byte → IP} {a : Addr} {dq : DFrac} {p : Perm}
    {bs : List Byte} (hbs : 0 < bs.length) :
    ⊢ bytesQ a dq p bs -∗ (⌜UserAddr a⌝ -∗ bytesQ a dq p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hb H
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, xff_si_eq]
  iintro %σ %ns %obs %obs' %nt Hσ
  unfold memInterp
  icases Hσ with ⟨%h, Hauth, %hok, Hos⟩
  ihave %hh := bytesQ_lookup bs a $$ Hauth Hb
  have hu : UserAddr a := by simpa using hok.user _ _ (hh 0 hbs)
  ispecialize H $$ %hu Hb %σ %ns %obs %obs' %nt
  iapply H
  iexists h
  iframe Hauth Hos
  ipureintro; exact hok

set_option hygiene false in
/-- The side goals of an `n`-byte access to owned bytes at `b` (`he : a = _`). -/
macro "xff_fside" n:term:max he:term : tactic => `(tactic| first
  | exact canonical_at (user_canonical0 (by simp) huser) (by (try rw [$he:term]) <;> bv_omega)
  | exact load_at (by (try rw [$he:term]) <;> bv_omega) (hdat.loadW hfit)
  | (have hq := hdat.readable hfit rfl (n := $n) (off := 0) (by simp)
     simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hq
     exact readable_at hq (by (try rw [$he:term]) <;> bv_omega))
  | (have hq := hdat.writable hfit rfl (n := $n) (off := 0) (by simp)
     simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hq
     exact writable_at hq (by (try rw [$he:term]) <;> bv_omega))
  | exact writes_store_at _ (by (try rw [$he:term]) <;> bv_omega) (by simp)
  | exact holds_store_at hdat (by simp) (by decide) _ (by (try rw [$he:term]) <;> bv_omega)
  | ((try rw [$he:term]); pside))

theorem xff_k1 {A B : Vector (BitVec 64) 16} {j i : Nat} {x v : BitVec 64} (h : A = B.set! j x)
    (hb : B[i]! = v) (hij : j ≠ i := by decide) : A[i]! = v := by
  rw [h, vector_set!_getElem!_ne _ _ _ _ hij, hb]

theorem xff_set {A B : Vector (BitVec 64) 16} {j : Nat} {x : BitVec 64} (h : A = B.set! j x)
    (hj : j < 16 := by decide) : A[j]! = x := by
  rw [h, vector_set!_getElem!_self _ _ _ hj]

theorem xff_xlo (z : BitVec 512) (v : BitVec 128) : (setXmm z v).extractLsb' 0 128 = v := by
  simp only [setXmm]; bv_decide

theorem xff_hb_ne {l : List (BitVec 16)} (h : l ≠ []) : halfsBytes l ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons d ds => simp [halfsBytes, bytesOf]

theorem xff_wb_ne {l : List (BitVec 64)} (h : l ≠ []) : wordsBytes l ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons d ds => simp [wordsBytes, bytesOf]

theorem xff_k0 {A B : Vector (BitVec 64) 16} {i : Nat} {v : BitVec 64} (h : A = B)
    (hb : B[i]! = v) : A[i]! = v := by rw [h, hb]

theorem xff_kK {A B Gr : Vector (BitVec 64) 16} {j : Nat} {x : BitVec 64} (h : A = B.set! j x)
    (hk : ∀ i ∈ [12, 13, 14, 15], B[i]! = Gr[i]!) (hj : j ∉ [12, 13, 14, 15] := by decide) :
    ∀ i ∈ [12, 13, 14, 15], A[i]! = Gr[i]! := by
  intro i hi; rw [h, vector_set!_getElem!_ne _ _ _ _ (by rintro rfl; exact hj hi), hk i hi]

theorem xff_kK0 {A B Gr : Vector (BitVec 64) 16} (h : A = B)
    (hk : ∀ i ∈ [12, 13, 14, 15], B[i]! = Gr[i]!) :
    ∀ i ∈ [12, 13, 14, 15], A[i]! = Gr[i]! := by rw [h]; exact hk

set_option hygiene false in
macro "xff_fupd1" h:ident : tactic => `(tactic| try first
  | replace $h:ident := xff_k1 hgpr $h:ident
  | replace $h:ident := xff_k0 hgpr $h:ident
  | clear $h:ident)

set_option hygiene false in
/-- Transport the register facts across a step with `hgpr`, then drop `hgpr`. -/
macro "xff_fupd" : tactic => `(tactic| (
  xff_fupd1 h0; xff_fupd1 h3; xff_fupd1 h4; xff_fupd1 h5; xff_fupd1 h7
  first | replace hk := xff_kK hgpr hk | replace hk := xff_kK0 hgpr hk))

set_option hygiene false in
/-- The side goals of a store of register `hv` to owned bytes at `hs + _`. -/
macro "xff_sside" hs:term:max hv:term:max : tactic => `(tactic| first
  | (rw [$hs:term, $hv:term]; pside)
  | (rw [$hs:term]; pside))

theorem xff_shell {s : Addr} {a16 a32 a40 a64 a96 : BitVec 64}
    {b24 b28 b48 b52 b72 b76 b80 b84 b88 b104 b108 : BitVec 32} {c56 : BitVec 8} :
    ⊢ bytesAt (s + 16#64) rwPerm (bytesOf 8 a16) -∗ bytesAt (s + 24#64) rwPerm (bytesOf 4 b24) -∗
      ptsN (s + 28#64) (.own 1) rwPerm 4 b28 -∗ bytesAt (s + 32#64) rwPerm (bytesOf 16 (a40 ++ a32)) -∗
      ptsN (s + 48#64) (.own 1) rwPerm 4 b48 -∗ bytesAt (s + 52#64) rwPerm (bytesOf 4 b52) -∗
      ptsN (s + 56#64) (.own 1) rwPerm 1 c56 -∗ bytesAt (s + 64#64) rwPerm (bytesOf 8 a64) -∗
      bytesAt (s + 72#64) rwPerm (bytesOf 4 b72) -∗ ptsN (s + 76#64) (.own 1) rwPerm 4 b76 -∗
      ptsN (s + 24680#64) (.own 1) rwPerm 4 b80 -∗ ptsN (s + 24684#64) (.own 1) rwPerm 4 b84 -∗
      ptsN (s + 24688#64) (.own 1) rwPerm 4 b88 -∗ bytesAt (s + 24696#64) rwPerm (bytesOf 8 a96) -∗
      bytesAt (s + 24704#64) rwPerm (bytesOf 4 b104) -∗ ptsN (s + 24708#64) (.own 1) rwPerm 4 b108 -∗
      fsShell s := by
  iintro H16 H24 H28 H32 H48 H52 H56 H64 H72 H76 H80 H84 H88 H96 H104 H108
  ihave ⟨H32, H40⟩ := (xff_join16 (a := s + 32#64) a32 a40).2 $$ H32
  ihave H40 := ptsN_mv (b := s + 40#64) (by bv_omega) $$ H40
  ihave H16 := ptsN_of_bytes $$ H16
  ihave H24 := ptsN_of_bytes $$ H24
  ihave H52 := ptsN_of_bytes $$ H52
  ihave H64 := ptsN_of_bytes $$ H64
  ihave H72 := ptsN_of_bytes $$ H72
  ihave H96 := ptsN_of_bytes $$ H96
  ihave H104 := ptsN_of_bytes $$ H104
  unfold fsShell
  isplitl [H16]; · iexists _; iexact H16
  isplitl [H24]; · iexists _; iexact H24
  isplitl [H28]; · iexists _; iexact H28
  isplitl [H32]; · iexists _; iexact H32
  isplitl [H40]; · iexists _; iexact H40
  isplitl [H48]; · iexists _; iexact H48
  isplitl [H52]; · iexists _; iexact H52
  isplitl [H56]; · iexists _; iexact H56
  isplitl [H64]; · iexists _; iexact H64
  isplitl [H72]; · iexists _; iexact H72
  isplitl [H76]; · iexists _; iexact H76
  isplitl [H80]; · iexists _; iexact H80
  isplitl [H84]; · iexists _; iexact H84
  isplitl [H88]; · iexists _; iexact H88
  isplitl [H96]; · iexists _; iexact H96
  isplitl [H104]; · iexists _; iexact H104
  iexists _; iexact H108

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.memset_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.gc_add_fn_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.disasm_function_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x403d33` (`rbp = s`): fill in the function `p` of the `FnState` `s`, allocate its feedback
buffer, publish and return it. -/
theorem ff_mid {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp s p nm : Addr} {e : Em} {cs : List (BitVec 64)} {ls : List Loc} {np : Nat} {R : IP}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x403d33#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h5 : (f .GPR)[5]! = s)
    (hk : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!) (hal : sp.toNat % 16 = 8)
    (hsl : 226104 ≤ sp.toNat)
    (hwf : e.fc.CodeWF ∧ e.fc.WalkWF ∧ e.fc.TgtWF e.tgt) (hnp : np ≤ e.nlocals)
    (hn : e.nconsts = cs.length)
    (hics : ∀ q, 0 ≤ e.fc.depthAt q → (e.fc.byte q = Op.GET_PROP ∨ e.fc.byte q = Op.SET_PROP) →
      e.fc.u16 (q + 1) < e.nics)
    (hl1 : 1 ≤ e.code.length) (hc1 : 1 ≤ cs.length) :
    ⊢ codeAt 0x403d00#64 ffCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ slots (sp - 1968) 242 -∗
      slots (sp - 32) 1 -∗ slots (sp - 24) 1 -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ rtWorld -∗
      slots (sp - 226096) 28016 -∗ globalsInv -∗ joinSt 0 -∗
      ptsN (s + 8#64) (.own 1) rwPerm 8 p -∗ emAt s e -∗ csAt s cs e.nics -∗
      lcAt s ls e.nlocals -∗ fnFresh p nm np -∗ R -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun f' => iprop(⌜(f' .GPR)[0]! = p⌝ ∗ □ valOk (objTag ||| p) ∗
        slots (sp - 1968) 246 ∗ rtWorld ∗ slots (sp - 226096) 28016 ∗ globalsInv ∗ joinSt 0 ∗ R ∗ ptsN (s + 8#64) (.own 1) rwPerm 8 p ∗
        lcAt s ls e.nlocals ∗ fsShell s)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ Hs S32 S24 S16 S8 HW Hx HG HJ Hfs HE Hcs Hlc Hp HRf Hra K
  unfold emAt
  icases HE with ⟨%hbe, HB, Hsp, Hmx, Hpt, Hlo, Hpo, Hbar⟩
  unfold bufAt
  icases HB with ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩
  unfold csAt csAt0
  icases Hcs with ⟨⟨%pk, %capk, %hck, H64, H72, H76, Bk, #Hvs⟩, Hic⟩
  unfold icTab
  icases Hic with ⟨%ip, %icap, %ns, %hns, I0, I8, I12, Bi, #Hpn⟩
  unfold lcAt
  icases Hlc with ⟨%hlo, La, Ls, Hnn, Hns, Hsd, #Hnm⟩
  unfold fnFresh
  icases Hp with ⟨%hp, ⟨%t0, P0⟩, ⟨%pn, %sn, %hsn, P8, #Hsn⟩, P16, ⟨%t20, P20⟩, ⟨%t24, P24⟩,
    ⟨%t32, P32⟩, ⟨%t40, P40⟩, ⟨%t48, P48⟩, ⟨%t56, P56⟩, ⟨%t64, P64⟩, ⟨%t72, P72⟩, P80,
    P88, P92, P96, P104, P112, ⟨%t120, P120⟩, ⟨%t128, P128⟩⟩
  rw [ptsN_eq_bytes 8 (s + 8#64) p]
  xstep Hc with Hfs (v := p)
  iterate 3 (xff_fside 8 h5)
  xff_fupd
  have h3 : (f .GPR)[3]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  clear hgpr
  rw [ptsN_eq_bytes 8 (s + 16#64) pc]
  xstep Hc with Hpc (v := pc)
  iterate 3 (xff_fside 8 h5)
  xff_fupd
  have h0 : (f .GPR)[0]! = pc := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  clear hgpr
  rw [ptsN_eq_bytes 4 (s + 24#64) (BitVec.ofNat 32 e.code.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 e.code.length)
  iterate 3 (xff_fside 4 h5)
  xff_fupd
  have h7 : (f .GPR)[7]! = BitVec.signExtend 64 (BitVec.ofNat 32 e.code.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  clear hgpr
  rw [ptsN_eq_bytes 4 (s + 24660#64) (BitVec.ofNat 32 e.nlocals)]
  xstep Hc with Hns (v := BitVec.ofNat 32 e.nlocals)
  iterate 3 (xff_fside 4 h5)
  xff_fupd; clear hgpr
  rw [ptsN_eq_bytes 8 (p + 32#64) t32]
  xstep Hc with P32 writes (bytesOf 8 pc)
  iterate 5 (xff_sside h3 h0)
  xff_fupd; clear hgpr
  rw [ptsN_eq_bytes 8 (s + 64#64) pk]
  xstep Hc with H64 (v := pk)
  iterate 3 (xff_fside 8 h5)
  xff_fupd; have h0 := xff_set hgpr; clear hgpr
  have h7' : gpr32 f 7 = BitVec.ofNat 32 e.code.length := by
    generalize BitVec.ofNat 32 e.code.length = x at h7
    simp only [gpr32, h7]; bv_decide
  rw [ptsN_eq_bytes 4 (p + 40#64) t40]
  xstep Hc with P40 writes (bytesOf 4 (BitVec.ofNat 32 e.code.length))
  iterate 5 (xff_sside h3 h7')
  xff_fupd; clear hgpr
  rw [ptsN_eq_bytes 8 (p + 48#64) t48]
  xstep Hc with P48 writes (bytesOf 8 pk)
  iterate 5 (xff_sside h3 h0)
  xff_fupd; clear hgpr
  rw [ptsN_eq_bytes 4 (s + 72#64) (BitVec.ofNat 32 cs.length)]
  xstep Hc with H72 (v := BitVec.ofNat 32 cs.length)
  iterate 3 (xff_fside 4 h5)
  xff_fupd; have h0 := xff_set hgpr; clear hgpr
  rw [ptsN_eq_bytes 4 p t0]
  xstep Hc with P0 writes (bytesOf 4 2#32)
  iterate 5 (xff_sside h3 h3)
  xff_fupd; clear hgpr
  have h0' : gpr32 f 0 = BitVec.ofNat 32 cs.length := by
    generalize BitVec.ofNat 32 cs.length = x at h0
    simp only [gpr32, h0]; bv_decide
  rw [ptsN_eq_bytes 4 (p + 56#64) t56]
  xstep Hc with P56 writes (bytesOf 4 (BitVec.ofNat 32 cs.length))
  iterate 5 (xff_sside h3 h0')
  xff_fupd; clear hgpr
  rw [ptsN_eq_bytes 8 (s + 24696#64) ip]
  xstep Hc with I0 (v := ip)
  iterate 3 (xff_fside 8 h5)
  xff_fupd; have h0 := xff_set hgpr; clear hgpr
  rw [ptsN_eq_bytes 8 (p + 120#64) t120]
  xstep Hc with P120 writes (bytesOf 8 ip)
  iterate 5 (xff_sside h3 h0)
  xff_fupd; clear hgpr
  rw [ptsN_eq_bytes 4 (s + 24704#64) (BitVec.ofNat 32 ns.length)]
  xstep Hc with I8 (v := BitVec.ofNat 32 ns.length)
  iterate 3 (xff_fside 4 h5)
  xff_fupd; have h0 := xff_set hgpr; clear hgpr
  have h0' : gpr32 f 0 = BitVec.ofNat 32 ns.length := by
    generalize BitVec.ofNat 32 ns.length = x at h0
    simp only [gpr32, h0]; bv_decide
  rw [ptsN_eq_bytes 4 (p + 128#64) t128]
  xstep Hc with P128 writes (bytesOf 4 (BitVec.ofNat 32 ns.length))
  iterate 5 (xff_sside h3 h0')
  xff_fupd; clear hgpr
  ihave Hptr := ptsN_mv (b := s + 32#64 + 8) (by bv_omega) $$ Hptr
  ihave Hpd := (xff_join16 (a := s + 32#64) pd pt).1 $$ [Hpd Hptr]
  · iframe Hpd Hptr
  xstep Hc with Hpd (v := pt ++ pd)
  iterate 3 (xff_fside 16 h5)
  xff_fupd; clear hgpr
  have hz1 : ((f .ZMM)[1]!).extractLsb' 0 128 = pt ++ pd := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_self]; exact xff_xlo _ _
  obtain ⟨z0, hz0⟩ : ∃ z0, (f .ZMM)[0]! = setXmm z0 (BitVec.setWidth 128 (BitVec.ofNat 32 e.nlocals)) :=
    ⟨_, by rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl⟩
  clear hzmm
  generalize hZ : f .ZMM = Z at hz0 hz1
  ihave P72 := ptsN_mv (b := p + 64#64 + 8) (by bv_omega) $$ P72
  ihave P64 := (xff_join16 (a := p + 64#64) t64 t72).1 $$ [P64 P72]
  · iframe P64 P72
  xstep Hc with P64 writes (bytesOf 16 (Z[1]!.extractLsb' 0 128))
  iterate 5 (xff_sside h3 h3)
  xff_fupd; clear hgpr
  rw [hz1]
  rw [← hzmm] at hz0; clear hzmm hz1 hZ Z
  ihave ⟨P64, P72⟩ := (xff_join16 (a := p + 64#64) pd pt).2 $$ P64
  ihave P72 := ptsN_mv (b := p + 72#64) (by bv_omega) $$ P72
  rw [ptsN_eq_bytes 4 (s + 52#64) (BitVec.ofNat 32 e.maxSp)]
  xstep Hc with Hmx (v := BitVec.ofNat 32 e.maxSp)
  iterate 3 (xff_fside 4 h5)
  xff_fupd; have h0 := xff_set hgpr; clear hgpr
  rw [← hzmm] at hz0; clear hzmm
  have h0' : gpr32 f 0 = BitVec.ofNat 32 e.maxSp := by
    generalize BitVec.ofNat 32 e.maxSp = x at h0
    simp only [gpr32, h0]; bv_decide
  xstep Hc
  rw [h0'] at hgpr
  xff_fupd; have h0 := xff_set hgpr; clear hgpr h0'
  rw [← hzmm] at hz0; clear hzmm
  have h0' : gpr32 f 0 = BitVec.ofNat 32 e.maxSp + 1#32 := by
    generalize BitVec.ofNat 32 e.maxSp + 1#32 = x at h0
    simp only [gpr32, h0]; bv_decide
  simp only [gpr32] at h0'
  xstep Hc
  rw [h0'] at hzmm
  xff_fupd; clear hgpr h0'
  obtain ⟨z2, hz2⟩ : ∃ z2, (f .ZMM)[2]! = setXmm z2 (BitVec.setWidth 128 (BitVec.ofNat 32 e.maxSp + 1#32)) :=
    ⟨_, by rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl⟩
  replace hz0 : (f .ZMM)[0]! = setXmm z0 (BitVec.setWidth 128 (BitVec.ofNat 32 e.nlocals)) := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hz0
  clear hzmm
  xstep Hc
  xff_fupd; clear hgpr
  rw [hz0, hz2] at hzmm
  have hq : ((f .ZMM)[0]!).extractLsb' 0 64 =
      (BitVec.ofNat 32 e.maxSp + 1#32) ++ BitVec.ofNat 32 e.nlocals := by
    rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_self]; exact xoe_punp _ _ _ _
  clear hzmm hz0 hz2
  ihave P24 := ptsN_mv (b := p + 20#64 + 4) (by bv_omega) $$ P24
  ihave Hj := (spec_join (p + 20#64) t20 t24).1 $$ [P20 P24]
  · iframe P20 P24
  generalize ((t24 ++ t20).cast (by decide) : BitVec (8 * 8)) = wj
  rw [ptsN_eq_bytes 8 (p + 20#64) wj]
  generalize hZ : f .ZMM = Z at hq
  xstep Hc with Hj writes (bytesOf 8 (Z[0]!.extractLsb' 0 64))
  iterate 5 (xff_sside h3 h3)
  xff_fupd; clear hgpr
  rw [hq]
  clear hZ hq Z hzmm
  -- `call xmalloc`
  ihave #Ht := (cCtx_rt.trans rtCtx_text) $$ HC
  ihave #HRo := (cCtx_rt.trans rtCtx_rt) $$ HC
  ihave %hpm := (cCtx_rt.trans rtCtx_pm) $$ HC
  ihave ⟨Hs, Hs16⟩ := (slots_split (b := sp - 160) 226 16 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ S32
  rw [ptsN_eq_bytes 8 (sp - 32) w3]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Herr, HA, HW⟩
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403d9a#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  iterate 4 (first | (rw [hs32]; subst hra1; pside) | (subst hra1; pside))
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  xff_fupd
  clear hgpr
  have hL : e.code.length < 2 ^ 31 := by omega
  have c7 : (f .GPR)[7]! = BitVec.ofNat 64 e.code.length := by rw [h7]; exact ei_sx hL
  have M := xmalloc_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl hpm
  rw [c4, c7] at M
  ihave Hs16 := slots_mv (b := sp - 32 - 128) (by bv_omega) $$ Hs16
  iapply M $$ Ht HRo HΦ Hs16 Hos HSt Herr HA Hr
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hm, HA, Hs16, Hos, HSt, Herr⟩ Hr
  subst hra1
  clear M
  have hxs : xmSize (BitVec.ofNat 64 e.code.length) = e.code.length := by
    unfold xmSize
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
    simp; omega
  rw [hxs]
  have g3 : (f2 .GPR)[3]! = p := by rw [hk2 3 (by decide)]; exact h3
  have g4 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  have gk : ∀ i ∈ [12, 13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hk2 i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff,
      _root_.or_false] at hi ⊢; omega)]; exact hk i hi
  clear hk2 h42 c4 c7 h0 h3 h5 h7 hk hs32
  generalize hfb : (f2 .GPR)[0]! = fb at *
  unfold mblock
  icases Hm with ⟨%hmb, -, -, HB⟩
  -- the object's fields
  iapply xff_bytes_user (by simp) $$ P0
  iintro %hpu P0
  have hp47 : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 47 :=
    ⟨hp.1, hp.2, by simpa [UserAddr, SafeJIT.Proc.Sys.userTop] using hpu⟩
  ihave P0 := ptsN_of_bytes $$ P0
  ihave ⟨P20, P24⟩ := xoe_split _ _ _ $$ Hj
  ihave P24 := ptsN_mv (b := p + 24#64) (by bv_omega) $$ P24
  rw [show BitVec.ofNat 32 e.maxSp + 1#32 = BitVec.ofNat 32 (e.maxSp + 1) by
    apply BitVec.eq_of_toNat_eq; simp]
  ihave P32 := ptsN_of_bytes $$ P32
  ihave P40 := ptsN_of_bytes $$ P40
  ihave P48 := ptsN_of_bytes $$ P48
  ihave P56 := ptsN_of_bytes $$ P56
  ihave P120 := ptsN_of_bytes $$ P120
  ihave P128 := ptsN_of_bytes $$ P128
  imod ptsN_persist 8 _ _ _ $$ P8 with #P8
  imod ptsN_persist 4 _ _ _ $$ P16 with #P16
  imod ptsN_persist 4 _ _ _ $$ P20 with #P20
  imod ptsN_persist 4 _ _ _ $$ P24 with #P24
  imod ptsN_persist 8 _ _ _ $$ P32 with #P32
  imod ptsN_persist 4 _ _ _ $$ P40 with #P40
  imod ptsN_persist 8 _ _ _ $$ P48 with #P48
  imod ptsN_persist 4 _ _ _ $$ P56 with #P56
  imod ptsN_persist 8 _ _ _ $$ P64 with #P64
  imod ptsN_persist 8 _ _ _ $$ P72 with #P72
  imod ptsN_persist 8 _ _ _ $$ P120 with #P120
  imod ptsN_persist 4 _ _ _ $$ P128 with #P128
  -- freeze the buffers
  have hdl : e.depth.length = e.code.length := hinv.2.2.2.1
  have htl : e.tgt.length = e.code.length := hinv.2.2.2.2
  imod xff_gbuf_freeze (by intro h; simp [h] at hl1) $$ Bc with ⟨-, #Bc⟩
  imod xff_gbuf_freeze (xff_hb_ne (by intro h; rw [h] at hdl; simp at hdl; omega)) $$ Bd
    with ⟨%hpd, #Bd⟩
  imod xff_gbuf_freeze (by intro h; rw [h] at htl; simp at htl; omega) $$ Bt with ⟨-, #Bt⟩
  imod xff_gbuf_freeze (xff_wb_ne (by intro h; simp [h] at hc1)) $$ Bk with ⟨%hpk, #Bk⟩
  ihave ⟨%hip, Bi⟩ := xff_gbuf_al $$ Bi
  ihave ⟨HRest, HBody⟩ := xff_wands (p := p) (np := np) (e := e) (cs := cs) (pc := pc) (pk := pk)
    (pd := pd) (pt := pt) (ip := ip) (ns := ns) (icap := icap) hwf hnp hn hck.2.2 htl (by omega)
    (by omega) hns.2.2.1 (by omega) (by rw [hns.1]; exact hics) hsn $$ P8 Hsn P16 P20 P24 P32 P40
    P48 P56 P64 P72 P120 P128 Bc Bk Bd Bt Hpn Hvs P88 P92 P96 P104 P112 Bi
  ihave HS := xff_shell $$ Hpc Hlen Hcap Hpd Hsp Hmx Hpt H64 H72 H76 Hlo Hpo Hbar I0 I8 I12
  ihave S32 := xoe_slot $$ Hr
  ihave Hs16 := slots_mv (b := sp - 160) (by bv_omega) $$ Hs16
  ihave Hs := slots_cat (a := sp - 1968) (b := sp - 160) 226 16 (by bv_omega) $$ Hs Hs16
  rw [← ptsN_eq_bytes 4 (s + 24660#64)]
  have FE := ff_end (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm := pm) (fa := fa) (fn := fn) (fi := xffFi e np cs pc pk pd pt ip ns) (L := e.code.length)
    (R := iprop(R ∗ bytesQ (s + 8#64) (.own 1) rwPerm (bytesOf 8 p) ∗ lcAt s ls e.nlocals ∗ fsShell s))
    hpr' hcfg2 hrip2 g4 g3 hfb gk hal hsl hL ⟨hp47.1, hp47.2.1, hp47.2.2⟩
  unfold lcAt rtWorld at FE
  iapply FE $$ Hc HC HΦ Hs S32 S24 S16 S8
    [Hos HSt Herr HA HW] Hx HG HJ HB P40 P80 P0 HRest HBody [HRf Hfs La Ls Hnn Hns Hsd HS] Hra K
  · iexists os; iframe
  · iframe; isplitl []
    · ipureintro; exact hlo
    · iframe; iexact Hnm

end main

end SafeJIT.X86.Sep
