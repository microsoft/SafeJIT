import SafeJIT.Jit.JState
import SafeJIT.Jit.ForgetAllBin
import SafeJIT.Jit.JtpBin
import SafeJIT.Jit.LoadStackBin
import SafeJIT.Jit.StrategyBin
import SafeJIT.Jit.TyLen
import SafeJIT.Jit.Final
import SafeJIT.Jit.Ops
import SafeJIT.Sep.BinopE

/-! # The code generators: a uniform calling convention

Every code generator of `jit.c` is a separate (`noipa`) function. They all work on the same
`struct J` and only differ in the arguments, the model function they implement and the stack
they need. `GSpec e Φ n a y f s m r` says: calling the function at `a` with the registers `y`,
when the state of the compilation is `s` and `n` stack slots below `sp` are free, runs `m`
(returning `r` in `a0`) and returns to `ra`, preserving the callee-saved registers. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The fixed parameters of a compilation: the world, the function `fp` (described by `fi`,
compiled from `i`), the `struct J` at `j` and the feedback bytes at `fbp`. -/
structure GEnv where
  os : OS
  pm : Perm
  fi : FnInfo
  i : JIn
  j : Addr
  fp : Addr
  fbp : Addr
  hfc : i.fc = fi.fc
  hpm : pm.r = true
  hj : j.toNat % 8 = 0
  hfp : fp.toNat % 8 = 0

/-- The register facts at the entry of every generator. -/
structure GC (e : GEnv) (y : Nat → BitVec 64) : Prop where
  r0 : y 0 = 0
  r3 : y 3 = gpAddr
  sp : (y 2).toNat % 16 = 0
  r10 : y 10 = e.j

theorem GC.clob {e : GEnv} {y y' : Nat → BitVec 64} (h : GC e y) (hc : Clobbers y y' callerSaved)
    (h10 : y' 10 = e.j) : GC e y' :=
  ⟨by rw [hc 0 (by decide)]; exact h.r0, by rw [hc 3 (by decide)]; exact h.r3,
   by rw [hc 2 (by decide)]; exact h.sp, h10⟩

variable [G : EngineGS]

/-- `pc_map` of the `struct J` at `j`. -/
def jPcMap (j : Addr) (P : List Int) : IP := iprop(∃ p : Addr, ptsN (j + 24#64) (.own 1) rwPerm 8 p ∗
  mblock p (4 * P.length) (codeBytes (P.map (BitVec.ofInt 32))))

/-- `deopt_exit`/`epilogue` of the `struct J` at `j`. -/
def jDE (j : Addr) (de ep : Nat) : IP := iprop(ptsN (j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 de) ∗
  ptsN (j + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ep))

/-- Everything the generators own besides the stack: the world, `struct J` and the feedback. -/
def gR (e : GEnv) (s : JS) : IP :=
  iprop(osIs e.os ∗ stdStreams e.os ∗ errno ∗ allocInv ∗ jCore e.j s ∗ jFix e.j s.fix ∗
    ptsN e.j (.own 1) rwPerm 8 e.fp ∗ jPcMap e.j s.pcMap ∗ jDE e.j s.deoptExit s.epilogue ∗
    bytesQ e.fbp (.own 1) rwPerm e.i.fb)

/-- The state of a generator: `n` free stack slots below `sp`, and `gR`. -/
def gW (e : GEnv) (n : Nat) (sp : Addr) (s : JS) : IP :=
  iprop(slots (sp - BitVec.ofNat 64 (8 * n)) n ∗ gR e s)

/-- The read-only context. -/
def gP (e : GEnv) (Φ : Byte → IP) : IP :=
  iprop(textCode ∗ □ rtRo e.pm ∗ □ Φ 1 ∗ □ fnRo e.fp e.fi)

instance {e : GEnv} {Φ : Byte → IP} : Persistent (gP e Φ) := by unfold gP; infer_instance

/-- The calling convention of the generators (see the module doc). -/
def GSpec {α} (e : GEnv) (Φ : Byte → IP) (n : Nat) (a : Addr) (y f : Nat → BitVec 64) (s : JS)
    (m : JM α) (r : α → BitVec 64 → Prop) : IP :=
  iprop(gP e Φ -∗ gW e n (y 2) s -∗
    (∀ y', ⌜Clobbers y y' callerSaved ∧ r (exec m e.i s).1 (y' 10)⌝ -∗ gW e n (y 2) (exec m e.i s).2 -∗
      WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
    WP (AExpr.run ⟨a, y, f⟩) {{ Φ }})

/-- No result. -/
abbrev noRes {α} : α → BitVec 64 → Prop := fun _ _ => True

theorem fnRo_nl {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) := by
  unfold fnRo
  iintro ⟨-, -, Hp, -⟩
  iexact Hp

theorem fnRo_ms {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.maxStack) := by
  unfold fnRo
  iintro ⟨-, -, -, Hp, -⟩
  iexact Hp

theorem gW_split {e : GEnv} {n : Nat} {sp : Addr} {s : JS} (k : Nat) (hk : k ≤ n) (hn : n < 2 ^ 60) :
    gW e n sp s ⊣⊢ slots (sp - BitVec.ofNat 64 (8 * k)) k ∗ slots (sp - BitVec.ofNat 64 (8 * n)) (n - k) ∗
      gR e s := by
  unfold gW
  have h := slots_split_top (a := sp - BitVec.ofNat 64 (8 * n)) (b := sp - BitVec.ofNat 64 (8 * k)) k hk (by
    apply BitVec.eq_of_toNat_eq; simp; omega)
  constructor
  · iintro ⟨Hs, HR⟩
    ihave ⟨H1, H2⟩ := h.1 $$ Hs
    iframe H1 H2 HR
  · iintro ⟨H2, H1, HR⟩
    iframe HR
    iapply h.2; iframe H1 H2

/-- Allocate a frame of `k` slots. -/
theorem gW_push {e : GEnv} {n : Nat} {sp : Addr} {s : JS} (k : Nat) (hk : k ≤ n) (hn : n < 2 ^ 60) :
    gW e n sp s ⊣⊢ slots (sp - BitVec.ofNat 64 (8 * k)) k ∗ gW e (n - k) (sp - BitVec.ofNat 64 (8 * k)) s := by
  have h := gW_split (e := e) (sp := sp) (s := s) k hk hn
  have ea : sp - BitVec.ofNat 64 (8 * k) - BitVec.ofNat 64 (8 * (n - k)) = sp - BitVec.ofNat 64 (8 * n) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  unfold gW; rw [ea]; unfold gW at h; exact h

theorem gW_mono {e : GEnv} {n k : Nat} {sp : Addr} {s : JS} (hk : k ≤ n) (hn : n < 2 ^ 60) :
    gW e n sp s ⊣⊢ gW e k sp s ∗ slots (sp - BitVec.ofNat 64 (8 * n)) (n - k) := by
  have h := gW_split (e := e) (sp := sp) (s := s) k hk hn
  unfold gW at *
  constructor
  · iintro HW; ihave ⟨H1, H2, HR⟩ := h.1 $$ HW; iframe H1 H2 HR
  · iintro ⟨⟨H1, HR⟩, H2⟩; iapply h.2; iframe H1 H2 HR

theorem gW_open {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ slots (sp - BitVec.ofNat 64 (8 * n)) n ∗ gR e s := .rfl

theorem gW_close {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    slots (sp - BitVec.ofNat 64 (8 * n)) n ∗ gR e s ⊢ gW e n sp s := .rfl

theorem gW_congr {e : GEnv} {n : Nat} {sp sp' : Addr} {s s' : JS} (h1 : sp = sp') (h2 : s = s') :
    gW e n sp s ⊢ gW e n sp' s' := h1 ▸ h2 ▸ .rfl

/-! ## The leaves -/

set_option hygiene false in
/-- Open `gW` for a leaf spec that needs `k` slots and the parts of `struct J` it touches. -/
macro "gw_open " k:num hk:term:max hn:term:max : tactic => `(tactic|
  (ihave ⟨Hk, Hs, HG⟩ := (gW_split $k $hk $hn).1 $$ HW
   unfold gR jCore
   icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HF, HGd, HT⟩, HX, Hfn, HM, HD, HB⟩))

set_option hygiene false in
/-- Close `gW` after a leaf spec (with `hc : GC e y`). -/
macro "gw_close " k:num hk:term:max hn:term:max : tactic => `(tactic|
  (iapply (gW_split $k $hk $hn).2
   unfold gR jCore
   rw [← hc.r10]
   dsimp only
   iframe Hk Hs Hos HS He HA HJ HF HGd HT HX Hfn HM HD HB))

set_option maxHeartbeats 8000000 in
theorem w_put {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} (hn : 24 ≤ n)
    (hn' : n < 2 ^ 60) (hc : GC e y) (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ GSpec e Φ n &put#64 y f s (put ((y 11).setWidth 32)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, -⟩ HW K
  gw_open 24 hn hn'
  iapply put_bin (x := y) (ws := s.buf) hc.r0 hc.r3 hc.sp e.hpm (by rw [hc.r10]; exact e.hj) hl
    $$ Hc HR HΦ Hk Hos HS He HA [HJ]
  · rw [hc.r10]; iexact HJ
  iintro %y' %hcl Hk Hos HS He HA HJ
  iapply K $$ %y' %⟨hcl, trivial⟩
  rw [exec_put]
  gw_close 24 hn hn'

set_option maxHeartbeats 8000000 in
theorem w_deopt {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {f3 rs1 rs2 : Nat}
    (hn : 24 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 f3)
    (h12 : y 12 = BitVec.ofNat 64 rs1) (h13 : y 13 = BitVec.ofNat 64 rs2) (hf3 : f3 < 8) (hr1 : rs1 < 32)
    (hr2 : rs2 < 32) (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ GSpec e Φ n &deopt_if#64 y f s (deoptIf f3 rs1 rs2) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, -⟩ HW K
  gw_open 24 hn hn'
  iapply deopt_bin (x := y) (ws := s.buf) (fb := s.failed) (gs := s.guards) (tot := s.nguardsTotal)
    hc.r0 hc.r3 hc.sp e.hpm (by rw [hc.r10]; exact e.hj) h11 h12 h13 hf3 hr1 hr2 hl
    $$ Hc HR HΦ Hk Hos HS He HA [HJ] [HF] [HGd]
  · rw [hc.r10]; iexact HJ
  · rw [hc.r10]; iexact HF
  · rw [hc.r10]; iexact HGd
  iintro %y' %hcl Hk Hos HS He HA HR3
  iapply K $$ %y' %⟨hcl, trivial⟩
  rw [exec_deoptIf']
  unfold deoptRes
  by_cases hg : s.guards.length = 64
  · rw [if_pos hg, if_pos hg]
    icases HR3 with ⟨HJ, HF, HGd⟩
    gw_close 24 hn hn'
  · rw [if_neg hg, if_neg hg]
    icases HR3 with ⟨HJ, HF, HGd⟩
    gw_close 24 hn hn'

set_option maxHeartbeats 8000000 in
theorem w_patch {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {at_ t : Nat}
    (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 at_) (h12 : y 12 = BitVec.ofNat 64 t)
    (hat : at_ < s.buf.length) (ht : t < 2 ^ 28) :
    ⊢ GSpec e Φ n &patch_to#64 y f s (patchTo at_ t) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, -, -, -⟩ HW K
  gw_open 0 (Nat.zero_le n) hn'
  iapply patch_bin (x := y) (ws := s.buf) (fb := s.failed) hc.r0 hat ht (by rw [hc.r10]; exact e.hj) h11 h12
    $$ Hc [HJ] [HF]
  · rw [hc.r10]; iexact HJ
  · rw [hc.r10]; iexact HF
  iintro %y' %hcl HJ HF
  iapply K $$ %y' %⟨hcl, trivial⟩
  rw [exec_patchTo]
  gw_close 0 (Nat.zero_le n) hn'

set_option maxHeartbeats 8000000 in
theorem w_ldx {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {rd base : Nat}
    {off : Int} (hn : 40 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 rd)
    (h12 : y 12 = BitVec.ofNat 64 base) (h13 : y 13 = BitVec.ofInt 64 off) (hrd : rd < 32) (hb : base < 32)
    (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ GSpec e Φ n &LDX#64 y f s (LDX rd base off) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, -⟩ HW K
  gw_open 40 hn hn'
  iapply ldx_bin y f e.os Φ e.pm s.buf rd base off hc.r0 hc.r3 hc.sp e.hpm (by rw [hc.r10]; exact e.hj)
    hrd hb h11 h12 h13 ho1 ho2 hl $$ Hc HR HΦ Hk Hos HS He HA [HJ]
  · rw [hc.r10]; iexact HJ
  iintro %y' %L %hcl Hk Hos HS He HA HJ
  obtain ⟨hcl, hE, -⟩ := hcl
  iapply K $$ %y' %⟨hcl, trivial⟩
  rw [hE]
  gw_close 40 hn hn'

set_option maxHeartbeats 8000000 in
theorem w_sdx {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {rd base : Nat}
    {off : Int} (hn : 40 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 rd)
    (h12 : y 12 = BitVec.ofNat 64 base) (h13 : y 13 = BitVec.ofInt 64 off) (hrd : rd < 32) (hb : base < 32)
    (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ GSpec e Φ n &SDX#64 y f s (SDX rd base off) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, -⟩ HW K
  gw_open 40 hn hn'
  iapply sdx_bin y f e.os Φ e.pm s.buf rd base off hc.r0 hc.r3 hc.sp e.hpm (by rw [hc.r10]; exact e.hj)
    hrd hb h11 h12 h13 ho1 ho2 hl $$ Hc HR HΦ Hk Hos HS He HA [HJ]
  · rw [hc.r10]; iexact HJ
  iintro %y' %L %hcl Hk Hos HS He HA HJ
  obtain ⟨hcl, hE, -⟩ := hcl
  iapply K $$ %y' %⟨hcl, trivial⟩
  rw [hE]
  gw_close 40 hn hn'

set_option maxHeartbeats 8000000 in
theorem w_ldstack {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {rd k : Nat}
    (hn : 40 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 rd)
    (h12 : y 12 = BitVec.ofNat 64 k) (hrd : rd < 32) (hk : e.i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ GSpec e Φ n &load_stack#64 y f s (loadStack rd (k : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave #Hnl := fnRo_nl $$ Hfi
  rw [← e.hfc]
  gw_open 40 hn hn'
  iapply load_stack_bin y f e.os Φ e.pm s.buf rd k e.i.fc.nlocals e.fp (.own 1) hc.r0 hc.r3 hc.sp e.hpm
    (by rw [hc.r10]; exact e.hj) e.hfp hrd h11 h12 hk hl $$ Hc HR HΦ Hnl [Hfn] Hk Hos HS He HA [HJ]
  · rw [hc.r10]; iexact Hfn
  · rw [hc.r10]; iexact HJ
  iintro Hfn %y' %L %hcl Hk Hos HS He HA HJ
  obtain ⟨hcl, hE, -⟩ := hcl
  iapply K $$ %y' %⟨hcl, trivial⟩
  rw [loadStack_exec, show (((e.i.fc.nlocals : Int) + (k : Int)) * 8) = (((e.i.fc.nlocals + k : Nat) : Int) * 8) by
    push_cast; rfl, hE]
  gw_close 40 hn hn'

set_option maxHeartbeats 8000000 in
/-- `LI(j, rd, v)` for a small `v`. -/
theorem w_li {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {rd : Nat} {v : Int}
    (hn : 30 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 rd)
    (h12 : y 12 = BitVec.ofInt 64 v) (hrd : rd < 32) (hv1 : -2 ^ 30 ≤ v) (hv2 : v ≤ 2 ^ 30)
    (hl : s.buf.length + 2 < 2 ^ 28) :
    ⊢ GSpec e Φ n &LI#64 y f s (LI rd v) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, -⟩ HW K
  gw_open 30 hn hn'
  have hti : (y 12).toInt = v := by
    rw [h12]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  iapply li_bin 0 (by omega) y f e.os Φ e.pm s.buf rd hc.r0 hc.r3 hc.sp e.hpm (by rw [hc.r10]; exact e.hj)
    hrd h11 (by rw [hti]; omega) (by omega) $$ Hc HR HΦ Hk Hos HS He HA [HJ]
  · rw [hc.r10]; iexact HJ
  iintro %y' %L %hcl Hk Hos HS He HA HJ
  obtain ⟨hcl, hE, -⟩ := hcl
  iapply K $$ %y' %⟨hcl, trivial⟩
  rw [← hti, hE]
  gw_close 30 hn hn'

set_option maxHeartbeats 8000000 in
theorem w_jtp {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {t : Nat}
    (hn : 24 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 t) (ht : t < 2 ^ 31)
    (hl : s.buf.length + 1 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ GSpec e Φ n &jump_to_pc#64 y f s (jumpToPc t) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, -⟩ HW K
  gw_open 24 hn hn'
  iapply jtp_bin (x := y) (ws := s.buf) (F := s.fix) hc.r0 hc.r3 hc.sp e.hpm (by rw [hc.r10]; exact e.hj)
    h11 ht hl hF $$ Hc HR HΦ Hk Hos HS He HA [HJ] [HX]
  · rw [hc.r10]; iexact HJ
  · rw [hc.r10]; iexact HX
  iintro %y' %hcl Hk Hos HS He HA HJ HX
  iapply K $$ %y' %⟨hcl, trivial⟩
  rw [exec_jumpToPc]
  gw_close 24 hn hn'

set_option maxHeartbeats 8000000 in
theorem w_forgetAll {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS}
    (hn : 2 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (hT : TL e.i s) :
    ⊢ GSpec e Φ n &forget_all#64 y f s forgetAll noRes := by
  unfold GSpec gP
  iintro #⟨Hc, -, -, #Hfi⟩ HW K
  ihave #Hnl := fnRo_nl $$ Hfi
  ihave #Hms := fnRo_ms $$ Hfi
  rw [← e.hfc]
  gw_open 2 hn hn'
  iapply forget_all_bin y f e.os Φ e.i s e.fp (.own 1) hc.r0 hc.sp (by rw [hc.r10]; exact e.hj) e.hfp
    hT.1 hT.2.2 $$ Hc Hnl Hms [Hfn] Hk Hos HS He HA [HJ HF HGd HT]
  · rw [hc.r10]; iexact Hfn
  · rw [hc.r10]; unfold jCore; iframe HJ HF HGd HT
  iintro Hfn %y' %hcl Hk Hos HS He HA HC
  iapply K $$ %y' %⟨hcl, trivial⟩
  rw [exec_forgetAll]
  unfold jCore; icases HC with ⟨HJ, HF, HGd, HT⟩
  unfold faState
  gw_close 2 hn hn'

end SafeJIT.Jit
