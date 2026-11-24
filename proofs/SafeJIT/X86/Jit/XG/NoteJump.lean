import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.LeafBase
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `note_jump` (`0x40b940`, `src/x86_64/jit.c`): proof of `note_jump_spec`. The loop over the
first `min(16, nlocals)` locals only reads `ltype`; the hint written to `nf[pc]` is not modeled
(`nf` is existential in `xjLoop`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `note_jump`, `0x40b940`–`0x40b9c8`. -/
def xgnjCode : List Byte :=
  [0x53, 0x48, 0x8b, 0x87, 0x68, 0x01, 0x00, 0x00, 0x48, 0x63, 0xf6, 0x41, 0xb8, 0x10, 0x00, 0x00,
   0x00, 0x48, 0x8d, 0x1c, 0xf0, 0x48, 0x8b, 0x07, 0x4c, 0x8b, 0x13, 0x8b, 0x40, 0x14, 0x44, 0x39,
   0xc0, 0x44, 0x0f, 0x4e, 0xc0, 0x85, 0xc0, 0x7e, 0x57, 0x4c, 0x8b, 0x9f, 0x50, 0x01, 0x00, 0x00,
   0x31, 0xc0, 0x45, 0x31, 0xc9, 0xeb, 0x12, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xc0, 0x01, 0x41, 0x39, 0xc0, 0x7e, 0x30, 0x8d, 0x0c, 0x85, 0x00, 0x00, 0x00, 0x00,
   0x4c, 0x89, 0xd2, 0x41, 0x0f, 0xb6, 0x3c, 0x03, 0x48, 0xd3, 0xea, 0x83, 0xe2, 0x0f, 0x48, 0x89,
   0xfe, 0x39, 0xd7, 0x74, 0x05, 0x83, 0xfa, 0x0f, 0x75, 0xd6, 0x48, 0xd3, 0xe6, 0x48, 0x83, 0xc0,
   0x01, 0x49, 0x09, 0xf1, 0x41, 0x39, 0xc0, 0x7f, 0xd0, 0x4c, 0x89, 0x0b, 0x5b, 0xc3, 0x66, 0x90,
   0x45, 0x31, 0xc9, 0x4c, 0x89, 0x0b, 0x5b, 0xc3]

/-- The registers the loop clobbers: `rax rcx rdx rsi rdi r9`. -/
def xgnjC (i : Nat) : Prop := i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6 ∨ i = 7 ∨ i = 9

variable [G : EngineGS]

theorem xgnjCode_code : textCode ⊢ codeAt 0x40b940#64 xgnjCode := textCode_code (by decide +kernel)

variable {E : CoPset} {Φ : Byte → IP}

/-- What the loop leaves: it exits at `0x40b9b9` with the registers outside `xgnjC` kept. -/
def xgnjK (E : CoPset) (Φ : Byte → IP) (G0 : Vector (BitVec 64) 16) (pl : Addr) (m : Nat) (L : List Byte) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b9b9#64 ∧ ∀ i, ¬ xgnjC i → (f' .GPR)[i]! = G0[i]!⌝ -∗
    mblock pl m L -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 4000000 in
theorem xgnj_t1 {G0 : Vector (BitVec 64) 16} {pl : Addr} {m M k : Nat} {L : List Byte} {f : Regs}
    (hM : M ≤ 16) (hk : k < M) (h8 : G0[8]!.setWidth 32 = BitVec.ofNat 32 M)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b9aa#64) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 k)
    (hG : ∀ i, ¬ xgnjC i → (f .GPR)[i]! = G0[i]!)
    (IH : ∀ f : Regs, k + 1 < M → Cfg f → f .RIP = 0x40b989#64 → (f .GPR)[0]! = BitVec.ofNat 64 (k + 1) →
      (∀ i, ¬ xgnjC i → (f .GPR)[i]! = G0[i]!) →
      ⊢ codeAt 0x40b940#64 xgnjCode -∗ mblock pl m L -∗ xgnjK E Φ G0 pl m L -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) :
    ⊢ codeAt 0x40b940#64 xgnjCode -∗ mblock pl m L -∗ xgnjK E Φ G0 pl m L -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hl K
  generalize hG0 : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  xstep Hc
  have g8 : gpr32 f 8 = BitVec.ofNat 32 M := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hG 8 (by simp [xgnjC])]; exact h8
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (k + 1) := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [g8, g0] at hzf hsf hof
  xstep Hc
  have hk : ∀ i, ¬ xgnjC i → (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have hi' : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 9 := by unfold xgnjC at hi; omega
    rw [hgpr]
    simp (disch := omega) only [vector_set!_getElem!_ne]
    exact hG i hi
  split at hrip
  · rename_i hjg
    rw [xgl_jg (by omega) (by omega)] at hjg
    iapply (IH f hjg hcfg hrip ?_ hk) $$ Hc Hl K
    rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp
  · unfold xgnjK
    iapply K $$ %f %⟨hcfg, hrip, hk⟩ Hl

set_option maxHeartbeats 4000000 in
theorem xgnj_t2 {G0 : Vector (BitVec 64) 16} {pl : Addr} {m M k : Nat} {L : List Byte} {f : Regs}
    (hM : M ≤ 16) (hk : k < M) (h8 : G0[8]!.setWidth 32 = BitVec.ofNat 32 M)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b980#64) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 k)
    (hG : ∀ i, ¬ xgnjC i → (f .GPR)[i]! = G0[i]!)
    (IH : ∀ f : Regs, k + 1 < M → Cfg f → f .RIP = 0x40b989#64 → (f .GPR)[0]! = BitVec.ofNat 64 (k + 1) →
      (∀ i, ¬ xgnjC i → (f .GPR)[i]! = G0[i]!) →
      ⊢ codeAt 0x40b940#64 xgnjCode -∗ mblock pl m L -∗ xgnjK E Φ G0 pl m L -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) :
    ⊢ codeAt 0x40b940#64 xgnjCode -∗ mblock pl m L -∗ xgnjK E Φ G0 pl m L -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hl K
  generalize hG0 : f .GPR = Gr at *
  xstep Hc
  have g8 : gpr32 f 8 = BitVec.ofNat 32 M := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hG 8 (by simp [xgnjC])]; exact h8
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (k + 1) := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [g8, g0] at hzf hsf hof
  xstep Hc
  have hk : ∀ i, ¬ xgnjC i → (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have hi' : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 9 := by unfold xgnjC at hi; omega
    rw [hgpr]
    simp (disch := omega) only [vector_set!_getElem!_ne]
    exact hG i hi
  split at hrip
  · unfold xgnjK
    iapply K $$ %f %⟨hcfg, hrip, hk⟩ Hl
  · rename_i hjg
    have hlt := (xgl_jg (by omega) (by omega)).1 (xgl_nle hjg)
    iapply (IH f hlt hcfg hrip ?_ hk) $$ Hc Hl K
    rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp

set_option maxHeartbeats 4000000 in
/-- The loop (`0x40b989`): `k` is the index of the local, `d + 1` locals are left. -/
theorem xgnj_loop {G0 : Vector (BitVec 64) 16} {pl : Addr} {m M : Nat} {L : List Byte}
    (hM : M ≤ 16) (hML : M ≤ L.length) (h8 : G0[8]!.setWidth 32 = BitVec.ofNat 32 M) (h11 : G0[11]! = pl) :
    ∀ (d k : Nat) (f : Regs), M = k + d + 1 → Cfg f → f .RIP = 0x40b989#64 →
      (f .GPR)[0]! = BitVec.ofNat 64 k → (∀ i, ¬ xgnjC i → (f .GPR)[i]! = G0[i]!) →
      ⊢ codeAt 0x40b940#64 xgnjCode -∗ mblock pl m L -∗ xgnjK E Φ G0 pl m L -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro k f hMk hcfg hrip h0 hG
    have IH : ∀ f : Regs, k + 1 < M → Cfg f → f .RIP = 0x40b989#64 → (f .GPR)[0]! = BitVec.ofNat 64 (k + 1) →
        (∀ i, ¬ xgnjC i → (f .GPR)[i]! = G0[i]!) →
        ⊢ codeAt 0x40b940#64 xgnjCode -∗ mblock pl m L -∗ xgnjK E Φ G0 pl m L -∗
          WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
      first
        | (intro f h; exfalso; omega)
        | (intro f _; exact ih (k + 1) f (by omega))
    iintro #Hc Hl K
    generalize hG0 : f .GPR = Gr at *
    xstep Hc
    xstep Hc
    ihave ⟨P, Kb⟩ := xg_mset8 (k := k) (by omega) $$ Hl
    rw [ptsN_eq_bytes 1 (pl + BitVec.ofNat 64 k)]
    have hadr : Gr[11]! + Gr[0]! = pl + BitVec.ofNat 64 k := by
      rw [hG 11 (by simp [xgnjC]), h11, h0]
    xstep Hc with P (v := (L[k] : BitVec (8 * 1)))
    all_goals try (rw [hadr])
    all_goals try pside
    ihave P := ptsN_of_bytes $$ P
    ihave Hl := Kb $$ %(L[k] : BitVec (8 * 1)) P
    rw [show L.set k (L[k] : BitVec (8 * 1)) = L from List.set_getElem_self _]
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have hk : ∀ i, ¬ xgnjC i → (f .GPR)[i]! = G0[i]! := by
      intro i hi
      have hi' : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 9 := by unfold xgnjC at hi; omega
      rw [hgpr]
      simp (disch := omega) only [vector_set!_getElem!_ne]
      exact hG i hi
    have hk0 : (f .GPR)[0]! = BitVec.ofNat 64 k := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h0
    split at hrip
    · iapply (xgnj_t1 (M := M) hM (by omega) h8 hcfg hrip hk0 hk IH) $$ Hc Hl K
    · clear hgpr
      generalize hG1 : f .GPR = G1 at *
      xstep Hc
      xstep Hc
      have hk' : ∀ i, ¬ xgnjC i → (f .GPR)[i]! = G0[i]! := by intro i hi; rw [hgpr]; exact hk i hi
      have hk0' : (f .GPR)[0]! = BitVec.ofNat 64 k := by rw [hgpr]; exact hk0
      split at hrip
      · iapply (xgnj_t2 (M := M) hM (by omega) h8 hcfg hrip hk0' hk' IH) $$ Hc Hl K
      · iapply (xgnj_t1 (M := M) hM (by omega) h8 hcfg hrip hk0' hk' IH) $$ Hc Hl K

set_option maxHeartbeats 4000000 in
/-- The epilogue `mov %r9,(%rbx); pop %rbx; ret` (at `0x40b9b9` and `0x40b9c3`). -/
theorem xgnj_ret {e : XGEnv} {n : Nat} {sp ra : Addr} {dq : DFrac} {pm : Perm} {Gr : Vector (BitVec 64) 16}
    {s : Jit.JS} {a : Addr} {w0 : BitVec 64} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40b9b9#64 ∨ f .RIP = 0x40b9c3#64) (h3 : (f .GPR)[3]! = a) (h4 : (f .GPR)[4]! = sp - 8)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40b940#64 xgnjCode -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp s)) -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN a (.own 1) rwPerm 8 w0 -∗
      (∀ w, ptsN a (.own 1) rwPerm 8 w -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[3]! -∗ xgW e n sp s) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hr Hk P1 Pa C
  generalize hG0 : f .GPR = Gr0 at *
  rw [ptsN_eq_bytes 8 a, ptsN_eq_bytes 8 (sp - 8)]
  rcases hrip with hrip | hrip
  all_goals
    xstep Hc with Pa writes (bytesOf 8 Gr0[9]!)
    all_goals try (rw [h3])
    all_goals try mside
    xstep Hc with P1 (v := Gr[3]!)
    all_goals try (rw [h4])
    all_goals try mside
    have g4 : (f .GPR)[4]! = sp := by xreg; rw [h4]; bv_omega
    have gk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      by_cases h3' : i = 3
      · subst h3'; xreg
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h3'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4)]
      exact hk i hi h3'
    clear hgpr
    generalize hGc : f .GPR = Gc at *
    xstep Hc with Hr (v := ra)
    all_goals try (rw [g4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), gk i hi]
    iapply Hk $$ %f %hret [-Hr] Hr
    isplitr
    · ipureintro; trivial
    ihave Pa := ptsN_of_bytes $$ Pa
    iapply C $$ %_ Pa P1

set_option maxHeartbeats 16000000 in
spec_holds note_jump_spec := by
  unfold XGSpec XGSpecR
  rw [show Jit.jexec (pure () : Jit.JM Unit) e.i s = ((), s) from rfl]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40b940#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal ⊢
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgnjCode_code) $$ HP
  ihave #Pnl := gP_nl $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 1 (by omega) $$ HW
  ihave ⟨⟨%w1, P1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 1) = sp - 8 by rfl]
  ihave ⟨%h8, Hs0, Hos, HS, Hfn, HL, Hfb, HV, %ht⟩ := xgl_open $$ HW
  ihave ⟨HT, KT⟩ := xgl_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold xjLoop
  icases HL with ⟨%nf, %fl, %⟨hnfl, hhd⟩, L1, L2, L3, L4, L5, L6, L7⟩
  have hpcn : pc < nf.length := by rw [hnfl]; exact hpc
  ihave ⟨Pnf, Knf⟩ := xgl_mset64 hpcn $$ L4
  have hlen := e.hlen
  have hnl := e.hnl
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 8) w1]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- mov 0x168(rdi),rax
  rw [ptsN_eq_bytes 8 (e.j + 360#64)]
  xstep Hc with L3 (v := e.nfp)
  all_goals try (rw [h7])
  all_goals try mside
  have g6 : gpr32 f 6 = BitVec.ofNat 32 pc := by simp only [gpr32]; xreg; exact h6
  xstep Hc
  rw [g6, cs_sext_ofNat (by omega)] at hgpr
  xstep Hc
  xstep Hc
  have r3 : (f .GPR)[3]! = e.nfp + BitVec.ofNat 64 (8 * pc) := by
    xreg; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  rw [ptsN_eq_bytes 8 e.j]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [h7])
  all_goals try mside
  have hadr : e.nfp + BitVec.ofNat 64 pc <<< 3#2 = e.nfp + BitVec.ofNat 64 (8 * pc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  rw [ptsN_eq_bytes 8 (e.nfp + BitVec.ofNat 64 (8 * pc))]
  xstep Hc with Pnf (v := nf[pc])
  all_goals try (rw [hadr])
  all_goals try mside
  rw [ptsN_eq_bytes 4 (e.fp + 20#64)]
  xstep Hc with Pnl (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try pside
  have c0 : gpr32 f 0 = BitVec.ofNat 32 e.fi.fc.nlocals := by
    simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp
  have c8 : gpr32 f 8 = BitVec.ofNat 32 16 := by simp only [gpr32]; xreg; rfl
  xstep Hc
  have c0' : gpr32 f 0 = BitVec.ofNat 32 e.fi.fc.nlocals := by
    simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp
  have c8' : gpr32 f 8 = BitVec.ofNat 32 16 := by simp only [gpr32]; xreg; rfl
  rw [c0, c8] at hzf hsf hof
  xstep Hc
  rw [c0', c8'] at hgpr
  simp only [xgl_le_iff (show e.fi.fc.nlocals < 2 ^ 28 by omega) (show 16 < 2 ^ 28 by omega)] at hgpr
  rw [show (if e.fi.fc.nlocals ≤ 16 then BitVec.ofNat 32 e.fi.fc.nlocals else BitVec.ofNat 32 16) =
    BitVec.ofNat 32 (min e.fi.fc.nlocals 16) by split <;> (congr 1; omega)] at hgpr
  have g0 : gpr32 f 0 = BitVec.ofNat 32 e.fi.fc.nlocals := by
    simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [g0] at hzf hsf
  xstep Hc
  ihave P1 := ptsN_of_bytes $$ P1
  ihave Pnf := ptsN_of_bytes $$ Pnf
  ihave C : (ptsN (e.j + 336#64) (.own 1) rwPerm 8 pl ∗
      mblock pl s.ltype.length (List.map (BitVec.ofNat 8) s.ltype)) -∗
      ∀ w, ptsN (e.nfp + BitVec.ofNat 64 (8 * pc)) (.own 1) rwPerm 8 w -∗
        ptsN (sp - 8) (.own 1) rwPerm 8 Gr[3]! -∗ xgW e n sp s $$
      [Hs0 Hos KT Pps Ppq Ms Mq L1 L2 L3 L5 L6 L7 Knf Hfn Hfb HV]
  · iintro ⟨Ppl, Ml⟩ %w Pw P1
    ihave Hnf := Knf $$ %w Pw
    ihave HS := KT $$ [Pps Ppq Ppl Ms Mq Ml]
    · iexists ps, pq, pl
      iframe Pps Ppq Ppl Ms Mq Ml
      ipureintro; exact hinv
    ihave L3 := ptsN_of_bytes $$ L3
    ihave Hfn := ptsN_of_bytes $$ Hfn
    ihave HL : xjLoop e s.head $$ [L1 L2 L3 Hnf L5 L6 L7]
    · unfold xjLoop
      iexists nf.set pc w, fl
      rw [List.length_set]
      iframe L1 L2 L3 Hnf L5 L6 L7
      ipureintro; exact ⟨hnfl, hhd⟩
    ihave HW := xgl_close (e := e) (n := n - 1) (sp := sp - 8) (s := s) $$ [Hs0 Hos HS Hfn HL Hfb HV]
    · iframe Hs0 Hos HS Hfn HL Hfb HV
      isplitr
      · ipureintro; exact h8
      ipureintro; exact ht
    iapply (xgW_pop (e := e) (sp := sp) (n := n) (s := s) 1 (by omega) (by omega))
    rw [show sp - BitVec.ofNat 64 (8 * 1) = sp - 8 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    iapply slots_zero
  have hk3 : (f .GPR)[3]! = e.nfp + BitVec.ofNat 64 (8 * pc) := by xreg; exact hadr
  have hk4 : (f .GPR)[4]! = sp - 8 := by xreg; rw [hsp]
  have hkc : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3
    have hi' := hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | (simp (disch := decide) only [vector_set!_getElem!_ne])
  have hk7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have hk8 : (f .GPR)[8]! = BitVec.setWidth 64 (BitVec.ofNat 32 (min e.fi.fc.nlocals 16)) := by xreg
  clear hgpr
  generalize hGf : f .GPR = Gf at *
  split at hrip
  · -- `nlocals = 0`: xor %r9d,%r9d
    xstep Hc
    iapply (xgnj_ret (e := e) (n := n) (s := s) hcfg (.inr hrip) (by xreg; exact hk3)
      (by xreg; exact hk4) (fun i hi h3 => by
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by rintro rfl; simp [calleeSaved] at hi)]; exact hkc i hi h3)
      hpm) $$ Hc Hr Hk P1 Pnf [C Ppl Ml]
    iapply C $$ [Ppl Ml]
    iframe Ppl Ml
  · rename_i hjle
    have hnl0 : e.fi.fc.nlocals ≠ 0 := by
      intro h0; apply hjle; left; simp [h0]
    -- mov 0x150(%rdi),%r11; xor %eax,%eax; xor %r9d,%r9d; jmp
    rw [ptsN_eq_bytes 8 (e.j + 336#64)]
    xstep Hc with Ppl (v := pl)
    all_goals try (rw [hk7])
    all_goals try mside
    xstep Hc
    xstep Hc
    xstep Hc
    have f3 : (f .GPR)[3]! = e.nfp + BitVec.ofNat 64 (8 * pc) := by xreg; exact hk3
    have f4 : (f .GPR)[4]! = sp - 8 := by xreg; exact hk4
    have fk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3
      have hi' : i ≠ 0 ∧ i ≠ 9 ∧ i ≠ 11 := by simp [calleeSaved] at hi; omega
      rw [hgpr]
      simp (disch := omega) only [vector_set!_getElem!_ne]
      exact hkc i hi h3
    have f8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 (min e.fi.fc.nlocals 16) := by
      xreg; rw [hk8]; apply BitVec.eq_of_toNat_eq; simp
    have f11 : (f .GPR)[11]! = pl := by xreg
    have f0 : (f .GPR)[0]! = BitVec.ofNat 64 0 := by xreg
    have hML : min e.fi.fc.nlocals 16 ≤ (List.map (BitVec.ofNat 8) s.ltype).length := by
      rw [List.length_map, ht.2.2.1, e.hfc]; omega
    iapply (xgnj_loop (E := E) (Φ := Φ) (G0 := f .GPR) (m := s.ltype.length) (by omega) hML f8 f11
      (min e.fi.fc.nlocals 16 - 1) 0 f (by omega) hcfg hrip f0 (fun _ _ => rfl)) $$ Hc Ml
    unfold xgnjK
    iintro %f' %⟨hcfg', hrip', hG'⟩ Ml
    have hnc : ∀ i ∈ calleeSaved, ¬ xgnjC i := by
      intro i hi; simp [calleeSaved] at hi; unfold xgnjC; omega
    iapply (xgnj_ret (e := e) (n := n) (s := s) hcfg' (.inl hrip')
      (by rw [hG' 3 (hnc 3 (by simp [calleeSaved]))]; exact f3)
      (by rw [hG' 4 (by unfold xgnjC; omega)]; exact f4)
      (fun i hi h3 => by rw [hG' i (hnc i hi)]; exact fk i hi h3) hpm) $$ Hc Hr Hk P1 Pnf [C Ppl Ml]
    iapply C $$ [Ppl Ml]
    iframe Ppl Ml

end SafeJIT.X86.Sep
