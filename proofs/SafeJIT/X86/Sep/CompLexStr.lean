/-
`lex`'s string literals (`0x40170f`): count the characters up to the end of the line, `xmalloc` a
buffer for them, decode the escapes into it up to the closing quote, and finish with a kind-2
token (`0x40186f`); a line or source end first is `syntax_error("unterminated string")`
(`0x4018ad`).
-/
import SafeJIT.X86.Sep.CompLexPunct
import SafeJIT.X86.Sep.Intf.Runtime

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def usA : List Byte := cMsg "unterminated string"

theorem us_ro : RoHas 0x41801a#64 (usA ++ [0]) := by decide +kernel

theorem lx_sext {c : Nat} (h : c < 2 ^ 31) : (BitVec.ofNat 32 c).signExtend 64 = BitVec.ofNat 64 c := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem lx_take_set {l : List Byte} {n : Nat} (h : n < l.length) (b : Byte) :
    (l.set n b).take (n + 1) = l.take n ++ [b] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_set, List.getElem_append]
    by_cases e : i = n
    · subst e; simp; intro h'; omega
    · have : i < n := by simp at h1; omega
      simp [Ne.symm e]; intro h'; omega

set_option maxRecDepth 100000 in
theorem lx_dec1 {b : BitVec 64} {k : Nat} :
    b + BitVec.ofNat 64 (k + 1) + 18446744073709551615#64 = b + BitVec.ofNat 64 k := by
  bv_omega

theorem lx_w32 {x : Nat} : (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x4018ad`: `syntax_error("unterminated string")`. -/
theorem lx_us {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4018ad#64) (hP : LInv G0 (f .GPR))
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) :
    ⊢ codeAt 0x401430#64 lexCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ lxFr E Φ ra dq' pm' fa src bs G0 -∗
      cpVarsF fa -∗ rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ HF HV HW
  ihave Hpm := lx_pm' $$ HC
  icases Hpm with %hpm
  ihave #Hu := lx_ro us_ro $$ HC
  have h4 := hP.h4
  generalize hG : f .GPR = Gr at *
  ihave ⟨Hs, -, -⟩ := lx_fr_open $$ HF
  ihave ⟨Hs, Hr⟩ := (slots_split (b := G0[4]! - 96) 224 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w3]
  xstep Hc
  xstep Hc
  have hs : (f .GPR)[4]! = G0[4]! - 88 := by kept h4
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4018b9#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> rw [h4] <;> bv_omega
  have c7 : (f .GPR)[7]! = 0x41801a#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := syntax_error_spec (E := E) (Φ := Φ) (pm := pm) (pf := pm) (dqf := .discard)
    (fs := usA) (args := []) (ss := []) (fa := fa) (fn := fn) hcfg hrip
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hpm (by decide) (by decide)
    (fun R _ => by
      have := (lx_vaF_lits usA (by decide) (VaF.nil ⟨8, 48, 0⟩ []) : VaF R [] (usA ++ []) ⟨8, 48, 0⟩ [])
      simpa using this)
    ⟨_, by simpa using FmtS.lits usA (by decide) (FmtS.nil []), by decide⟩
  rw [c4, c7] at M
  ihave Hs := slots_mv (b := G0[4]! - 96 - 1792) (by bv_omega) $$ Hs
  iapply M $$ HC HV Hs HW Hu [] HΦ
  simp only [strsAt]; iempintro

/-- `lex`'s string body: `lxBody` with the buffer `L` at `buf`. -/
abbrev lxSB (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (f : Regs) (i : Nat) (ln : BitVec 32) (buf : Addr) (L : List Byte) : IP :=
  iprop(codeAt 0x401430#64 lexCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
    lxFr E Φ ra dq' pm' fa src bs G0 -∗ tokW G0[7]! -∗ cpVarsF fa -∗ rtWorld -∗
    lxAt G0[6]! src bs i ln -∗ bytesAt buf rwPerm L -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40186f`: the closing quote at `src + i`, after `c` decoded bytes: terminate the buffer and
store the kind-2 token. -/
theorem lx_sfin (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40186f#64)
    (hP : LInv G0 (f .GPR)) {o i c : Nat} {ln : BitVec 32} {buf : Addr} {L : List Byte}
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln)
    (h6 : (f .GPR)[6]! = buf) (h0 : (f .GPR)[0]! = src + BitVec.ofNat 64 i)
    (h1 : gpr32 f 1 = BitVec.ofNat 32 c) (hc : c < L.length) (hci : c + o + 1 ≤ i)
    (hi : i < bs.length) (hbs : bs.length ≤ 2 ^ 30) :
    ⊢ lxSB E Φ ra dq' pm' pm fa fn src bs G0 f i ln buf L := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL Hb
  have h12 := hP.h12
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13 h1
  iunfold lxAt at HL
  icases HL with ⟨%hil, Hpos, Hln⟩
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  xstep Hc
  have e1 := hgpr
  xstep Hc
  xstep Hc
  have e2 := hgpr
  xstep Hc with Hpos writes (bytesOf 8 (src + BitVec.ofNat 64 (i + 1)))
  all_goals try (rw [h0, lx_addN]; wside8 h12)
  all_goals try wside8 h12
  have g1 : gpr32 f 1 = BitVec.ofNat 32 c := by simp only [gpr32]; kept h1
  xstep Hc
  have hc31 : c < 2 ^ 31 := by omega
  xstep Hc with Hb writes (L.set c 0)
  all_goals try rw [g1, lx_sext hc31, h6]
  all_goals try exact (huser c hc).canonical
  all_goals try exact hdat.readable hfit rfl hc
  all_goals try exact hdat.writable hfit rfl hc
  all_goals try exact writes_store1 hc _
  all_goals try exact hdat.store1 (by omega) hc _
  xstep Hc with Hpos (v := src + BitVec.ofNat 64 (i + 1))
  all_goals try rw [h12]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.lxLoad8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  ihave Hpos := ptsN_of_bytes $$ Hpos
  ihave ⟨HB, -⟩ := (bytesQ_split (L.set c 0) (c + 1) buf).1 $$ Hb
  rw [lx_take_set hc]
  imod bytesQ_persist _ _ _ $$ HB with #HB
  iapply (lx_fin (tk := ⟨2#32, o, i + 1 - o, ln, 0#64, buf, L.take c⟩) (o := i + 1) (ln := ln)
    hpr' hcfg hrip (by linv hP) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨(by simp; omega), (by simp; omega)⟩)
    $$ Hc HF HT HV HW [Hpos Hln]
  · simp (disch := decide) only [gpr32, hgpr, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self,
      lx_sw32]
    rw [h5, lx_sub32 (by omega : o ≤ i + 1)]
  · simp (disch := decide) only [gpr32, hgpr, e4, e3, e2, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    rfl
  · simp (disch := decide) only [hgpr, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  · simp (disch := decide) only [gpr32, hgpr, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self,
      h13]
  · simp (disch := decide) only [hgpr, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self, h6]
  · simp (disch := decide) only [gpr32, hgpr, e4, e3, vector_set!_getElem!_ne,
      vector_set!_getElem!_self, h1, List.length_take]
    rw [Nat.min_eq_left (by omega)]
  · rw [hzmm]; simp (disch := decide) only [vector_set!_getElem!_self, lx_zmm0]
  · iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; omega
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln
  iright; iexact HB

/-- The registers the string loop keeps: `lex`'s, RBP = the token start `src + o`, RBX = the
quote `q`, RSI = the buffer, R8 = `'\n'`, R9 = `'\t'`, R13D = the line. -/
structure LSReg (G0 : Vector (BitVec 64) 16) (src : Addr) (o : Nat) (ln : BitVec 32) (q : Byte)
    (buf : Addr) (G : Vector (BitVec 64) 16) : Prop where
  inv : LInv G0 G
  h3 : G[3]! = q.setWidth 64
  h5 : G[5]! = src + BitVec.ofNat 64 o
  h6 : G[6]! = buf
  h8 : G[8]! = 10#64
  h9 : G[9]! = 9#64
  h13 : G[13]!.setWidth 32 = ln

theorem LSReg.set {src : Addr} {o : Nat} {ln : BitVec 32} {q : Byte} {buf : Addr}
    {G : Vector (BitVec 64) 16} {i : Nat} {v : BitVec 64} (h : LSReg G0 src o ln q buf G)
    (hi : i ∈ [0, 1, 2, 7, 10, 11, 15] := by decide) : LSReg G0 src o ln q buf (G.set! i v) := by
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [vector_set!_getElem!_ne _ _ _ _ (by omega)]
    first | exact h.inv.h4 | exact h.inv.h12 | exact h.inv.h14 | exact h.h3 | exact h.h5 | exact h.h6 | exact h.h8 | exact h.h9 | exact h.h13

set_option hygiene false in
/-- Prove `LSReg … (f .GPR)` from `hgpr` and `hR` after steps writing other registers. -/
macro "lsreg" hR:term : tactic => `(tactic| (
  rw [hgpr]; repeat (first | refine LSReg.set ?_ | exact $hR)))

/-- The loop head `0x40179b` at `src + i` (its byte in EDX), after `k` decoded bytes
(RCX = `k + 1`). -/
def lxSLAt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (o n : Nat) (ln : BitVec 32) (q : Byte) (buf : Addr) (i k : Nat) : Prop :=
  ∀ (f : Regs) (L : List Byte), Cfg f → f .RIP = 0x40179b#64 → LSReg G0 src o ln q buf (f .GPR) →
    (f .GPR)[0]! = src + BitVec.ofNat 64 i → (f .GPR)[2]! = ((bs ++ [0]).getD i 0).setWidth 64 →
    (f .GPR)[1]! = BitVec.ofNat 64 (k + 1) → k + o + 1 ≤ i → i ≤ o + n + 1 → L.length = n + 1 →
    ⊢ lxSB E Φ ra dq' pm' pm fa fn src bs G0 f i ln buf L

/-- The store `0x401780` of the `k`-th decoded byte (in DL), the lexer at `src + i`. -/
def lxSWAt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (o n : Nat) (ln : BitVec 32) (q : Byte) (buf : Addr) (i k : Nat) : Prop :=
  ∀ (f : Regs) (L : List Byte), Cfg f → f .RIP = 0x401780#64 → LSReg G0 src o ln q buf (f .GPR) →
    (f .GPR)[1]! = BitVec.ofNat 64 (k + 1) → k + o + 2 ≤ i → i ≤ o + n + 1 → L.length = n + 1 →
    ⊢ lxSB E Φ ra dq' pm' pm fa fn src bs G0 f i ln buf L

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401780`: store the decoded byte; the closing quote finishes, anything else loops. -/
theorem lx_sw (hpr' : pm'.r = true) {o n : Nat} {ln : BitVec 32} {q : Byte} {buf : Addr} {i k : Nat}
    (hq0 : q ≠ 0) (hbs : bs.length ≤ 2 ^ 30) (hn : o + n + 1 ≤ bs.length)
    (hnext : lxSLAt E Φ ra dq' pm' pm fa fn src bs G0 o n ln q buf i (k + 1)) :
    lxSWAt E Φ ra dq' pm' pm fa fn src bs G0 o n ln q buf i k := by
  intro f L hcfg hrip hR h1 hki hin hL
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL Hb
  have h12 := hR.inv.h12
  generalize hG : f .GPR = Gr at *
  iunfold lxAt at HL
  icases HL with ⟨%hil, Hpos, Hln⟩
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  have hk : k < L.length := by omega
  have ea : Gr[6]! + Gr[1]! + 18446744073709551615#64 = buf + BitVec.ofNat 64 k := by
    rw [hR.h6, h1, lx_dec1]
  xstep Hc with Hb writes (L.set k (BitVec.setWidth 8 Gr[2]!))
  all_goals try rw [ea]
  all_goals try exact (huser k hk).canonical
  all_goals try exact hdat.readable hfit rfl hk
  all_goals try exact hdat.writable hfit rfl hk
  all_goals try exact writes_store1 hk _
  all_goals try exact hdat.store1 (by omega) hk _
  xstep Hc with Hpos (v := src + BitVec.ofNat 64 i)
  all_goals try rw [h12]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.lxLoad8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD i 0)
  all_goals try exact (huser i (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  generalize hv : (bs ++ [0]).getD i 0 = c at *
  have e3 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc
    rw [hR.h3] at hc
    have hcq : c = q := by revert hc; bv_decide
    have hi : i < bs.length := lb_lt (by omega) (by rw [hv, hcq]; exact hq0)
    ihave Hpos := ptsN_of_bytes $$ Hpos
    iapply (lx_sfin (o := o) (i := i) (c := k + 1) (ln := ln) (buf := buf) hpr' hcfg hrip (by linv hR.inv) (by kept hR.h5)
      (by simp only [gpr32]; kept hR.h13) (by kept hR.h6)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
          rw [h1, lx_w32])
      (by simp; omega) (by omega) hi hbs) $$ Hc HC HΦ Hsrc HF HT HV HW [Hpos Hln] Hb
    iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; omega
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln
  rename_i hc
  xstep Hc
  ihave Hpos := ptsN_of_bytes $$ Hpos
  iapply (hnext f (L.set k (BitVec.setWidth 8 Gr[2]!)) hcfg hrip (by lsreg hR)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr, ← hv]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [h1, BitVec.ofNat_add (k + 1) 1])
    (by omega) hin (by simp [hL])) $$ Hc HC HΦ Hsrc HF HT HV HW [Hpos Hln] Hb
  iunfold lxAt; isplitr [Hpos Hln]
  · ipureintro; exact hil
  isplitl [Hpos]
  · iexact Hpos
  · iexact Hln

set_option hygiene false in
/-- Close a branch at `0x401780` with `hW`. -/
macro "lx_gow" hW:term : tactic => `(tactic| (
  ihave Hpos := ptsN_of_bytes $$ Hpos
  iapply ($hW f L hcfg hrip (by lsreg hR) (by kept h1) (by omega) (by omega) hL)
    $$ Hc HC HΦ Hsrc HF HT HV HW [Hpos Hln] Hb
  iunfold lxAt; isplitr [Hpos Hln]
  · ipureintro; omega
  isplitl [Hpos]
  · iexact Hpos
  · iexact Hln))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40179b`: a line or source end is unterminated; otherwise advance past the byte, decoding a
backslash escape. -/
theorem lx_sl {o n : Nat} {ln : BitVec 32} {q : Byte} {buf : Addr} {i k : Nat}
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) (hn : o + n + 1 ≤ bs.length)
    (hterm : (bs ++ [0]).getD (o + n + 1) 0 = 0 ∨ (bs ++ [0]).getD (o + n + 1) 0 = 10)
    (hW1 : lxSWAt E Φ ra dq' pm' pm fa fn src bs G0 o n ln q buf (i + 1) k)
    (hW2 : lxSWAt E Φ ra dq' pm' pm fa fn src bs G0 o n ln q buf (i + 2) k) :
    lxSLAt E Φ ra dq' pm' pm fa fn src bs G0 o n ln q buf i k := by
  intro f L hcfg hrip hR h0 h2 h1 hki hin hL
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL Hb
  have h12 := hR.inv.h12
  generalize hG : f .GPR = Gr at *
  generalize hv : (bs ++ [0]).getD i 0 = c at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_us hcfg hrip (by linv hR.inv) hal hsl $$ Hc HC HΦ HF HV HW
  rename_i hc1
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_us hcfg hrip (by linv hR.inv) hal hsl $$ Hc HC HΦ HF HV HW
  rename_i hc2
  simp (disch := decide) only [h2] at hc1 hc2
  have hc0 : c ≠ 0 := by intro h; subst h; revert hc1; decide
  have hc10 : c ≠ 10 := by intro h; subst h; revert hc2; decide
  have hii : i ≤ o + n := by
    rcases Nat.lt_or_eq_of_le hin with h | h
    · omega
    · subst h; rcases hterm with h | h <;> simp_all
  have hib : i < bs.length := lb_lt (by omega) (by rw [hv]; exact hc0)
  iunfold lxAt at HL
  icases HL with ⟨%hil, Hpos, Hln⟩
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  xstep Hc
  have e1 := hgpr
  xstep Hc with Hpos writes (bytesOf 8 (src + BitVec.ofNat 64 (i + 1)))
  all_goals try (rw [h0, lx_addN]; wside8 h12)
  all_goals try wside8 h12
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := c)
  all_goals try rw [h0]
  all_goals try rw [← hv]
  all_goals try exact (huser i (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  xstep Hc
  xstep Hc
  split at hrip
  · lx_gow hW1
  rename_i hc3
  have ha1 : Gr[0]! + 1#64 = src + BitVec.ofNat 64 (i + 1) := by rw [h0, lx_addN]
  xstep Hc with Hs (v := (bs ++ [0]).getD (i + 1) 0)
  all_goals try rw [ha1]
  all_goals try exact (huser (i + 1) (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  generalize hv1 : (bs ++ [0]).getD (i + 1) 0 = d at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_us hcfg hrip (by linv hR.inv) hal hsl $$ Hc HC HΦ HF HV HW
  rename_i hd1
  xstep Hc
  xstep Hc
  split at hrip
  · iapply lx_us hcfg hrip (by linv hR.inv) hal hsl $$ Hc HC HΦ HF HV HW
  rename_i hd2
  have hd0 : d ≠ 0 := by intro h; subst h; revert hd1; decide
  have hd10 : d ≠ 10 := by intro h; subst h; revert hd2; decide
  have hi1 : i + 1 ≤ o + n := by
    rcases Nat.lt_or_eq_of_le (show i + 1 ≤ o + n + 1 by omega) with h | h
    · omega
    · rw [h] at hv1; rcases hterm with h | h <;> simp_all
  xstep Hc
  xstep Hc with Hpos writes (bytesOf 8 (src + BitVec.ofNat 64 (i + 2)))
  all_goals try (rw [h0, lx_addN]; wside8 h12)
  all_goals try wside8 h12
  xstep Hc with Hs (v := d)
  all_goals try rw [ha1]
  all_goals try rw [← hv1]
  all_goals try exact (huser (i + 1) (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    xstep Hc
    lx_gow hW2
  xstep Hc
  split at hrip
  · xstep Hc
    xstep Hc
    xstep Hc
    lx_gow hW2
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    xstep Hc
    lx_gow hW2
  xstep Hc
  xstep Hc
  xstep Hc
  lx_gow hW2

theorem lx_sl_vac {o n : Nat} {ln : BitVec 32} {q : Byte} {buf : Addr} {i k : Nat}
    (h : o + n + 1 < i) : lxSLAt E Φ ra dq' pm' pm fa fn src bs G0 o n ln q buf i k := by
  intro _ _ _ _ _ _ _ _ _ hin; omega

/-- The string loop, from every position. -/
theorem lx_sloop (hpr' : pm'.r = true) {o n : Nat} {ln : BitVec 32} {q : Byte} {buf : Addr}
    (hq0 : q ≠ 0) (hbs : bs.length ≤ 2 ^ 30) (hn : o + n + 1 ≤ bs.length)
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat)
    (hterm : (bs ++ [0]).getD (o + n + 1) 0 = 0 ∨ (bs ++ [0]).getD (o + n + 1) 0 = 10) :
    ∀ d i, o + n + 2 ≤ i + d → (∀ k, lxSLAt E Φ ra dq' pm' pm fa fn src bs G0 o n ln q buf i k) ∧
      (∀ k, lxSLAt E Φ ra dq' pm' pm fa fn src bs G0 o n ln q buf (i + 1) k) := by
  intro d
  induction d with
  | zero => intro i hi; exact ⟨fun _ => lx_sl_vac (by omega), fun _ => lx_sl_vac (by omega)⟩
  | succ d ih =>
    intro i hi
    obtain ⟨h1, h2⟩ := ih (i + 1) (by omega)
    exact ⟨fun k => lx_sl hal hsl hn hterm (lx_sw hpr' hq0 hbs hn (h1 (k + 1)))
      (lx_sw hpr' hq0 hbs hn (h2 (k + 1))), h1⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40174d`: `xmalloc(n + 1)` the buffer, then an immediately closing quote finishes and
anything else enters the loop. -/
theorem lx_sx (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40174d#64)
    (hP : LInv G0 (f .GPR)) {o n : Nat} {ln : BitVec 32} {q : Byte}
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hq0 : q ≠ 0) (hn : o + n + 1 ≤ bs.length)
    (hterm : (bs ++ [0]).getD (o + n + 1) 0 = 0 ∨ (bs ++ [0]).getD (o + n + 1) 0 = 10)
    (h3 : (f .GPR)[3]! = q.setWidth 64) (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o)
    (h7 : (f .GPR)[7]! = BitVec.ofNat 64 (n + 1)) (h13 : gpr32 f 13 = ln) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f (o + 1) ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  ihave Hpm := lx_pm' $$ HC
  icases Hpm with %hpm
  ihave #Ht := lx_text' $$ HC
  ihave #HR := (SafeJIT.X86.Sep.cCtx_rt.trans SafeJIT.X86.Sep.rtCtx_rt) $$ HC
  have h4 := hP.h4
  have h12 := hP.h12
  have h14 := hP.h14
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  ihave ⟨Hs, H5, HF⟩ := lx_fr_open $$ HF
  ihave ⟨Hs, Hs16⟩ := (slots_split (b := G0[4]! - 224) 208 17 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs16, Hr⟩ := (slots_split (b := G0[4]! - 96) 16 1 (by bv_omega)).1 $$ Hs16
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w3]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Herr, HA, HW⟩
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401752#64 := ⟨_, rfl⟩
  have hs : Gr[4]! = G0[4]! - 88 := h4
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self] <;> rw [h4] <;> bv_omega
  have c7 : (f .GPR)[7]! = BitVec.ofNat 64 (n + 1) := by kept h7
  have hk : ∀ i ∈ [3, 5, 12, 13, 14], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> kept rfl
  have M := xmalloc_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl hpm
  rw [c4, c7] at M
  ihave Hs16 := slots_mv (b := G0[4]! - 96 - 128) (by bv_omega) $$ Hs16
  iapply M $$ Ht HR HΦ Hs16 Hos HSt Herr HA Hr
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hm, HA, Hs16, Hos, HSt, Herr⟩ Hr
  subst hra1
  clear M
  have gk : ∀ i ∈ [3, 5, 12, 13, 14], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    refine (hk2 i ?_).trans (hk i hi)
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢
    omega
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  have hxs : xmSize (BitVec.ofNat 64 (n + 1)) = n + 1 := by
    unfold xmSize
    have : n + 1 < 2 ^ 64 := by omega
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
    simp; omega
  rw [hxs]
  clear hk2 hk hgpr hrip h42
  generalize hG2 : f2 .GPR = G2 at *
  generalize hbuf : G2[0]! = buf at *
  unfold mblock
  icases Hm with ⟨%hmb, -, -, Hb⟩
  ihave Hs16 := slots_mv (b := G0[4]! - 224) (by bv_omega) $$ Hs16
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_cat 208 16 (by bv_omega) $$ Hs Hs16
  ihave Hs := slots_cat 224 1 (by bv_omega) $$ Hs Hr
  ihave HF := HF $$ Hs H5
  ihave HW : rtWorld $$ [Hos HSt Herr HA HW]
  · unfold rtWorld; iexists os; iframe Hos HSt Herr HA HW
  have hP2 : LInv G0 G2 := ⟨g4, by rw [gk 12 (by decide)]; exact h12, by rw [gk 14 (by decide)]; exact h14⟩
  have g3 : G2[3]! = q.setWidth 64 := by rw [gk 3 (by decide)]; exact h3
  have g5 : G2[5]! = src + BitVec.ofNat 64 o := by rw [gk 5 (by decide)]; exact h5
  have g13 : G2[13]!.setWidth 32 = ln := by rw [gk 13 (by decide)]; exact h13
  clear gk
  iunfold lxAt at HL
  icases HL with ⟨%hil, Hpos, Hln⟩
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  have g12 := hP2.h12
  xstep Hc
  xstep Hc with Hpos (v := src + BitVec.ofNat 64 (o + 1))
  all_goals try rw [hgpr]
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne]
  all_goals try rw [g12]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.lxLoad8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  have e1 := hgpr
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD (o + 1) 0)
  all_goals try exact (huser (o + 1) (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  generalize hv : (bs ++ [0]).getD (o + 1) 0 = c at *
  have e2 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc
    rw [g3] at hc
    have hcq : c = q := by revert hc; bv_decide
    have hi : o + 1 < bs.length := lb_lt (by omega) (by rw [hv, hcq]; exact hq0)
    xstep Hc
    ihave Hpos := ptsN_of_bytes $$ Hpos
    iapply (lx_sfin (o := o) (i := o + 1) (c := 0) (ln := ln) (buf := buf)
      (L := List.replicate (n + 1) 0) hpr' hcfg hrip (by linv hP2) (by kept g5)
      (by simp only [gpr32]; kept g13)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hbuf])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl)
      (by simp) (by omega) hi hbs) $$ Hc HC HΦ Hsrc HF HT HV HW [Hpos Hln] Hb
    iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; omega
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln
  rename_i hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hR : LSReg G0 src o ln q buf (f2 .GPR) := by
    refine ⟨by linv hP2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
        hbuf, g3, g5, g13])
  ihave Hpos := ptsN_of_bytes $$ Hpos
  iapply ((lx_sloop (ln := ln) (buf := buf) hpr' hq0 hbs hn hal hsl hterm (o + n + 2) (o + 1)
    (by omega)).1 0 f2 (List.replicate (n + 1) 0) hcfg hrip hR
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr, hv]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by omega) (by omega) (by simp)) $$ Hc HC HΦ Hsrc HF HT HV HW [Hpos Hln] Hb
  iunfold lxAt; isplitr [Hpos Hln]
  · ipureintro; exact hil
  isplitl [Hpos]
  · iexact Hpos
  · iexact Hln

/-- The counting loop `0x401739` with RAX = `m`, the bytes up to `src + o + 1 + m` neither NUL nor
newline. -/
def lxSCAt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (G0 : Vector (BitVec 64) 16)
    (o : Nat) (ln : BitVec 32) (q : Byte) (m : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x401739#64 → LInv G0 (f .GPR) → (f .GPR)[3]! = q.setWidth 64 →
    (f .GPR)[5]! = src + BitVec.ofNat 64 o → gpr32 f 13 = ln → (f .GPR)[0]! = BitVec.ofNat 64 m →
    o + 1 + m < bs.length → ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f (o + 1) ln

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem lx_scnt (hpr' : pm'.r = true) {o : Nat} {ln : BitVec 32} {q : Byte} {m : Nat}
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hq0 : q ≠ 0) (hnext : lxSCAt E Φ ra dq' pm' pm fa fn src bs G0 o ln q (m + 1)) :
    lxSCAt E Φ ra dq' pm' pm fa fn src bs G0 o ln q m := by
  intro f hcfg hrip hP h3 h5 h13 h0 hm
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  xstep Hc
  xstep Hc
  ihave Hs := lx_cstr $$ Hsrc
  have ha : Gr[5]! + (Gr[0]! + 1#64) + 1#64 = src + BitVec.ofNat 64 (o + 1 + (m + 1)) := by
    rw [h5, h0]; simp only [BitVec.ofNat_add]; ac_rfl
  xstep Hc with Hs (v := (bs ++ [0]).getD (o + 1 + (m + 1)) 0)
  all_goals try rw [ha]
  all_goals try exact (huser _ (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  generalize hv : (bs ++ [0]).getD (o + 1 + (m + 1)) 0 = c at *
  have e1 := hgpr
  xstep Hc
  xstep Hc
  have hex : ∀ f : Regs, Cfg f → f .RIP = 0x401749#64 → LInv G0 (f .GPR) →
      (f .GPR)[3]! = q.setWidth 64 → (f .GPR)[5]! = src + BitVec.ofNat 64 o → gpr32 f 13 = ln →
      (f .GPR)[7]! = BitVec.ofNat 64 m → (c = 0 ∨ c = 10) →
      ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f (o + 1) ln := by
    intro f hcfg hrip hP h3 h5 h13 h7 hc
    iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
    simp only [gpr32] at h13
    generalize hGx : f .GPR = Gx at *
    xstep Hc
    iapply (lx_sx (f := f) (n := m + 1) hpr' hcfg hrip (by linv hP) hal hsl hbs hq0 (by omega)
      (by rw [show o + (m + 1) + 1 = o + 1 + (m + 1) by omega, hv]; exact hc) (by kept h3)
      (by kept h5)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h7, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]; rfl)
      (by simp only [gpr32]; kept h13))
      $$ Hc HC HΦ Hsrc HF HT HV HW HL
  split at hrip
  · rename_i hc1
    xstep Hc
    xstep Hc
    split at hrip
    · rename_i hc2
      iapply hex f hcfg hrip (by linv hP) (by kept h3) (by kept h5) (by simp only [gpr32]; kept h13)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0])
        (.inr (by revert hc2; bv_decide))
        $$ Hc HC HΦ Hsrc HF HT HV HW HL
    rename_i hc2
    have hc0 : c ≠ 0 := by intro h; subst h; revert hc1; decide
    iapply hnext f hcfg hrip (by linv hP) (by kept h3) (by kept h5) (by simp only [gpr32]; kept h13)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
          rw [BitVec.ofNat_add])
      (by have := lb_lt (bs := bs) (j := o + 1 + (m + 1)) (by omega) (by rw [hv]; exact hc0); omega)
      $$ Hc HC HΦ Hsrc HF HT HV HW HL
  · rename_i hc1
    iapply hex f hcfg hrip (by linv hP) (by kept h3) (by kept h5) (by simp only [gpr32]; kept h13)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0])
      (.inl (by revert hc1; bv_decide)) $$ Hc HC HΦ Hsrc HF HT HV HW HL

theorem lx_scnt_all (hpr' : pm'.r = true) {o : Nat} {ln : BitVec 32} {q : Byte}
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hq0 : q ≠ 0) : ∀ d m, o + 1 + m + d = bs.length →
      lxSCAt E Φ ra dq' pm' pm fa fn src bs G0 o ln q m := by
  intro d
  induction d with
  | zero =>
    intro m hm
    exact lx_scnt hpr' hal hsl hbs hq0 (fun _ _ _ _ _ _ _ _ h => by omega)
  | succ d ih => intro m hm; exact lx_scnt hpr' hal hsl hbs hq0 (ih (m + 1) (by omega))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x40170f`: a string literal opened by the quote at `src + o`. -/
theorem lx_str (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40170f#64)
    (hP : LInv G0 (f .GPR)) {o : Nat} {ln : BitVec 32}
    (hal : G0[4]!.toNat % 16 = 8) (hsl : 1896 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hq : (bs ++ [0]).getD o 0 ≠ 0)
    (h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o) (h13 : gpr32 f 13 = ln) :
    ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f o ln := by
  iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
  have h12 := hP.h12
  generalize hG : f .GPR = Gr at *
  simp only [gpr32, hG] at h13
  iunfold lxAt at HL
  icases HL with ⟨%hil, Hpos, Hln⟩
  have ho : o < bs.length := lb_lt hil hq
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  xstep Hc
  xstep Hc with Hpos writes (bytesOf 8 (src + BitVec.ofNat 64 (o + 1)))
  all_goals try (rw [h5, lx_addN]; wside8 h12)
  all_goals try wside8 h12
  ihave Hs := lx_cstr $$ Hsrc
  have ha : Gr[5]! + 1#64 = src + BitVec.ofNat 64 (o + 1) := by rw [h5, lx_addN]
  xstep Hc with Hs (v := (bs ++ [0]).getD (o + 1) 0)
  all_goals try rw [ha]
  all_goals try exact (huser (o + 1) (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  xstep Hc with Hs (v := (bs ++ [0]).getD o 0)
  all_goals try rw [h5, BitVec.add_zero]
  all_goals try exact (huser o (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  generalize hv : (bs ++ [0]).getD (o + 1) 0 = c at *
  generalize hqv : (bs ++ [0]).getD o 0 = q at *
  have e1 := hgpr
  ihave Hpos := ptsN_of_bytes $$ Hpos
  have hex : ∀ f : Regs, Cfg f → f .RIP = 0x4018a3#64 → LInv G0 (f .GPR) →
      (f .GPR)[3]! = q.setWidth 64 → (f .GPR)[5]! = src + BitVec.ofNat 64 o → gpr32 f 13 = ln →
      (c = 0 ∨ c = 10) →
      ⊢ lxBody E Φ ra dq' pm' pm fa fn src bs G0 f (o + 1) ln := by
    intro f hcfg hrip hP h3 h5 h13 hc
    iintro #Hc #HC #HΦ #Hsrc HF HT HV HW HL
    simp only [gpr32] at h13
    generalize hGx : f .GPR = Gx at *
    xstep Hc
    xstep Hc
    iapply (lx_sx (f := f) (n := 0) hpr' hcfg hrip (by linv hP) hal hsl hbs hq (by omega)
      (by rw [hv]; exact hc) (by kept h3) (by kept h5)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
      (by simp only [gpr32]; kept h13))
      $$ Hc HC HΦ Hsrc HF HT HV HW HL
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc1
    iapply hex f hcfg hrip (by linv hP)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by kept h5) (by simp only [gpr32]; kept h13)
      (.inl (by revert hc1; bv_decide)) $$ Hc HC HΦ Hsrc HF HT HV HW [Hpos Hln]
    iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; omega
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln
  rename_i hc1
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc2
    iapply hex f hcfg hrip (by linv hP)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by kept h5) (by simp only [gpr32]; kept h13)
      (.inr (by
        revert hc2; simp (disch := decide) only [Functions.RAX, vector_set!_getElem!_self]; bv_decide))
      $$ Hc HC HΦ Hsrc HF HT HV HW [Hpos Hln]
    iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; omega
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln
  rename_i hc2
  have hc0 : c ≠ 0 := by intro h; subst h; revert hc1; decide
  xstep Hc
  xstep Hc
  iapply (lx_scnt_all (E := E) (Φ := Φ) (bs := bs) (src := src) (G0 := G0) (ln := ln) (o := o) (q := q) hpr' hal hsl hbs hq (bs.length - (o + 1)) 0 (by
      have := lb_lt (bs := bs) (j := o + 1) (by omega) (by rw [hv]; exact hc0); omega)
    f hcfg hrip (by linv hP)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by kept h5) (by simp only [gpr32]; kept h13)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by have := lb_lt (bs := bs) (j := o + 1) (by omega) (by rw [hv]; exact hc0); omega))
    $$ Hc HC HΦ Hsrc HF HT HV HW [Hpos Hln]
  iunfold lxAt; isplitr [Hpos Hln]
  · ipureintro; omega
  isplitl [Hpos]
  · iexact Hpos
  · iexact Hln

end

end SafeJIT.X86.Sep
