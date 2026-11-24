/-
`primary_postfix` (`0x402620`): the dispatch at `0x402cdf` for a token that starts no other
primary: the keyword scan (`0x402d07`, the table `keywords`), the `function` check (`0x402d48`)
and the `unexpected` error (`0x402ce9`).
-/
import SafeJIT.X86.Sep.CompPPH
import SafeJIT.X86.Sep.CompIdentKw

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The body from the registers `f`, with the state of `primary_postfix`'s entry. -/
abbrev ppB (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16) (f : Regs) :
    IP :=
  iprop(□ ppP E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 -∗
    ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pStX G0[7]! src bs s e0 ls -∗ nestAt G0[7]! n -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `strlen(p)` from the body, `p` a C string in `.rodata`. -/
theorem pp_strlen {pw : Addr} {ps : List Byte} (hro : RoHas pw (ps ++ [0])) (hp0 : 0 ∉ ps)
    (hn : n ≤ 1000) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x40adc0#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = pw) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ ppLo G0 n -∗
      (∀ f2, ⌜ppRet f f2 a G0 ∧ (f2 .GPR)[0]! = BitVec.ofNat 64 ps.length⌝ -∗ ppLo G0 n -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC Lo K
  ihave #Hps := lx_ro (pm := pm) (fa := fa) (fn := fn) hro $$ HC
  ihave %hpm := lx_pm' $$ HC
  ihave #Ht := lx_text' $$ HC
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 0 (by omega) hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := strlen_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (dq := .discard) (pm := pm) (s := ps) hcfg' hrip' hp0 hpm rfl
  rw [h4', hk' 7 (by decide), h7] at M
  iapply M $$ Ht Hps Hr
  iintro %f2 %⟨hcfg2, hrip2, hg2⟩ - Hr
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨⟨hcfg2, hrip2, ?_, ?_⟩, ?_⟩ Lo
  · rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  · intro j hj
    rw [hg2, vector_set!_getElem!_ne _ _ _ _ (by rintro rfl; simp [calleeSaved] at hj),
      vector_set!_getElem!_ne _ _ _ _ (by rintro rfl; simp [calleeSaved] at hj),
      hk' j (by rintro rfl; simp [calleeSaved] at hj)]
  · rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `strncmp(src + off, p, len)` from the body, `p` a C string in `.rodata`. -/
theorem pp_strncmp {pw : Addr} {ps : List Byte} (hro : RoHas pw (ps ++ [0])) (hp0 : 0 ∉ ps)
    {off len : Nat} (hoff : off ≤ bs.length)
    (hn : n ≤ 1000) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x40ae30#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = src + BitVec.ofNat 64 off)
    (h6 : (f .GPR)[6]! = pw) (h2 : (f .GPR)[2]!.toNat = len) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗
      ppLo G0 n -∗
      (∀ f2, ⌜ppRet f f2 a G0⌝ -∗ ppLo G0 n -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #Hsrc Lo K
  ihave #Hps := lx_ro (pm := pm) (fa := fa) (fn := fn) hro $$ HC
  ihave %hpm := lx_pm' $$ HC
  ihave #Ht := lx_text' $$ HC
  ihave #Hd := cstr_dropQ off hoff $$ Hsrc
  iunfold cstrQ at Hd
  icases Hd with ⟨%h0a, #Hd⟩
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 0 (by omega) hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := strncmp_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (pa := rwPerm) (pb := pm) (sa := bs.drop off) (sb := ps)
    (n := len) hcfg' hrip' h0a hp0 (by rw [hk' 2 (by decide), h2]) rfl hpm rfl
  rw [h4', hk' 7 (by decide), hk' 6 (by decide), h7, h6] at M
  iapply M $$ Ht Hd Hps Hr
  iintro %f2 %⟨hcfg2, hrip2, r0, r1, r8, hg2, -⟩ - - Hr
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨hcfg2, hrip2, ?_, ?_⟩ Lo
  · rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  · intro j hj
    have hj0 : j ≠ 0 := by rintro rfl; simp [calleeSaved] at hj
    have hj1 : j ≠ 1 := by rintro rfl; simp [calleeSaved] at hj
    have hj8 : j ≠ 8 := by rintro rfl; simp [calleeSaved] at hj
    have hj4 : j ≠ 4 := by rintro rfl; simp [calleeSaved] at hj
    rw [hg2, vector_set!_getElem!_ne _ _ _ _ hj4.symm, vector_set!_getElem!_ne _ _ _ _ hj8.symm,
      vector_set!_getElem!_ne _ _ _ _ hj1.symm, vector_set!_getElem!_ne _ _ _ _ hj0.symm, hk' j hj4]

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402ce9`: `syntax_error("unexpected '%.*s'", len, src + off)`. -/
theorem pp_unexp {off : Nat} (hoff : off ≤ bs.length) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402ce9#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h14 : (f .GPR)[14]! = src + BitVec.ofNat 64 off) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ppLo G0 n -∗ cpVarsF fa -∗ rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc Lo HV HW
  ihave %hpm := lx_pm' $$ HC
  ihave #Hfm := lx_ro (pm := pm) (fa := fa) (fn := fn) ueF_ro $$ HC
  ihave #Hd := cstr_dropQ off hoff $$ Hsrc
  iunfold cstrQ at Hd
  icases Hd with ⟨%h0d, #Hd⟩
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by ppk h4
  have c7 : (f .GPR)[7]! = 0x418126#64 := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have c2 : (f .GPR)[2]! = src + BitVec.ofNat 64 off := by
    simp (disch := decide) only [hgpr, s3, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try exact h14
  have hm : 224 ≤ ppS n - 32 := by unfold ppS at *; omega
  have hG := pp_G hn hsl
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 224 hm (a := 0x402cf6#64) (t := 0x401350#64) (by decide) hcfg hrip c4)
    $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr -
  have M := syntax_error_spec (E := E) (Φ := Φ) (pm := pm) (pf := pm) (dqf := .discard)
    (fs := ueF) (args := [(f' .GPR)[6]!, (f' .GPR)[2]!])
    (ss := [StrR.mk (f' .GPR)[2]! .discard rwPerm (bs.drop off)])
    (fa := fa) (fn := fn) hcfg' hrip' (by rw [h4']; bv_omega) (by rw [h4']; bv_omega) hpm
    (by decide +kernel) (by decide)
    (fun R hR => ue_vaF (hR.2.1 1 (by decide) (by decide)) (hR.2.1 2 (by decide) (by decide)))
    (ueF_fmt _ _ [] _ (by rw [hk' 2 (by decide), c2]; exact src_off_ne hsrc hoff) h0d
      (by simp; omega))
  rw [h4', hk' 7 (by decide), hk' 2 (by decide), c7, c2] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1792) (by bv_omega) $$ Hsp
  iapply M $$ HC HV Hsp HW Hfm [] HΦ
  simp only [strsAt]
  isplitl []; · iexact Hd
  iempintro

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402d48`: a keyword token; `function` is a closure (error), anything else unexpected. -/
theorem pp_fnchk {off len : Nat} (hb : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402d48#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h14 : (f .GPR)[14]! = src + BitVec.ofNat 64 off) :
    ⊢ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pp_unexp (off := off) (by omega) hbs hsrc hn hal hsl hcfg hrip (by ppk h4) (by ppk h14)) $$ Hc HC
      HΦ Hsrc Lo HV HW
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by ppk h4
  have c7 : (f .GPR)[7]! = src + BitVec.ofNat 64 off := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try exact h14
  have c6 : (f .GPR)[6]! = 0x41811d#64 := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have c2 : (f .GPR)[2]!.toNat = 8 := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  iapply (pp_strncmp (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) pp_fn (by decide)
    (by omega : off ≤ bs.length) hn hsl (a := 0x402d5b#64) (by decide) hcfg hrip c4 c7 c6 c2)
    $$ Hc HC Hsrc Lo
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo
  have g14 : (f2 .GPR)[14]! = src + BitVec.ofNat 64 off := by
    rw [hk2 14 (by decide)]; ppk h14
  clear hk2 c4 c7 c6 c2 s1 s2
  clear hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pp_unexp (off := off) (by omega) hbs hsrc hn hal hsl hcfg hrip (by ppk h42) (by ppk g14)) $$ Hc HC
      HΦ Hsrc Lo HV HW
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have c7 : (f2 .GPR)[7]! = 0x418700#64 := by
    simp (disch := decide) only [hgpr, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  iapply (pp_err_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn)
    (w := cMsg "function expressions / closures are not supported") hn hal hsl
    (a := 0x402d6b#64) (by decide) hcfg hrip (by ppk h42) (by rw [c7]; exact pp_clos) (by decide)
    (by decide)) $$ Hc HC HΦ Lo HV HW

/-- The registers of the keyword scan: `c` in RBX, the token's start `src + off` in R14 and its
length `len` in R13 and R15. -/
structure PW (G0 : Vector (BitVec 64) 16) (src : Addr) (off len : Nat) (G : Vector (BitVec 64) 16) :
    Prop where
  h3 : G[3]! = G0[7]!
  h4 : G[4]! = G0[4]! - 120
  h13 : G[13]! = BitVec.ofNat 64 len
  h14 : G[14]! = src + BitVec.ofNat 64 off
  h15 : G[15]! = BitVec.ofNat 64 len

theorem PW.set {G : Vector (BitVec 64) 16} {off len i : Nat} {v : BitVec 64}
    (h : PW G0 src off len G) (hi : i ∈ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12] := by decide) :
    PW G0 src off len (G.set! i v) := by
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
  constructor <;>
  · rw [vector_set!_getElem!_ne _ _ _ _ (by omega)]
    first | exact h.h3 | exact h.h4 | exact h.h13 | exact h.h14 | exact h.h15

theorem PW.ret {f f2 : Regs} {a : Addr} {off len : Nat} (h : PW G0 src off len (f .GPR))
    (hr : ppRet f f2 a G0) : PW G0 src off len (f2 .GPR) :=
  ⟨by rw [hr.2.2.2 3 (by decide)]; exact h.h3, hr.2.2.1,
   by rw [hr.2.2.2 13 (by decide)]; exact h.h13, by rw [hr.2.2.2 14 (by decide)]; exact h.h14,
   by rw [hr.2.2.2 15 (by decide)]; exact h.h15⟩

set_option hygiene false in
/-- Prove `PW G0 src off len (f .GPR)` from `hgpr` and `hP` after steps writing other registers. -/
macro "pwinv" hP:term : tactic => `(tactic| first | exact $hP | (
  rw [hgpr]; repeat (first | refine PW.set ?_ | exact $hP)))

/-- The scan's next table word, at `0x402d1c` with R12 = `&keywords[j]`. -/
def ppwNx (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16)
    (off len j : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x402d1c#64 → PW G0 src off len (f .GPR) →
    (f .GPR)[12]! = 0x418e80#64 + BitVec.ofNat 64 (8 * j) →
    ⊢ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f

/-- The identifier (no keyword), at `0x402d70`. -/
def ppwId (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16)
    (off len : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x402d70#64 → PW G0 src off len (f .GPR) →
    ⊢ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402d31`: compare the token with the keyword `ps` at RBP (length in EAX); a match goes to
the `function` check, anything else on with the next word. -/
theorem ppw_hd {off len : Nat} (hb : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    {j : Nat} {pw : Addr} {ps : List Byte} (hro : RoHas pw (ps ++ [0])) (hp0 : 0 ∉ ps)
    (hnext : ppwNx E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 off len (j + 1))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402d31#64) (hP : PW G0 src off len (f .GPR))
    (h5 : (f .GPR)[5]! = pw) (h12 : (f .GPR)[12]! = 0x418e80#64 + BitVec.ofNat 64 (8 * (j + 1))) :
    ⊢ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (hnext f hcfg hrip (by pwinv hP) (by ppk h12)) $$ HP HF Lo HW HGl HV HPs HN
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have c7 : (f .GPR)[7]! = src + BitVec.ofNat 64 off := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try exact hP.h14
  have c6 : (f .GPR)[6]! = pw := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try exact h5
  have c2 : (f .GPR)[2]!.toNat = len := by
    simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hP.h15]; simp; omega
  have hP1 : PW G0 src off len (f .GPR) := by pwinv hP
  have g12 : (f .GPR)[12]! = 0x418e80#64 + BitVec.ofNat 64 (8 * (j + 1)) := by ppk h12
  iapply (pp_strncmp (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hro hp0
    (by omega : off ≤ bs.length) hn hsl (a := 0x402d3f#64) (by decide) hcfg hrip hP1.h4 c7 c6 c2)
    $$ Hc HC Hsrc Lo
  iintro %f2 %hr Lo
  have hP2 := hP1.ret hr
  have g12' : (f2 .GPR)[12]! = 0x418e80#64 + BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [hr.2.2.2 12 (by decide)]; exact g12
  obtain ⟨hcfg2, hrip2, -, -⟩ := hr
  clear c7 c6 c2 s1 s2 hP1 g12
  clear hrip hcfg
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hrip2 hcfg2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (hnext f2 hcfg hrip (by pwinv hP2) (by ppk g12')) $$ HP HF Lo HW HGl HV HPs HN
  · iapply (pp_fnchk hb hbs hsrc hn hal hsl hcfg hrip (by ppk hP2.h4) (by ppk hP2.h14)) $$ HP HF
      Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
theorem ppw_nx' {off len : Nat} (hn : n ≤ 1000) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    {j : Nat} {pw : Addr} {ps : List Byte}
    (hw : RoHas (0x418e80#64 + BitVec.ofNat 64 (8 * j)) (bytesOf 8 pw))
    (hid : pw = 0 → ppwId E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 off len)
    (hcase : pw ≠ 0 → RoHas pw (ps ++ [0]) ∧ 0 ∉ ps ∧
      ∀ f : Regs, Cfg f → f .RIP = 0x402d31#64 → PW G0 src off len (f .GPR) → (f .GPR)[5]! = pw →
        (f .GPR)[0]! = BitVec.ofNat 64 ps.length →
        (f .GPR)[12]! = 0x418e80#64 + BitVec.ofNat 64 (8 * (j + 1)) →
        ⊢ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f) :
    ppwNx E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 off len j := by
  intro f hcfg hrip hP h12
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave #Hw := lx_ro (pm := pm) (fa := fa) (fn := fn) hw $$ HC
  ihave %hpm := lx_pm' $$ HC
  generalize hG : f .GPR = Gr at *
  rw [bytesOf_qword pw]
  xstep Hc with Hw (v := pw)
  all_goals try exact canonical_at (user_canonical0 (by simp [qword]) huser) h12
  all_goals try exact load_at h12 (hdat.load8 hfit)
  all_goals try exact readable_at (hdat.readable8 hfit hpm) h12
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc
    have hz : pw = 0 := by
      revert hc; (try simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne,
        vector_set!_getElem!_self]); bv_decide
    iapply (hid hz f hcfg hrip (by pwinv hP)) $$ HP HF Lo HW HGl HV HPs HN
  rename_i hc
  obtain ⟨hro, hp0, hcmp⟩ := hcase (by
    intro h; subst h; apply hc
    (try simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]); try rfl)
  xstep Hc
  have c7 : (f .GPR)[7]! = pw := by
    simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c5 : (f .GPR)[5]! = pw := by
    simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c12 : (f .GPR)[12]! = 0x418e80#64 + BitVec.ofNat 64 (8 * (j + 1)) := by
    simp (disch := decide) only [hgpr, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h12, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  have hP1 : PW G0 src off len (f .GPR) := by pwinv hP
  iapply (pp_strlen (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hro hp0 hn hsl
    (a := 0x402d2c#64) (by decide) hcfg hrip hP1.h4 c7) $$ Hc HC Lo
  iintro %f2 %⟨hr, h0⟩ Lo
  iapply (hcmp f2 hr.1 hr.2.1 (hP1.ret hr) (by rw [hr.2.2.2 5 (by decide), c5]) h0
    (by rw [hr.2.2.2 12 (by decide), c12])) $$ HP HF Lo HW HGl HV HPs HN

theorem ppw_nx {off len : Nat} (hb : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    (hid : ppwId E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 off len) :
    ∀ k j, j + k = 15 → 1 ≤ j → ppwNx E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 off len j := by
  intro k
  induction k with
  | zero =>
    intro j hj _
    obtain rfl : j = 15 := by omega
    exact ppw_nx' (ps := []) hn hsl (kw_words 15 (by decide)) (fun _ => hid)
      (fun h => absurd kw_end h)
  | succ k ih =>
    intro j hj h1
    obtain ⟨hne, hro, hp0⟩ := kw_strs j (by omega)
    exact ppw_nx' (ps := kw j) hn hsl (kw_words j (by omega)) (fun h => absurd h hne)
      (fun _ => ⟨hro, hp0, fun f hcfg hrip hP h5 _ h12 =>
        ppw_hd hb hbs hsrc hn hal hsl hro hp0 (ih (j + 1) (by omega) (by omega)) hcfg hrip hP h5
          h12⟩)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402cdf`: an identifier (kind 3) is scanned for keywords, a keyword token (kind 4) checked
for `function`, anything else is unexpected. -/
theorem pp_st_kw {off len : Nat} (hb : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    (hid : ppwId E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 off len)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402cdf#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 len)
    (h14 : (f .GPR)[14]! = src + BitVec.ofNat 64 off) :
    ⊢ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    have s1 := hgpr
    xstep Hc
    have s2 := hgpr
    xstep Hc
    have s3 := hgpr
    xstep Hc
    have s4 := hgpr
    xstep Hc
    have hP : PW G0 src off len (f .GPR) := by
      constructor <;>
        simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self]
      · exact h3
      · exact h4
      · exact h13
      · exact h14
      · simp (disch := decide) only [gpr32, s4, s3, s2, s1, vector_set!_getElem!_ne, h13]
        rw [show (BitVec.ofNat 64 len).setWidth 32 = BitVec.ofNat 32 len by
          apply BitVec.eq_of_toNat_eq; simp <;> omega]
        exact ei_sx (by omega)
    obtain ⟨hne, hro, hp0⟩ := kw_strs 0 (by decide)
    iapply (ppw_hd (j := 0) hb hbs hsrc hn hal hsl hro hp0
      (ppw_nx hb hbs hsrc hn hal hsl hid 14 1 (by decide) (by decide)) hcfg hrip hP ?_ ?_) $$ HP HF
      Lo HW HGl HV HPs HN
    · simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self]
      decide
    · simp (disch := decide) only [hgpr, s4, s3, s2, s1, vector_set!_getElem!_ne,
          vector_set!_getElem!_self]
      decide
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pp_fnchk hb hbs hsrc hn hal hsl hcfg hrip (by ppk h4) (by ppk h14)) $$ HP HF Lo HW HGl
      HV HPs HN
  iapply (pp_unexp (off := off) (by omega) hbs hsrc hn hal hsl hcfg hrip (by ppk h4) (by ppk h14))
    $$ Hc HC HΦ Hsrc Lo HV HW

end

end SafeJIT.X86.Sep
