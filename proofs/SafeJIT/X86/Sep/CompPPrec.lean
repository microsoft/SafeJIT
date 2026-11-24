/-
`parse_prec` (`0x403760`): bump `c->nesting`, call `parse_prec_inner` and drop the nesting again;
and `ppix_use`, the use of the `parse_prec_inner` specification `PPIX` at a call.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompParse
import SafeJIT.X86.Sep.Intf.CompErr
import SafeJIT.X86.Sep.StrtolParse
import SafeJIT.X86.Sep.Lemmas

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

def pprCode : List Byte :=
  [0x53, 0x8b, 0x87, 0x88, 0x00, 0x00, 0x00, 0x83, 0xc0, 0x01, 0x89, 0x87, 0x88, 0x00, 0x00, 0x00,
   0x3d, 0xe8, 0x03, 0x00, 0x00, 0x7f, 0x11, 0x48, 0x89, 0xfb, 0xe8, 0xd1, 0xf6, 0xff, 0xff, 0x83,
   0xab, 0x88, 0x00, 0x00, 0x00, 0x01, 0x5b, 0xc3, 0xbf, 0x06, 0x81, 0x41, 0x00, 0x31, 0xc0, 0xe8,
   0xbc, 0xdb, 0xff, 0xff]

theorem nest_msg : RoHas 0x418106#64 (cMsg "nesting too deep" ++ [0]) := by decide +kernel

set_option hygiene false in
/-- Side goals of a 4-byte access. -/
macro "pside4" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.load4 hfit
  | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _)

theorem ppr_inc (n : Nat) : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
    (BitVec.setWidth 64 (BitVec.ofNat 32 n)) + 1#32)) = BitVec.ofNat 32 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ppr_gt {x : BitVec 32} (h1 : x ≤ 1001#32) (h : BitVec.ofBool (x - 1000#32 == 0) = 0#1 ∧
    BitVec.ofBool (x - 1000#32).msb = BitVec.ofBool (x.ssubOverflow 1000#32)) : x = 1001#32 := by
  revert h h1; bv_decide

theorem ppr_le {x : BitVec 32} (h1 : x ≤ 1001#32) (h : ¬(BitVec.ofBool (x - 1000#32 == 0) = 0#1 ∧
    BitVec.ofBool (x - 1000#32).msb = BitVec.ofBool (x.ssubOverflow 1000#32))) : x ≤ 1000#32 := by
  revert h h1; bv_decide

variable [G : EngineGS]

theorem ppr_bytes {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)} :
    ptsN a (.own 1) p n w ⊢ bytesAt a p (bytesOf n w) := by rw [ptsN_eq_bytes]

theorem ppr_code : textCode ⊢ codeAt 0x403760#64 pprCode := textCode_code (by decide +kernel)

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- A call of `parse_prec_inner` with the stack pointer `sp` and the compiler `c`. -/
theorem ppix_use {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
    {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n prec : Nat} {sp c : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x402e50#64) (hpr' : pm'.r = true)
    (h4 : (f .GPR)[4]! = sp) (h7 : (f .GPR)[7]! = c) (hal : sp.toNat % 16 = 8)
    (hsl : 8 * ppS n + 8 ≤ sp.toNat) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 prec)
    (hp : prec ≤ 13) (hn : n ≤ 1000) (hinv : e.Inv opn) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (sp - BitVec.ofNat 64 (8 * ppS n)) (ppS n) -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX c src bs s e ls -∗ nestAt c n -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' (f .GPR) (fun _ => iprop(
        slots (sp - BitVec.ofNat 64 (8 * ppS n)) (ppS n) ∗ ppiPost fa c src bs s e opn ls n)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst h4 h7
  unfold PPIX
  iintro #IH #HC #HΦ #Hsrc Hs HW HG HV HP HN Hra K
  iapply IH $$ %E %Φ %ra %dq' %pm' %f %pm %fa %fn %src %bs %s %e %opn %ls %n %prec
    %⟨hcfg, hrip, hpr', hal, hsl, h6, hp, hn, hinv, hbs, hsrc⟩ HC HΦ Hsrc Hs HW HG HV HP HN Hra K

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
spec_holds parse_prec_spec := by
  replace hrip : f .RIP = 0x403760#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #IH #HC #HΦ #Hsrc Hs HW HGl HV HP HN Hra K
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := ppr_code $$ Ht
  obtain ⟨k, rfl⟩ : ∃ k, wd = k + (ppS (n + 1) + 2) := ⟨wd - (ppS (n + 1) + 2), by omega⟩
  have hp1 := ppS_le (n + 1)
  ihave ⟨Hk, Hs⟩ := (slots_split (b := G0[4]! - BitVec.ofNat 64 (8 * (ppS (n + 1) + 2))) k _
    (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := G0[4]! - 16) (ppS (n + 1)) 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, S0⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave ⟨⟨%w2, H3⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [show (G0[4]! - 16 + 8 : BitVec 64) = G0[4]! - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (G0[4]! - 16) w1, ptsN_eq_bytes 8 (G0[4]! - 8) w2]
  have hs0 : G0[4]! = G0[4]! - 0 := by bv_omega
  xstep Hc with H3 writes (bytesOf 8 G0[3]!)
  all_goals try pside hs0
  have s1 := hgpr
  unfold nestAt
  rw [ptsN_eq_bytes 4 (G0[7]! + 136#64)]
  xstep Hc with HN (v := BitVec.ofNat 32 n)
  all_goals try (rw [s1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try pside4
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 (n + 1)))
  all_goals try (rw [s3, s2, s1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try pside4
  · simp (disch := decide) only [gpr32, s3, s2, vector_set!_getElem!_self]
    rw [ppr_inc]
    pside4
  have s4 := hgpr
  xstep Hc
  have s5 := hgpr
  xstep Hc
  have h1 : BitVec.ofNat 32 (n + 1) ≤ 1001#32 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; show n + 1 ≤ 1001; omega
  split at hrip <;> rename_i hz <;>
    simp (disch := decide) only [gpr32, s4, s2, vector_set!_getElem!_self, Functions.RAX, ppr_inc] at hz
  · -- "nesting too deep"
    have hn1 : n = 1000 := by
      have := congrArg BitVec.toNat (ppr_gt h1 hz); simp at this; omega
    subst hn1
    xstep Hc
    xstep Hc
    have hs8 : (f .GPR)[4]! = G0[4]! - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s5, s4, s1, vector_set!_getElem!_self]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403794#64 := ⟨_, rfl⟩
    xstep Hc with S0 writes (bytesOf 8 ra1)
    all_goals try (rw [show (G0[4]! - 8 - 8 : BitVec 64) = G0[4]! - 16 by bv_omega])
    all_goals try (subst hra1; mside)
    have h4c : (f .GPR)[4]! = G0[4]! - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega
    have h7c : (f .GPR)[7]! = 0x418106#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have hp243 : ppS (1000 + 1) = 21 + 224 := by decide
    rw [hp243]
    ihave ⟨-, Hs⟩ := (slots_split (b := G0[4]! - 1808) 21 224 (by bv_omega)).1 $$ Hs
    have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
      (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h7c]; exact nest_msg) (by decide) (by decide)
    rw [h4c, show (G0[4]! - 16 - 1792 : BitVec 64) = G0[4]! - 1808 by bv_omega] at M
    iapply M $$ HC HV Hs HW HΦ
  · have hn1 : n + 1 ≤ 1000 := by
      have := ppr_le h1 hz; rw [BitVec.le_def] at this; simp at this; omega
    xstep Hc
    have s6 := hgpr
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40377f#64 := ⟨_, rfl⟩
    xstep Hc with S0 writes (bytesOf 8 ra1)
    all_goals try (rw [show (G0[4]! - 8 - 8 : BitVec 64) = G0[4]! - 16 by bv_omega])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have c4 : (f .GPR)[4]! = G0[4]! - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
    have c7 : (f .GPR)[7]! = G0[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 prec := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
    have dk : ∀ j ∈ calleeSaved, (f .GPR)[j]! = if j = 3 then G0[7]! else G0[j]! := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
      rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6] <;> rfl
    have M := ppix_use (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e := e) (opn := opn) (ls := ls)
      (n := n + 1) (prec := prec) hcfg hrip rfl c4 c7 (by bv_omega) (by bv_omega) c6 hp hn1 hinv
      hbs hsrc
    rw [show (G0[4]! - 16 - BitVec.ofNat 64 (8 * ppS (n + 1)) : BitVec 64) =
      G0[4]! - BitVec.ofNat 64 (8 * (ppS (n + 1) + 2)) by bv_omega] at M
    ihave HN := ptsN_of_bytes $$ HN
    iapply M $$ IH HC HΦ Hsrc Hs HW HGl HV HP HN S0
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HQ⟩ S0
    subst hra1
    clear M
    unfold ppiPost
    icases HQ with ⟨%e', %hok, HW, HGl, HV, HP, HN⟩
    have g4 : (f2 .GPR)[4]! = G0[4]! - 8 := by rw [h42]; bv_omega
    have dk2 : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = if j = 3 then G0[7]! else G0[j]! :=
      fun j hj => (hk2 j hj).trans (dk j hj)
    have g3 : (f2 .GPR)[3]! = G0[7]! := by simpa using dk2 3 (by decide)
    clear hk2 dk hgpr s1 s2 s3 s4 s5 s6 c4 c6 c7 h42
    generalize hG2 : f2 .GPR = G2 at *
    ihave HN := ppr_bytes $$ HN
    xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 n)) (v := BitVec.ofNat 32 (n + 1))
    all_goals try (rw [g3])
    all_goals try pside4
    · rw [show BitVec.ofNat 32 (n + 1) - 1#32 = BitVec.ofNat 32 n by
        apply BitVec.eq_of_toNat_eq; simp; omega]
      pside4
    xstep Hc with H3 (v := G0[3]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    xstep Hc with Hra (v := ra)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    rw [bytesOf_qword G0[3]!]
    have dk3 : ∀ j ∈ calleeSaved, j ≠ 3 → G2[j]! = G0[j]! := fun j hj h => by
      simpa [h] using dk2 j hj
    ihave HN := ptsN_of_bytes $$ HN
    ihave S0 := p_slot_of_qword $$ S0
    ihave H3 := p_slot_of_qword $$ H3
    iapply K $$ %f2 %⟨hcfg, hrip, ?_, ?_⟩ [Hk Hs S0 H3 HW HGl HV HP HN] Hra
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [g4]; bv_omega
    · simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
      rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact dk3 _ (by decide) (by decide)
    · isplitl [Hk Hs S0 H3]
      · ihave Hs := slots_cat (ppS (n + 1)) 1 (by bv_omega) $$ Hs S0
        ihave Hs := slots_cat (ppS (n + 1) + 1) 1 (by bv_omega) $$ Hs H3
        iapply slots_cat k (ppS (n + 1) + 2) (by bv_omega) $$ Hk Hs
      iexists e'
      iframe
      ipureintro; exact hok
