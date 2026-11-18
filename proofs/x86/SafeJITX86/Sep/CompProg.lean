/-
`compile_program` (`0x404c90`) meets `cp_spec`: the prologue (saving registers, probing the
stack), freezing the source and the compiler context, then the body.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Sep.CompProgK
import SafeJITX86.Sep.Intf.CompProg
import SafeJITX86.Sep.Intf.CompStmtG

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option hygiene false in
/-- Side goals of a push onto a fresh stack slot. -/
local macro "xcpm" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]))
  | (simp only [bytesOf_length]; exact writes_store _)
  | exact hdat.store (n := 8) (by simp [bytesOf]) (by decide) _)

variable [G : EngineGS]

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.memset_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.sti_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
spec_holds cp_spec := by
  unfold CP
  iintro !> %E %Φ %ra %dq' %pm' %f %pm %pf %ob %bs0 %fname
    %⟨hcfg, hrip, hpr', hal, hsl, hob, hob14, hbs0, hpf, hfn, h6, hs0, hs1⟩
    #HR #HΦ #Ho #Hf Hsrc HV Hs HW HGl Hra K
  have hc : cpW = 2000000 := rfl
  have hsl' : 16000000 ≤ (f .GPR)[4]!.toNat := by rw [hc] at hsl; omega
  replace hrip : f .RIP = 0x404c90#64 := hrip
  ihave #HS := sti_spec
  ihave #Ht := rtCtx_text $$ HR
  ihave #Hc := xcp_code $$ Ht
  generalize hG : f .GPR = Gr at *
  -- the source up to its first NUL, frozen
  obtain ⟨hb0, rn, hrn⟩ := xcp_nul_prefix bs0
  have hbl := xcp_nul_prefix_len bs0
  generalize bs0.takeWhile (· ≠ 0) = bs at hb0 hrn hbl
  have hbs : bs.length ≤ 2 ^ 30 := by omega
  rw [hrn, show bs ++ 0 :: rn = (bs ++ [0]) ++ rn by simp]
  ihave ⟨Hsrc, -⟩ := (bytesQ_append _ _ _).1 $$ Hsrc
  imod bytesQ_persist _ _ _ $$ Hsrc with #Hsrc
  ihave #Hb : cstrQ Gr[7]! .discard rwPerm bs $$ []
  · unfold cstrQ; isplitr
    · ipureintro; exact hb0
    iexact Hsrc
  -- the compiler context
  ihave ⟨%hf0, #Hf⟩ := (show cstrQ Gr[6]! .discard pf fname ⊢
    ⌜0 ∉ fname⌝ ∗ bytesQ Gr[6]! .discard pf (fname ++ [0]) from .rfl) $$ Hf
  ihave ⟨Ho14, -⟩ := bytesQ_read ob 14 (&opt#64) (by omega) $$ Ho
  ihave #Ho14 := (by rw [hob14] : (&opt#64 + BitVec.ofNat 64 14) ↦ₘ{.discard} ⟨rwPerm, ob.getD 14 0⟩ ⊢
    (&opt#64 + BitVec.ofNat 64 14) ↦ₘ{.discard} ⟨rwPerm, 0⟩) $$ Ho14
  ihave #Ho14 := cell_ptsN1 $$ Ho14
  ihave #HC : cCtx pm Gr[6]! fname $$ []
  · unfold cCtx
    isplitr
    · iexact HR
    isplitr
    · ipureintro; exact ⟨h6, hf0, hfn⟩
    isplitr
    · iexists pf; isplitr
      · ipureintro; exact hpf
      iexact Hf
    rw [show (&opt+0xe#64 : Addr) = &opt#64 + BitVec.ofNat 64 14 from rfl]
    iexact Ho14
  -- the frame
  ihave Hs := slots_mvk (b := Gr[4]! - BitVec.ofNat 64 (8 * cpW)) rfl
    (k' := (cpW - 3117) + (3115 + 2)) (by rw [hc]) $$ Hs
  ihave ⟨Lo, Hs⟩ := (slots_split (b := Gr[4]! - 24936) (cpW - 3117) (3115 + 2)
    (by rw [hc]; bv_omega)).1 $$ Hs
  ihave ⟨Hb, Hs2⟩ := (slots_split (b := Gr[4]! - 16) 3115 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, S16⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave Hs2 := slots_mv (b := Gr[4]! - 8) (by bv_omega) $$ Hs2
  ihave ⟨⟨%w2, S8⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (Gr[4]! - 8) w2, ptsN_eq_bytes 8 (Gr[4]! - 16) w1]
  xstep Hc with S8 writes (bytesOf 8 Gr[5]!)
  all_goals try xcpm
  xstep Hc with S16 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show Gr[4]! - 8 - 8 = Gr[4]! - 16 by bv_omega])
  all_goals try (rw [show ∀ x : BitVec 64, x - 8 - 8 = x - 16 from fun x => by bv_omega])
  all_goals try xcpm
  xstep Hc
  have p4 : (f .GPR)[4]! = Gr[4]! - 24936 + BitVec.ofNat 64 (344 + 4096 * 6) := by
    xfdreg; bv_omega
  have p11 : (f .GPR)[11]! = Gr[4]! - 24936 + 344#64 := by
    xfdreg; bv_omega
  have pk : ∀ i, i ≠ 4 → i ≠ 11 → (f .GPR)[i]! = Gr[i]! := by
    intro i h4 h11; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  iapply (xcp_probe (E := E) (Φ := Φ) (b := Gr[4]! - 24936) (by bv_omega) 6 (by omega)
    (Nat.le_refl _) hcfg hrip p4 p11) $$ Hc Hb
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hb
  have q : ∀ i, i ≠ 4 → i ≠ 11 → (f2 .GPR)[i]! = Gr[i]! := fun i a b => by
    rw [hk2 i a, pk i a b]
  clear pk hk2 p4 p11
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  have r4 : (f2 .GPR)[4]! = Gr[4]! - 24936 := by xfdreg; rw [h42]; bv_omega
  have r : ∀ i, i ≠ 4 → i ≠ 11 → (f2 .GPR)[i]! = Gr[i]! := fun i a b => by
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact q i a b
  clear hgpr q h42
  ihave Hb := slots_mvk (b := Gr[4]! - 24936) rfl (k' := 6 + (18 + (3089 + 2))) rfl $$ Hb
  ihave ⟨S6, Hb⟩ := (slots_split (b := Gr[4]! - 24888) 6 (18 + (3089 + 2)) (by bv_omega)).1 $$ Hb
  ihave ⟨Cs, Hb⟩ := (slots_split (b := Gr[4]! - 24744) 18 (3089 + 2) (by bv_omega)).1 $$ Hb
  ihave ⟨Z, S32⟩ := (slots_split (b := Gr[4]! - 32) 3089 2 (by bv_omega)).1 $$ Hb
  ihave Lo : xcpLo Gr $$ [Lo]
  · unfold xcpLo; iexact Lo
  ihave HB : xcpB E Φ ra dq' pm' Gr $$ [S8 S16 S32 Hra K]
  · unfold xcpB; iframe
  iapply (xcp_setup (G0 := Gr) (fn := fname) hpr' hal hsl hbs ⟨hs0, by omega⟩ hcfg hrip r4
    (r 7 (by decide) (by decide)) (r 6 (by decide) (by decide))
    ⟨r 12 (by decide) (by decide), r 13 (by decide) (by decide), r 14 (by decide) (by decide),
      r 15 (by decide) (by decide)⟩) $$ Hc HS HC HΦ Hb HB Lo S6 Cs Z HV HW HGl

end

end SafeJIT.X86.Sep
