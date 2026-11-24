/-
`expect_ident` (`0x401e20`): the copy-and-advance tail and the entry (the keyword search and
the advance are in `CompIdentKw`).
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompIdentKw
import SafeJIT.X86.Sep.Intf.Memcpy
import SafeJIT.X86.Sep.Intf.Runtime

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

variable [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.memcpy_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401e90`: copy `cur`'s text into a fresh `xmalloc(len + 1)` block, NUL-terminate it and
advance. -/
theorem ei_ok (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hsl : 1992 ≤ G0[4]!.toNat)
    (hbs : bs.length ≤ 2 ^ 30) {t : Tok} : eiOkAt E Φ ra dq' pm' pm fa fn src bs G0 t := by
  intro f hcfg hrip hP
  iintro #Hc #HC #HΦ #Hsrc HF HW HV HR T
  ihave Hpm := lx_pm' $$ HC
  icases Hpm with %hpm
  ihave #Ht := lx_text' $$ HC
  ihave #HRt := (SafeJIT.X86.Sep.cCtx_rt.trans SafeJIT.X86.Sep.rtCtx_rt) $$ HC
  have h4 := hP.h4
  have h5 := hP.h5
  have h12 := hP.h12
  have h13 := hP.h13
  have h15 := hP.h15
  generalize hG : f .GPR = Gr at *
  ihave ⟨%hb, X1, N1, T⟩ := tk_sl $$ T
  ihave ⟨Hs, HF⟩ := ei_fr_open $$ HF
  ihave ⟨Hs, Hs16⟩ := (slots_split (b := G0[4]! - 224) 220 17 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs16, Hr⟩ := (slots_split (b := G0[4]! - 96) 16 1 (by bv_omega)).1 $$ Hs16
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w3]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Herr, HA, HW⟩
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401e9d#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 88 := by kept h4
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1]
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have c7 : (f .GPR)[7]! = BitVec.ofNat 64 (t.len + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [gpr32]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, h12]
    rw [← ei_sx64 (L := t.len) (by omega)]; congr 1; generalize BitVec.ofNat 64 t.len = x; bv_decide
  have hk : ∀ i ∈ [3, 5, 12, 13, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
        try (rw [e2]; try simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := xmalloc_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl hpm
  rw [c4, c7] at M
  ihave Hs16 := slots_mv (b := G0[4]! - 96 - 128) (by bv_omega) $$ Hs16
  iapply M $$ Ht HRt HΦ Hs16 Hos HSt Herr HA Hr
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hm, HA, Hs16, Hos, HSt, Herr⟩ Hr
  subst hra1
  clear M
  have gk : ∀ i ∈ [3, 5, 12, 13, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    refine (hk2 i ?_).trans (hk i hi)
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢
    omega
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  have hxs : xmSize (BitVec.ofNat 64 (t.len + 1)) = t.len + 1 := by
    unfold xmSize
    have : t.len + 1 < 2 ^ 64 := by omega
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
    simp; omega
  rw [hxs]
  clear hk2 hk hgpr hrip h42 e1 e2
  generalize hG2 : f2 .GPR = G2 at *
  generalize hbuf : G2[0]! = buf at *
  unfold mblock
  icases Hm with ⟨%hmb, -, -, HB⟩
  ihave Hs16 := slots_mv (b := G0[4]! - 224) (by bv_omega) $$ Hs16
  ihave HB := (show bytesAt buf rwPerm (List.replicate (t.len + 1) 0) ⊢
    bytesAt buf rwPerm (List.replicate t.len 0 ++ [0]) by rw [List.replicate_succ']) $$ HB
  ihave ⟨HB, HZ⟩ := (bytesQ_append _ _ _).1 $$ HB
  have g5 : G2[5]! = G0[7]! := by rw [gk 5 (by decide)]; exact h5
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64), q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
  xstep Hc with N1 (v := BitVec.ofNat 32 t.len)
  all_goals try rw [g5]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have e3 := hgpr
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t.off)
  all_goals try (first | rw [g5] | kept g5)
  all_goals try (pside)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  xstep Hc
  xstep Hc
  have e4 := hgpr
  ihave Hr := p_slot_of_qword $$ Hr
  ihave ⟨⟨%w4, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w4]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x401eb0#64 := ⟨_, rfl⟩
  have hs : (f2 .GPR)[4]! = G0[4]! - 88 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4
  xstep Hc with Hr writes (bytesOf 8 ra2)
  all_goals try (subst hra2; pside hs)
  rw [bytesOf_qword ra2]
  have hl31 : t.len < 2 ^ 31 := by omega
  have c4 : (f2 .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
  have c6 : (f2 .GPR)[6]! = src + BitVec.ofNat 64 t.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c7 : (f2 .GPR)[7]! = buf := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hbuf]
  have c2 : (f2 .GPR)[2]!.toNat = ((bs.drop t.off).take t.len).length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [ei_sx hl31]; simp; omega
  have hk : ∀ i ∈ [3, 5, 15], (f2 .GPR)[i]! = [buf, G0[7]!, G0[15]!][[3, 5, 15].idxOf i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hbuf] <;>
      first | rfl | (rw [gk 5 (by decide)]; exact h5) | (rw [gk 15 (by decide)]; exact h15)
  ihave #HT := cstr_sub t.off t.len (by omega) $$ Hsrc
  have M := memcpy_spec (E := E) (Φ := Φ) (bs := (bs.drop t.off).take t.len)
    (ds := List.replicate t.len 0) (ra := ra2) (dq := .discard) (dq' := .own 1) (pm := rwPerm)
    (pd := rwPerm) (pm' := rwPerm) hcfg hrip c2 (by simp; omega) rfl ⟨rfl, rfl⟩ rfl
  rw [c4, c6, c7] at M
  iapply M $$ Ht HT HB Hr
  iintro %f3 %⟨hcfg3, hrip3, r1, r8, hg3⟩ - HB Hr
  subst hra2
  clear M
  have k3 : (f3 .GPR)[3]! = buf := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk 3 (by decide)
  have k5 : (f3 .GPR)[5]! = G0[7]! := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk 5 (by decide)
  have k15 : (f3 .GPR)[15]! = G0[15]! := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hk 15 (by decide)
  have k4 : (f3 .GPR)[4]! = G0[4]! - 88 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_self, c4]; bv_omega
  rw [c7]
  clear hk hg3 c2 c4 c6 c7 hgpr
  generalize hG3 : f3 .GPR = G3 at *
  generalize hnm : List.take t.len (List.drop t.off bs) = nm at *
  have hnl : nm.length = t.len := by rw [← hnm]; simp; omega
  rw [List.length_replicate]
  ihave HB := (bytesQ_append nm [0] buf).2 $$ [HB HZ]
  · rw [hnl]; iframe
  xstep Hc with N1 (v := BitVec.ofNat 32 t.len)
  all_goals try rw [k5]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have e5 := hgpr
  xstep Hc
  xstep Hc
  have hc : t.len < (nm ++ [0]).length := by simp; omega
  xstep Hc with HB writes ((nm ++ [0]).set t.len 0)
  all_goals try rw [hgpr]
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [e5]
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try rw [k3, ei_sx hl31]
  all_goals try exact (huser t.len hc).canonical
  all_goals try exact hdat.readable hfit rfl hc
  all_goals try exact hdat.writable hfit rfl hc
  all_goals try exact writes_store1 hc _
  all_goals try exact hdat.store1 (by omega) hc _
  have hset : (nm ++ [0]).set t.len 0 = nm ++ [0] := by rw [← hnl]; simp
  rw [hset]
  imod bytesQ_persist _ _ _ $$ HB with #HB
  ihave %h0b := (show cstrQ src .discard rwPerm bs ⊢ ⌜0 ∉ bs⌝ by
    unfold cstrQ; iintro ⟨%h, -⟩; ipureintro; exact h) $$ Hsrc
  have h0n : 0 ∉ nm := fun h => h0b (by
    rw [← hnm] at h; exact List.mem_of_mem_drop (List.mem_of_mem_take h))
  ihave #Hnm : cstrQ buf .discard rwPerm nm $$ [HB]
  · unfold cstrQ; isplitr
    · ipureintro; exact h0n
    iexact HB
  ihave T := T $$ X1 N1
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_cat 220 16 (by bv_omega) $$ Hs Hs16
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
  ihave HF := HF $$ Hs
  ihave HW : rtWorld $$ [Hos HSt Herr HA HW]
  · unfold rtWorld; iexists os; iframe Hos HSt Herr HA HW
  have hbuf0 : buf ≠ 0 := by
    intro h; have := hmb.2.1; rw [h] at this; simp at this
  iapply (ei_adv hpr' hal hsl hbs (t1 := t) (nm := nm) (by omega) hbuf0 hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k4])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k3])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k5])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k5])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k4])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k15]))
    $$ Hc HC HΦ Hsrc Hnm HF HW HV HR T

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
spec_holds expect_ident_spec := by
  replace hrip : f .RIP = 0x401e20#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Hsrc Hs HW HV HT Hra K
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := ei_code $$ Ht
  ihave ⟨Hs, Hs5⟩ := (slots_split (b := G0[4]! - 40) 243 5 (by bv_omega)).1 $$ Hs
  ihave ⟨H3, Hs5⟩ := (slots_split (b := G0[4]! - 32) 1 4 (by bv_omega)).1 $$ Hs5
  ihave ⟨H5, Hs5⟩ := (slots_split (b := G0[4]! - 24) 1 3 (by bv_omega)).1 $$ Hs5
  ihave ⟨H12, Hs5⟩ := (slots_split (b := G0[4]! - 16) 1 2 (by bv_omega)).1 $$ Hs5
  ihave ⟨H13, H14⟩ := (slots_split (b := G0[4]! - 8) 1 1 (by bv_omega)).1 $$ Hs5
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ H3
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ H5
  ihave ⟨⟨%w12, H12⟩, -⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w13, H13⟩, -⟩ := slots_succ.1 $$ H13
  ihave ⟨⟨%w14, H14⟩, -⟩ := slots_succ.1 $$ H14
  rw [ptsN_eq_bytes 8 (G0[4]! - 40) w3, ptsN_eq_bytes 8 (G0[4]! - 32) w5,
    ptsN_eq_bytes 8 (G0[4]! - 24) w12, ptsN_eq_bytes 8 (G0[4]! - 16) w13,
    ptsN_eq_bytes 8 (G0[4]! - 8) w14]
  have hs0 : G0[4]! = G0[4]! - 0 := by bv_omega
  xstep Hc with H14 writes (bytesOf 8 G0[14]!)
  all_goals try pside hs0
  have hs : (f .GPR)[4]! = G0[4]! - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc with H13 writes (bytesOf 8 G0[13]!)
  all_goals try pside hs
  have hs : (f .GPR)[4]! = G0[4]! - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs]; bv_omega
  xstep Hc with H12 writes (bytesOf 8 G0[12]!)
  all_goals try pside hs
  have hs : (f .GPR)[4]! = G0[4]! - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs]; bv_omega
  xstep Hc with H5 writes (bytesOf 8 G0[5]!)
  all_goals try pside hs
  have hs : (f .GPR)[4]! = G0[4]! - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs]; bv_omega
  xstep Hc
  have hs : (f .GPR)[4]! = G0[4]! - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc with H3 writes (bytesOf 8 G0[3]!)
  all_goals try pside hs
  xstep Hc
  iunfold cTkX at HT
  icases HT with ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩
  ihave ⟨%hb1, K0, P1, X1, N1, L1, M1, S1, B1, P2, #D1⟩ := tokAtX_eq.1 $$ T1
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  have r7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with K0 (v := t1.kind)
  all_goals try rw [r7]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  xstep Hc
  have r4 : (f .GPR)[4]! = G0[4]! - 88 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have r5 : (f .GPR)[5]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave K0 := ptsN_of_bytes $$ K0
  split at hrip
  · ihave T1 := tkX_close hb1 $$ K0 P1 X1 N1 L1 M1 S1 B1 P2 D1
    ihave ⟨Hs, -⟩ := (slots_split (b := G0[4]! - 88) 237 6 (by bv_omega)).1 $$ Hs
    iapply (ei_err hal hsl hbs hsrc hcfg hrip r4 r5) $$ Hc HC HΦ Hsrc Hs HW HV T1
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  rw [q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
  have r7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with N1 (v := BitVec.ofNat 32 t1.len)
  all_goals try rw [r7]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have e1 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave N1 := ptsN_of_bytes $$ N1
  rw [← q48]
  ihave T1 := tkX_close hb1 $$ K0 P1 X1 N1 L1 M1 S1 B1 P2 D1
  ihave ⟨Hs, Htmp⟩ := (slots_split (b := G0[4]! - 88) 237 6 (by bv_omega)).1 $$ Hs
  ihave HF : eiFr E Φ ra dq' pm' fa src bs G0 $$ [H3 H5 H12 H13 H14 Htmp Hs Hra K]
  · unfold eiFr; iframe
  ihave HR : eiRest G0[7]! src bs $$ [HL T2]
  · iexists o, ln, t2; iframe
  have hl31 : t1.len < 2 ^ 31 := by omega
  have hP : EI G0 t1.len (f .GPR) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      (try rw [e1]) <;>
      (try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, ei_sx hl31]) <;>
      (try bv_omega)
  have k0 := kw_strs 0 (by decide)
  have hw0 : kwW 0 = 0x418082#64 := by decide
  rw [hw0] at k0
  iapply (ei_hd (i := 0) hal hsl hbs hsrc k0.2.1 k0.2.2
    (ei_nx hal hsl hbs hsrc (ei_ok hpr' hal hsl hbs) 14 1 rfl (by decide)) hcfg hrip hP
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide))
    $$ Hc HC HΦ Hsrc HF HW HV HR T1

end

end SafeJIT.X86.Sep
