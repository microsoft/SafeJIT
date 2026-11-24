/-
`loop_body(c, loop)` (`0x404c20`): push the loop, compile the body one nesting level deeper, pop
the loop.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompPPrec
import SafeJIT.X86.Sep.Intf.CompStmtE
import SafeJIT.Sep.Model.CompStmtB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

def xlbCode : List Byte :=
  [0x55, 0x53, 0x48, 0x83, 0xec, 0x08, 0x48, 0x8b, 0x87, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x90,
   0x60, 0x60, 0x00, 0x00, 0x48, 0x89, 0x16, 0x48, 0x89, 0xb0, 0x60, 0x60, 0x00, 0x00, 0x8b, 0x87,
   0x88, 0x00, 0x00, 0x00, 0x83, 0xc0, 0x01, 0x89, 0x87, 0x88, 0x00, 0x00, 0x00, 0x3d, 0xe8, 0x03,
   0x00, 0x00, 0x7f, 0x2b, 0x48, 0x89, 0xfb, 0x48, 0x89, 0xf5, 0xe8, 0x21, 0xf4, 0xff, 0xff, 0x48,
   0x8b, 0x83, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x55, 0x00, 0x83, 0xab, 0x88, 0x00, 0x00, 0x00,
   0x01, 0x48, 0x89, 0x90, 0x60, 0x60, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0xc3, 0xbf,
   0x06, 0x81, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0xc5, 0xc6, 0xff, 0xff]

variable [G : EngineGS]

theorem xlb_code : textCode ⊢ codeAt 0x404c20#64 xlbCode := textCode_code (by decide +kernel)

theorem xlb_slot1 {a : Addr} {w : BitVec 64} : ptsN a (.own 1) rwPerm 8 w ⊢ slots a 1 := by
  iintro H
  simp only [slots]
  isplitl [H]
  · iexists w; iexact H
  · iempintro

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
spec_holds lb_spec := by
  replace hrip : f .RIP = 0x404c20#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x404c20#64 xlbCode := cCtx_rt.trans (rtCtx_text.trans xlb_code)
  have hS1 := stS_le (n + 1) tb
  have hS2 := stS_ge (n + 1) tb
  have hpp := ppS_ge (n + 1)
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  unfold STIX STAt
  iintro #HS HPre HL Hs Hra K
  unfold stPre
  icases HPre with ⟨#HC, #HΦ, #Hsrc, HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := hTC $$ HC
  ihave ⟨Lo, Hs4⟩ := (slots_split (b := Gr[4]! - 32) (stS (n + 1) tb) 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S32⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := Gr[4]! - 24) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w1, S24⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := Gr[4]! - 16) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w2, S16⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := Gr[4]! - 8) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w3, S8⟩, -⟩ := slots_succ.1 $$ Hs4
  rw [ptsN_eq_bytes 8 (Gr[4]! - 8) w3, ptsN_eq_bytes 8 (Gr[4]! - 16) w2,
    ptsN_eq_bytes 8 (Gr[4]! - 32) w0]
  rw [hsp] at hal hsl ⊢
  xstep Hc with S8 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc with S16 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  have g4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    bv_omega
  have gk : ∀ i, i ≠ 4 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  have g7 : G1[7]! = Gr[7]! := gk 7 (by decide)
  have g6 : G1[6]! = lp := (gk 6 (by decide)).trans h6
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  rw [ptsN_eq_bytes 8 (Gr[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [g7])
  all_goals try mside
  have a0 : (f .GPR)[0]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have a6 : (f .GPR)[6]! = lp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g6
  ihave ⟨%h, HH, HCh⟩ := (lpAt_eq s L).1 $$ HLp
  rw [ptsN_eq_bytes 8 (s + 24672#64) h]
  xstep Hc with HH (v := h)
  all_goals try (rw [a0])
  all_goals try mside
  have b0 : (f .GPR)[0]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have b6 : (f .GPR)[6]! = lp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g6
  have b2 : (f .GPR)[2]! = h := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  unfold lpS
  icases HL with ⟨⟨%nx0, Q0⟩, Q8, Q12, QB, QC⟩
  rw [ptsN_eq_bytes 8 lp nx0]
  xstep Hc with Q0 writes (bytesOf 8 h)
  all_goals try (rw [b6])
  all_goals try (rw [g6])
  all_goals try (rw [b2])
  all_goals try mside
  xstep Hc with HH writes (bytesOf 8 lp)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self,
    vector_set!_getElem!_ne, g6])
  all_goals try mside
  all_goals try (rw [g6]; mside)
  unfold nestAt
  rw [ptsN_eq_bytes 4 (Gr[7]! + 136#64)]
  xstep Hc with HN (v := BitVec.ofNat 32 n)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g7])
  all_goals try (rw [g7])
  all_goals try pside4
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 (n + 1)))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g7])
  all_goals try (rw [g7])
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
  have k4 : (f .GPR)[4]! = sp - 24 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact g4
  have k7 : (f .GPR)[7]! = Gr[7]! := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact g7
  have k6 : (f .GPR)[6]! = lp := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact g6
  have kk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;> exact gk _ (by decide)
  clear hgpr s5
  generalize hG2 : f .GPR = G2 at *
  split at hrip <;> rename_i hz <;>
    simp (disch := decide) only [gpr32, s4, s3, s2, vector_set!_getElem!_self, Functions.RAX,
      ppr_inc] at hz
  · -- "nesting too deep"
    have hn1 : n = 1000 := by
      have := congrArg BitVec.toNat (ppr_gt h1 hz); simp at this; omega
    subst hn1
    xstep Hc
    xstep Hc
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404c8b#64 := ⟨_, rfl⟩
    have s6 := hgpr
    xstep Hc with S32 writes (bytesOf 8 ra1)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try (rw [k4])
    all_goals try (rw [show sp - 24 - 8 = sp - 32 by bv_omega])
    all_goals try (subst hra1; mside)
    have h4c : (f .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
      rw [k4]; bv_omega
    have h7c : (f .GPR)[7]! = 0x418106#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    ihave Lo := slots_mvk (b := sp - BitVec.ofNat 64 (8 * (stS (1000 + 1) tb + 4))) rfl
      (k' := (stS (1000 + 1) tb - 224) + 224) (by omega) $$ Lo
    ihave ⟨-, Lo⟩ := (slots_split (b := sp - 32 - 1792) (stS (1000 + 1) tb - 224) 224
      (by bv_omega)).1 $$ Lo
    have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
      (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h7c]; exact nest_msg) (by decide)
      (by decide)
    rw [h4c] at M
    iapply M $$ HC HV Lo HW HΦ
  · have hn1 : n + 1 ≤ 1000 := by
      have := ppr_le h1 hz; rw [BitVec.le_def] at this; simp at this; omega
    xstep Hc
    have s6 := hgpr
    xstep Hc
    have s7 := hgpr
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404c5f#64 := ⟨_, rfl⟩
    xstep Hc with S32 writes (bytesOf 8 ra1)
    all_goals try (simp (disch := decide) only [s7, s6, vector_set!_getElem!_ne])
    all_goals try (rw [k4])
    all_goals try (rw [show sp - 24 - 8 = sp - 32 by bv_omega])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have c4 : (f .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
        s7, s6]; rw [k4]; bv_omega
    have c7 : (f .GPR)[7]! = Gr[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s7, s6]; exact k7
    have dk : ∀ j ∈ calleeSaved, (f .GPR)[j]! =
        if j = 3 then Gr[7]! else if j = 5 then lp else Gr[j]! := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
      rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s7, s6,
          k7, k6] <;> first | rfl | exact kk _ (by decide)
    ihave Lo := slots_mv (b := sp - 32 - BitVec.ofNat 64 (8 * stS (n + 1) tb)) (by bv_omega) $$ Lo
    ihave HN := ptsN_of_bytes $$ HN
    ihave HH := ptsN_of_bytes $$ HH
    ihave Q0 := ptsN_of_bytes $$ Q0
    ihave Hfs := ptsN_of_bytes $$ Hfs
    have hI' : e.Inv (B ++ chOpn (⟨lp, ct, [], []⟩ :: L) e.sp) := by
      rw [chOpn_cons]; simpa using hI
    iapply HS $$ %E %Φ %ra1 %(DFrac.own 1) %rwPerm %f %pm %fa %fn %src %bs %s %e %B
      %(Lp.mk lp ct [] [] :: L) %ls %(n + 1) %tb
      %⟨hrip, rfl, hcfg, by rw [c4]; bv_omega, by rw [c4]; bv_omega, hn1, hI', hC, hbs, hsrc.1,
        hsrc.2⟩ [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HH HCh Q0 Q8 Q12 QB QC HX] [Lo] [S32]
    · rw [c7]
      iframe
      isplitl []; · iexact HC
      isplitl []; · iexact HΦ
      isplitl []; · iexact Hsrc
      iapply (lpAt_eq _ _).2; iexists lp; iframe HH
      iapply (lpChain_cons _ _ _).2; isplitr
      · ipureintro; exact ⟨rfl, hp0, hp8, fun _ => rfl⟩
      iexists h; iframe
    · rw [c4]; iexact Lo
    · rw [c4]; iexact S32
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Lo, HQ⟩ S32
    subst hra1
    rw [c4, c7]
    unfold stPost
    icases HQ with ⟨%e', %ls', %L', %hok, HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
    have d4 : (f2 .GPR)[4]! = sp - 24 := by rw [h42, c4]; bv_omega
    have d3 : (f2 .GPR)[3]! = Gr[7]! := by simpa using (hk2 3 (by decide)).trans (dk 3 (by decide))
    have d5 : (f2 .GPR)[5]! = lp := by simpa using (hk2 5 (by decide)).trans (dk 5 (by decide))
    have dk2 : ∀ j ∈ calleeSaved, j ≠ 3 → j ≠ 5 → (f2 .GPR)[j]! = Gr[j]! := fun j hj h3 h5 => by
      simpa [h3, h5] using (hk2 j hj).trans (dk j hj)
    clear hk2 dk h42 c4 c7 hgpr s6 s7 k4 k6 k7 kk
    generalize hG3 : f2 .GPR = G3 at *
    have hmap := hok.2.2.2
    cases L' with
    | nil => simp at hmap
    | cons l' L2 =>
    simp only [List.map_cons, List.cons.injEq] at hmap
    obtain ⟨hhd, -⟩ := hmap
    have hla : l'.a = lp := congrArg Prod.fst hhd
    unfold pStX
    icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
    rw [ptsN_eq_bytes 8 (Gr[7]! + 128#64) s]
    xstep Hc with Hfs (v := s)
    all_goals try (rw [d3])
    all_goals try mside
    have e0 : (f .GPR)[0]! = s := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    have e5 : (f .GPR)[5]! = lp := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact d5
    ihave ⟨%h', HH, HCh⟩ := (lpAt_eq s _).1 $$ HLp
    ihave ⟨%⟨ha, hne, hal8, hco⟩, %nx, P0, P8, P12, PB, PC, Hr⟩ := (lpChain_cons h' l' L2).1 $$ HCh
    rw [ha, hla]
    rw [ptsN_eq_bytes 8 lp nx]
    xstep Hc with P0 (v := nx)
    all_goals try (rw [e5])
    all_goals try (rw [d5, BitVec.add_zero])
    all_goals try mside
    have m0 : (f .GPR)[0]! = s := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    have m2 : (f .GPR)[2]! = nx := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    have m3 : (f .GPR)[3]! = Gr[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact d3
    have m4 : (f .GPR)[4]! = sp - 24 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact d4
    have mk : ∀ j ∈ calleeSaved, j ≠ 3 → j ≠ 5 → (f .GPR)[j]! = Gr[j]! := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
      rintro j (rfl | rfl | rfl | rfl | rfl | rfl) h3 h5 <;> (try contradiction) <;> rw [hgpr] <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact dk2 _ (by decide) h3 h5
    clear hgpr
    generalize hG4 : f .GPR = G4 at *
    ihave HN := ppr_bytes $$ HN
    xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 n)) (v := BitVec.ofNat 32 (n + 1))
    all_goals try (rw [m3])
    all_goals try pside4
    · rw [show BitVec.ofNat 32 (n + 1) - 1#32 = BitVec.ofNat 32 n by
        apply BitVec.eq_of_toNat_eq; simp; omega]
      pside4
    rw [ptsN_eq_bytes 8 (s + 24672#64) lp]
    xstep Hc with HH writes (bytesOf 8 nx)
    all_goals try (rw [m0])
    all_goals try (rw [m2])
    all_goals try mside
    xstep Hc
    have n4 : (f .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      rw [m4]; bv_omega
    xstep Hc with S16 (v := Gr[3]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload n4)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
    have o4 : (f .GPR)[4]! = sp - 8 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      rw [m4]; bv_omega
    xstep Hc with S8 (v := Gr[5]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload o4)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
    xstep Hc with Hra (v := ra)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload m4)
    rw [bytesOf_qword Gr[3]!, bytesOf_qword Gr[5]!]
    ihave S32 := p_slot_of_qword $$ S32
    ihave S16 := p_slot_of_qword $$ S16
    ihave S8 := p_slot_of_qword $$ S8
    ihave S24 := xlb_slot1 $$ S24
    ihave HH := ptsN_of_bytes $$ HH
    ihave P0 := ptsN_of_bytes $$ P0
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ [Lo S32 S24 S16 S8 HW HGl HV HT Hfs HE Hcs Hlc HN HTl HH Hr
      HX P0 P8 P12 PB PC] Hra
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      rw [m4]; bv_omega
    · simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
      rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact mk _ (by decide) (by decide) (by decide)
    isplitl [Lo S32 S24 S16 S8]
    · ihave Lo := slots_mv (b := sp - BitVec.ofNat 64 (8 * (stS (n + 1) tb + 4))) (by bv_omega) $$ Lo
      ihave Hs := slots_cat (stS (n + 1) tb) 1 (by bv_omega) $$ Lo S32
      ihave Hs := slots_cat (stS (n + 1) tb + 1) 1 (by bv_omega) $$ Hs S24
      ihave Hs := slots_cat (stS (n + 1) tb + 2) 1 (by bv_omega) $$ Hs S16
      iapply slots_cat (stS (n + 1) tb + 3) 1 (by bv_omega) $$ Hs S8
    iexists e', ls', l', L2
    isplitl []
    · ipureintro; exact ⟨hok, hco⟩
    iframe
    iapply (lpAt_eq _ _).2; iexists nx; iframe

end

end SafeJIT.X86.Sep
