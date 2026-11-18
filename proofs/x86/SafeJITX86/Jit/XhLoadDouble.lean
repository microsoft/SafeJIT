import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.XGen
import SafeJITX86.Jit.Xh14LdGen

/-! `load_double` (`0x409f90`, `src/x86_64/jit.c`): proof of `xh_load_double_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option hygiene false in
macro "xld_side" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp)).canonical)
  | (simpa using hdat.readable hfit rfl (off := 0) (by simp))
  | (simpa using hdat.writable hfit rfl (off := 0) (by simp))
  | exact writes_store _
  | exact hdat.loadW hfit
  | exact hdat.store (by simp) (by decide) _)

variable [G : EngineGS]

theorem xld_bytesOf1 (b : BitVec 8) : bytesOf 1 (b : BitVec (8 * 1)) = [b] := by
  simp [bytesOf]

theorem xld_cons_split {pr : Perm} (b : Byte) (L : List Byte) (p : Addr) :
    bytesAt p pr (b :: L) ⊣⊢ bytesAt p pr [b] ∗ bytesAt (p + BitVec.ofNat 64 [b].length) pr L :=
  bytesQ_append [b] L p

/-- Read access to one byte of a byte array. -/
theorem xld_byte_at {pr : Perm} : ∀ (L : List Byte) (i : Nat) (p : Addr), i < L.length →
    bytesAt p pr L ⊢ bytesAt (p + BitVec.ofNat 64 i) pr (bytesOf 1 (L[i]! : BitVec (8 * 1))) ∗
      (bytesAt (p + BitVec.ofNat 64 i) pr (bytesOf 1 (L[i]! : BitVec (8 * 1))) -∗ bytesAt p pr L)
  | [], _, _, h => absurd h (by simp)
  | b :: L, 0, p, _ => by
    simp only [xld_bytesOf1, BitVec.add_zero, List.getElem!_cons_zero]
    iintro H
    ihave ⟨H1, H2⟩ := (xld_cons_split b L p).1 $$ H
    iframe H1
    iintro Hw
    iapply (xld_cons_split b L p).2
    iframe Hw; iexact H2
  | b :: L, i + 1, p, h => by
    iintro H
    ihave ⟨H1, H2⟩ := (xld_cons_split b L p).1 $$ H
    have e : p + BitVec.ofNat 64 [b].length + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) := by
      simp only [List.length_singleton]; rw [add_ofNat_add]; congr 2; omega
    ihave ⟨Hw, K⟩ := xld_byte_at L i _ (by simp at h; omega) $$ H2
    rw [e]
    simp only [List.getElem!_cons_succ]
    iframe Hw
    iintro Hw
    ihave H2 := K $$ Hw
    iapply (xld_cons_split b L p).2
    iframe H1; iexact H2

theorem xld_cmp (t c : Nat) (ht : t < 256) (hc : c < 256) :
    BitVec.ofBool (BitVec.ofNat 8 t - BitVec.ofNat 8 c == 0) = 1#1 ↔ t = c := by
  by_cases h : t = c
  · subst h; simp
  · have : BitVec.ofNat 8 t - BitVec.ofNat 8 c ≠ 0 := by
      intro e; apply h; have := congrArg BitVec.toNat e; simp [BitVec.toNat_sub] at this; omega
    have e : (BitVec.ofNat 8 t - BitVec.ofNat 8 c == 0) = false := by simpa using this
    rw [e]; simp [h]

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem xld_xjBT {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjBuf j s.buf ∗ xjTypes j s.stype s.ssrc s.ltype ∗
      (∀ bs, xjBuf j bs -∗ xjTypes j s.stype s.ssrc s.ltype -∗ xjSt j pmp { s with buf := bs }) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe H1; iframe HT
  iintro %bs H1 HT
  iframe
  ipureintro; exact h

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds xh_load_double_spec := by
  replace hrip : f .RIP = 0x409f90#64 := hrip
  rw [xld_model, hfc]
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  iintro #HR #HΦ #Hfn Hs Hj Hos HS Hra K
  ihave #Hc := (rtCtx_text.trans xld_code) $$ HR
  ihave ⟨HB, HT, Hback⟩ := xld_xjBT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  unfold fnRo
  icases Hfn with ⟨%hfwf, -, #Pnl, #Pms, -⟩
  have hNL := hnl
  generalize hNLd : fi.fc.nlocals = nl at *
  -- prologue
  ihave ⟨Hs, %q14, S14⟩ := x14_top 41 (b := sp - 8) (by bv_omega) $$ Hs
  xstep Hc with S14 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hsp])
  all_goals try xq
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %q13, S13⟩ := x14_top 40 (b := sp - 16) (by bv_omega) $$ Hs
  xstep Hc with S13 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  ihave ⟨Hs, %q12, S12⟩ := x14_top 39 (b := sp - 24) (by bv_omega) $$ Hs
  xstep Hc with S12 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2
  xstep Hc
  rw [hx2, cs_sext_ofNat (by omega)] at hgpr
  xstep Hc
  ihave ⟨Hs, %q5, S5⟩ := x14_top 38 (b := sp - 32) (by bv_omega) $$ Hs
  xstep Hc with S5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  have hx6 : gpr32 f 6 = BitVec.ofNat 32 x := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  xstep Hc
  rw [hx6] at hgpr
  xstep Hc
  ihave ⟨Hs, %q3, S3⟩ := x14_top 37 (b := sp - 40) (by bv_omega) $$ Hs
  xstep Hc with S3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  rw [ptsN_eq_bytes 8 j, ← h7]
  xstep Hc with Hj (v := p)
  all_goals try mside
  rw [h7]
  xstep Hc
  rw [ptsN_eq_bytes 4 (p + 20#64)]
  xstep Hc with Pnl (v := BitVec.ofNat 32 nl)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try xld_side
  have hx7 : gpr32 f 7 = BitVec.ofNat 32 nl := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have hx12 : gpr32 f 12 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  rw [hx7, hx12] at hgpr
  have hx7' : gpr32 f 7 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  xstep Hc
  rw [hx7'] at hgpr
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 nl + BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  xstep Hc
  rw [hx0] at hgpr
  generalize hwd : BitVec.setWidth 64 ((BitVec.ofNat 32 nl + BitVec.ofNat 32 k) <<< (3#8 &&& 31#8)) = wd at hgpr
  ihave ⟨Hs, %qa, Sa⟩ := x14_top 36 (b := sp - 48) (by bv_omega) $$ Hs
  xstep Hc with Sa writes (bytesOf 8 wd)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try (rw [show Gr[4]! - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by rw [hsp]; bv_omega])
  all_goals try xq
  ihave ⟨Hs, %qb, Sb⟩ := x14_top 35 (b := sp - 56) (by bv_omega) $$ Hs
  obtain ⟨z3, hz3⟩ : ∃ v : BitVec 64, v = 3#64 := ⟨_, rfl⟩
  xstep Hc with Sb writes (bytesOf 8 z3)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try (subst hz3; xq)
  ihave ⟨Hs, %qd, Sd⟩ := x14_top 34 (b := sp - 64) (by bv_omega) $$ Hs
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x409fd1#64 := ⟨_, rfl⟩
  xstep Hc with Sd writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try (subst hra2; xq)
  have hvd : wd.setWidth 32 = BitVec.ofInt 32 (((nl : Int) + (k : Int)) * 8) := by
    rw [← hwd, show (3#8 &&& 31#8) = 3#8 by decide,
      show (((nl : Int) + (k : Int)) * 8) = (((nl + k) * 8 : Nat) : Int) by omega,
      BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft]
    omega
  obtain ⟨G1, hG1⟩ : ∃ G1, f .GPR = G1 := ⟨_, rfl⟩
  have h13 : G1[3]! = j := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have h112 : G1[12]! = BitVec.ofNat 64 k := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h15' : G1[5]! = BitVec.setWidth 64 (BitVec.ofNat 32 x) := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h113 : G1[13]! = Gr[13]! := by rw [← hG1]; xrg
  have h114 : G1[14]! = Gr[14]! := by rw [← hG1]; xrg
  have h115 : G1[15]! = Gr[15]! := by rw [← hG1]; xrg
  have M := x14_emit (E := E) (Φ := Φ) (V := G1) (os := os) (pm := pm) (a := sp - 336) (n := 34) (s := sp - 56)
    (ra := ra2) (wa := z3) (wd := wd) (j := j) (bs := s.buf) (pfx := 0) (w := 1)
    (opc := 0x8b) (reg := 10) (mem := true) (rm := 3) (disp := ((nl : Int) + (k : Int)) * 8) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega)
    (fun i _ => by rw [hG1]) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hz3]; decide) hvd
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  rw [show sp - 56 - 8 = sp - 64 by bv_omega, show sp - 56 + 8 = sp - 48 by bv_omega] at M
  iapply M $$ HR HΦ Hs Sd Sb Sa Hos HB
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Sb Sa Hos HB
  subst hra2
  clear hgpr hcfg hrip M
  unfold xpK at hk2
  generalize hG2 : f2 .GPR = G2 at *
  have h23 : G2[3]! = j := (hk2 3 (by decide)).trans h13
  rw [show j + 320#64 = G2[3]! + 320#64 by rw [h23], ptsN_eq_bytes 8 (G2[3]! + 320#64)]
  xstep Hc with Pps (v := ps)
  all_goals try mside
  xstep Hc with Sb (v := z3)
  all_goals try (rw [h42])
  all_goals try xq
  xstep Hc with Sa (v := wd)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42])
  all_goals try xq
  ihave Hs := x14_untop 35 (b := sp - 56) (by bv_omega) $$ Hs Sb
  ihave Hs := x14_untop 36 (b := sp - 48) (by bv_omega) $$ Hs Sa
  have hkL : k < (s.stype.map (BitVec.ofNat 8)).length := by simpa using hk
  ihave ⟨Mb, Mback⟩ := xld_byte_at _ k ps hkL $$ Ms
  have h212 : G2[12]! = BitVec.ofNat 64 k := (hk2 12 (by decide)).trans h112
  xstep Hc with Mb (v := (s.stype.map (BitVec.ofNat 8))[k]!)
  all_goals try (rw [h212])
  all_goals try xld_side
  ihave Ms := Mback $$ Mb
  ihave Pps := ptsN_of_bytes $$ Pps
  rw [h23]
  ihave HT : xjTypes j s.stype s.ssrc s.ltype $$ [Pps Ppq Ppl Ms1 Ms2 Ms Mq Ml]
  · unfold xjTypes mblock
    iexists ps, pq, pl
    iframe
    isplitr
    · ipureintro; exact hinv
    ipureintro; exact hms
  unfold xjTypes mblock
  obtain ⟨t, ht⟩ : ∃ t, s.stype.getD k 0 = t := ⟨_, rfl⟩
  have ht256 : t < 256 := by
    rw [← ht]; simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hinv.2.2.2.2.1 _ (List.getElem_mem hk)
  have hb : (s.stype.map (BitVec.ofNat 8))[k]! = BitVec.ofNat 8 t := by
    rw [← ht]; simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; simp [hk]
  rw [hb] at hgpr
  have hra : BitVec.setWidth 8 ((f2 .GPR)[Functions.RAX]!) = BitVec.ofNat 8 t := by
    rw [hgpr]; simp (disch := decide) only [Functions.RAX, vector_set!_getElem!_self]; bv_omega
  xstep Hc
  xstep Hc
  have hsw : ∀ v : BitVec 8, BitVec.setWidth 8 (BitVec.setWidth 64 v) = v := by intro v; bv_omega
  simp (disch := decide) only [Functions.RAX, vector_set!_getElem!_self, hsw] at hrip
  have h4' : (f2 .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]; bv_omega
  have h3' : (f2 .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h23]
  have h5' : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 x := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hk2 5 (by decide), h15']
    bv_omega
  have h15'' : (f2 .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hk2 15 (by decide), h115]
  have hLd : (xldLd nl k).length ≤ 10 := xp_emitB_len _ _ _ _ _ _ _
  ihave HB : xjBuf j (s.buf ++ xldLd nl k) $$ [HB]
  · unfold xldLd; iexact HB
  rw [ht]
  by_cases h1 : t = 1
  · rw [if_pos ((xld_cmp t 1 ht256 (by decide)).2 h1)] at hrip
    rw [if_pos h1]
    iapply xld_ie (E := E) (Φ := Φ) (Gr := Gr) (os := os) (pm := pm) (bs := s.buf ++ xldLd nl k) hcfg hrip h4' h3'
      h5' h15'' hpr' hx hal hsl (by simp only [List.length_append]; omega) $$ Hc HR HΦ Hs S3 S5 S12 S13 S14 Hra Hos HB
    iintro %f' %hret Hs Hra Hos HB
    iapply K $$ %f' %hret [Hs Hj Hos HB Hback HT] Hra
    isplitl [Hs]
    · iexact Hs
    isplitl [Hj]
    · iexact Hj
    isplitl [Hos]
    · iexact Hos
    ispecialize Hback $$ %_ HB HT
    iexact Hback
  rw [if_neg (fun e => h1 ((xld_cmp t 1 ht256 (by decide)).1 e))] at hrip
  rw [if_neg h1]
  xstep Hc
  xstep Hc
  simp (disch := decide) only [Functions.RAX, vector_set!_getElem!_self, hsw] at hrip
  clear h4' h3' h5' h15''
  have h4' : (f2 .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]; bv_omega
  have h3' : (f2 .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h23]
  have h5' : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 x := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hk2 5 (by decide), h15']
    bv_omega
  have h15'' : (f2 .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hk2 15 (by decide), h115]
  by_cases h2 : t = 2
  · rw [if_pos ((xld_cmp t 2 ht256 (by decide)).2 h2)] at hrip
    rw [if_pos h2]
    iapply xld_de (E := E) (Φ := Φ) (Gr := Gr) (os := os) (pm := pm) (bs := s.buf ++ xldLd nl k) hcfg hrip h4' h3'
      h5' h15'' hpr' hx hal hsl (by simp only [List.length_append]; omega) $$ Hc HR HΦ Hs S3 S5 S12 S13 S14 Hra Hos HB
    iintro %f' %hret Hs Hra Hos HB
    iapply K $$ %f' %hret [Hs Hj Hos HB Hback HT] Hra
    isplitl [Hs]
    · iexact Hs
    isplitl [Hj]
    · iexact Hj
    isplitl [Hos]
    · iexact Hos
    ispecialize Hback $$ %_ HB HT
    iexact Hback
  rw [if_neg (fun e => h2 ((xld_cmp t 2 ht256 (by decide)).1 e))] at hrip
  rw [if_neg h2]
  ispecialize Hback $$ %_ HB HT
  iapply xld_gen (E := E) (Φ := Φ) (Gr := Gr) (os := os) (pm := pm) hcfg hrip h4' h3'
    h5' h15'' hpr' hx hal hsl (by simp only [List.length_append]; omega) $$ Hc HR HΦ Hs S3 S5 S12 S13 S14 Hra Hos Hback
  iintro %f' %hret Hs Hra Hos HS
  iapply K $$ %f' %hret [Hs Hj Hos HS] Hra
  isplitl [Hs]
  · iexact Hs
  isplitl [Hj]
  · iexact Hj
  isplitl [Hos]
  · iexact Hos
  iexact HS

end main

end SafeJIT.X86.Sep
