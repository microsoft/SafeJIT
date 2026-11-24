/-
`prop_name` (`0x401d70`): the copy-and-intern path and the entry (the error path and the advance
are in `CompPropNameAdv`).
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompPropNameAdv
import SafeJIT.X86.Sep.Intf.Memcpy
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.Intf.PropIndex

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.memcpy_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.prop_index_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x401d83`: copy `cur`'s text into a fresh `xmalloc(len + 1)` block, NUL-terminate it, intern
it with `prop_index` and advance. -/
theorem pn_ok (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hsl : 1976 ≤ G0[4]!.toNat)
    (hbs : bs.length ≤ 2 ^ 30) {t : Tok} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x401d83#64) (h4 : (f .GPR)[4]! = G0[4]! - 72) (h3 : (f .GPR)[3]! = G0[7]!)
    (h7 : (f .GPR)[7]! = G0[7]!) (h12 : (f .GPR)[12]! = G0[12]!)
    (h13 : (f .GPR)[13]! = G0[13]!) (h14 : (f .GPR)[14]! = G0[14]!) (h15 : (f .GPR)[15]! = G0[15]!) :
    ⊢ codeAt 0x401d70#64 pnCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      pnFr E Φ ra dq' pm' fa src bs G0 -∗ rtWorld -∗ propsInv -∗ cpVarsF fa -∗
      eiRest G0[7]! src bs -∗ tokAtX (G0[7]! + 32#64) src bs t -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc HF HW HP HV HR T
  ihave Hpm := lx_pm' $$ HC
  icases Hpm with %hpm
  ihave #Ht := lx_text' $$ HC
  ihave #HRt := (SafeJIT.X86.Sep.cCtx_rt.trans SafeJIT.X86.Sep.rtCtx_rt) $$ HC
  generalize hG : f .GPR = Gr at *
  ihave ⟨%hb, X1, N1, T⟩ := tk_sl $$ T
  icases HF with ⟨H3, H5, Htmp, Hs, Hra, K⟩
  ihave ⟨Hs, Hs16⟩ := (slots_split (b := G0[4]! - 208) 220 17 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs16, Hr⟩ := (slots_split (b := G0[4]! - 80) 16 1 (by bv_omega)).1 $$ Hs16
  ihave ⟨⟨%w3, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 80) w3]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Herr, HA, HW⟩
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  rw [q48, ptsN_eq_bytes 4 (G0[7]! + 48#64)]
  xstep Hc with N1 (v := BitVec.ofNat 32 t.len)
  all_goals try rw [h7]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401d91#64 := ⟨_, rfl⟩
  have hs : (f .GPR)[4]! = G0[4]! - 72 := by kept h4
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (subst hra1; pside hs)
  rw [bytesOf_qword ra1]
  have hl31 : t.len < 2 ^ 31 := by omega
  have c4 : (f .GPR)[4]! = G0[4]! - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have c7 : (f .GPR)[7]! = BitVec.ofNat 64 (t.len + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [gpr32]; rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [← ei_sx (n := t.len + 1) (by omega)]; congr 1
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have hk : (f .GPR)[3]! = G0[7]! ∧ (f .GPR)[12]! = G0[12]! ∧ (f .GPR)[13]! = G0[13]! ∧
      (f .GPR)[14]! = G0[14]! ∧ (f .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, h3, h12, h13, h14, h15]
  have M := xmalloc_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl hpm
  rw [c4, c7] at M
  ihave Hs16 := slots_mv (b := G0[4]! - 80 - 128) (by bv_omega) $$ Hs16
  iapply M $$ Ht HRt HΦ Hs16 Hos HSt Herr HA Hr
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hm, HA, Hs16, Hos, HSt, Herr⟩ Hr
  subst hra1
  clear M
  obtain ⟨k3, k12, k13, k14, k15⟩ := hk
  have gk : (f2 .GPR)[3]! = G0[7]! ∧ (f2 .GPR)[12]! = G0[12]! ∧ (f2 .GPR)[13]! = G0[13]! ∧
      (f2 .GPR)[14]! = G0[14]! ∧ (f2 .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hk2 _ (by decide)] <;> assumption
  have g4 : (f2 .GPR)[4]! = G0[4]! - 72 := by rw [h42]; bv_omega
  have hxs : xmSize (BitVec.ofNat 64 (t.len + 1)) = t.len + 1 := by
    unfold xmSize
    have : t.len + 1 < 2 ^ 64 := by omega
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
    simp; omega
  rw [hxs]
  clear hk2 hgpr hrip h42 e1 e2 e3 k3 k12 k13 k14 k15
  generalize hG2 : f2 .GPR = G2 at *
  generalize hbuf : G2[0]! = buf at *
  unfold mblock
  icases Hm with ⟨%hmb, -, -, HB⟩
  ihave Hs16 := slots_mv (b := G0[4]! - 208) (by bv_omega) $$ Hs16
  ihave HB := (show bytesAt buf rwPerm (List.replicate (t.len + 1) 0) ⊢
    bytesAt buf rwPerm (List.replicate t.len 0 ++ [0]) by rw [List.replicate_succ']) $$ HB
  ihave ⟨HB, HZ⟩ := (bytesQ_append _ _ _).1 $$ HB
  have g3 : G2[3]! = G0[7]! := gk.1
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  rw [q40, ptsN_eq_bytes 8 (G0[7]! + 40#64)]
  xstep Hc with N1 (v := BitVec.ofNat 32 t.len)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have e3 := hgpr
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t.off)
  all_goals try (first | rw [g3] | kept g3)
  all_goals try (pside)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  xstep Hc
  ihave Hr := p_slot_of_qword $$ Hr
  ihave ⟨⟨%w4, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 80) w4]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x401da1#64 := ⟨_, rfl⟩
  have hs : (f2 .GPR)[4]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4
  xstep Hc with Hr writes (bytesOf 8 ra2)
  all_goals try (subst hra2; pside hs)
  rw [bytesOf_qword ra2]
  have c4 : (f2 .GPR)[4]! = G0[4]! - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
  have c6 : (f2 .GPR)[6]! = src + BitVec.ofNat 64 t.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c7 : (f2 .GPR)[7]! = buf := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hbuf]
  have c2 : (f2 .GPR)[2]!.toNat = ((bs.drop t.off).take t.len).length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [ei_sx hl31]; simp; omega
  have hk : (f2 .GPR)[3]! = G0[7]! ∧ (f2 .GPR)[12]! = G0[12]! ∧ (f2 .GPR)[13]! = G0[13]! ∧
      (f2 .GPR)[14]! = G0[14]! ∧ (f2 .GPR)[15]! = G0[15]! := by
    obtain ⟨k3, k12, k13, k14, k15⟩ := gk
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, k3, k12, k13, k14, k15]
  ihave #HT := cstr_sub t.off t.len (by omega) $$ Hsrc
  have M := memcpy_spec (E := E) (Φ := Φ) (bs := (bs.drop t.off).take t.len)
    (ds := List.replicate t.len 0) (ra := ra2) (dq := .discard) (dq' := .own 1) (pm := rwPerm)
    (pd := rwPerm) (pm' := rwPerm) hcfg hrip c2 (by simp; omega) rfl ⟨rfl, rfl⟩ rfl
  rw [c4, c6, c7] at M
  iapply M $$ Ht HT HB Hr
  iintro %f3 %⟨hcfg3, hrip3, r1, r8, hg3⟩ - HB Hr
  subst hra2
  clear M
  have k0 : (f3 .GPR)[0]! = buf := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c7]
  have k4 : (f3 .GPR)[4]! = G0[4]! - 72 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_self, c4]; bv_omega
  have gk : (f3 .GPR)[3]! = G0[7]! ∧ (f3 .GPR)[12]! = G0[12]! ∧ (f3 .GPR)[13]! = G0[13]! ∧
      (f3 .GPR)[14]! = G0[14]! ∧ (f3 .GPR)[15]! = G0[15]! := by
    obtain ⟨k3, k12, k13, k14, k15⟩ := hk
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hg3] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, k3, k12, k13, k14, k15]
  rw [c7]
  clear hk hg3 c2 c4 c6 c7 hgpr
  generalize hG3 : f3 .GPR = G3 at *
  generalize hnm : List.take t.len (List.drop t.off bs) = nm at *
  have hnl : nm.length = t.len := by rw [← hnm]; simp; omega
  rw [List.length_replicate]
  ihave HB := (bytesQ_append nm [0] buf).2 $$ [HB HZ]
  · rw [hnl]; iframe
  xstep Hc
  have k7 : (f3 .GPR)[7]! = buf := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, k0]
  have k3 : (f3 .GPR)[3]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, gk.1]
  xstep Hc with N1 (v := BitVec.ofNat 32 t.len)
  all_goals try (first | rw [k3] | rw [gk.1])
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have a7 : (f3 .GPR)[7]! = buf := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k0]
  have a0 : (f3 .GPR)[0]! = BitVec.ofNat 64 t.len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, ei_sx hl31]
  have hc : t.len < (nm ++ [0]).length := by simp; omega
  xstep Hc with HB writes ((nm ++ [0]).set t.len 0)
  all_goals try simp only [a7, a0, k0, ei_sx hl31]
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
  ihave #Hgn : gName buf $$ [HB]
  · unfold gName; iexists rwPerm, nm; isplitr
    · ipureintro; rfl
    unfold cstrQ; isplitr
    · ipureintro; exact h0n
    iexact HB
  ihave T := T $$ X1 N1
  ihave HW : rtWorld $$ [Hos HSt Herr HA HW]
  · unfold rtWorld; iexists os; iframe Hos HSt Herr HA HW
  ihave Hr := p_slot_of_qword $$ Hr
  ihave ⟨⟨%w5, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (G0[4]! - 80) w5]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x401db1#64 := ⟨_, rfl⟩
  have hs : (f3 .GPR)[4]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k4
  obtain ⟨k3, k12, k13, k14, k15⟩ := gk
  xstep Hc with Hr writes (bytesOf 8 ra3)
  all_goals try (subst hra3; pside hs)
  rw [bytesOf_qword ra3]
  have c4 : (f3 .GPR)[4]! = G0[4]! - 80 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs, k4]; bv_omega
  have c7 : (f3 .GPR)[7]! = buf := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k0]
  have gk : (f3 .GPR)[3]! = G0[7]! ∧ (f3 .GPR)[12]! = G0[12]! ∧ (f3 .GPR)[13]! = G0[13]! ∧
      (f3 .GPR)[14]! = G0[14]! ∧ (f3 .GPR)[15]! = G0[15]! := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, k3, k12, k13, k14, k15]
  ihave #HRc := cCtx_rt $$ HC
  have M := prop_index_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega)
  rw [c4, c7] at M
  ihave Hs := slots_cat 220 16 (by bv_omega) $$ Hs Hs16
  ihave ⟨Hs, Hs200⟩ := (slots_split (b := G0[4]! - 1696) 34 202 (by bv_omega)).1 $$ Hs
  ihave Hs200 := slots_mv (b := G0[4]! - 80 - 1616) (by bv_omega) $$ Hs200
  iapply M $$ HRc HΦ Hgn Hs200 HP HW Hr
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨%i, %hi0, #Hpn, Hs200, HP, HW⟩ Hr
  subst hra3
  clear M
  ihave %hi := (show propName i ⊢ ⌜i < 4096⌝ by
    unfold propName; iintro ⟨%a, %h, -⟩; ipureintro; exact h) $$ Hpn
  ihave Hs200 := slots_mv (b := G0[4]! - 1696) (by bv_omega) $$ Hs200
  ihave Hs := slots_cat 34 202 (by bv_omega) $$ Hs Hs200
  ihave Hr := p_slot_of_qword $$ Hr
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs Hr
  ihave HF : pnFr E Φ ra dq' pm' fa src bs G0 $$ [H3 H5 Htmp Hs Hra K]
  · unfold pnFr; iframe
  obtain ⟨k3, k12, k13, k14, k15⟩ := gk
  iapply (pn_adv hpr' hal hsl hbs hi hcfg4 hrip4 (by rw [h44]; bv_omega)
    (by rw [hk4 _ (by decide)]; exact k3) hi0
    (by rw [hk4 _ (by decide)]; exact k12) (by rw [hk4 _ (by decide)]; exact k13)
    (by rw [hk4 _ (by decide)]; exact k14) (by rw [hk4 _ (by decide)]; exact k15))
    $$ Hc HC HΦ Hsrc Hpn HF HW HP HV HR T

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
spec_holds prop_name_spec := by
  replace hrip : f .RIP = 0x401d70#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Hsrc Hs HW HP HV HT Hra K
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := pn_code $$ Ht
  ihave ⟨Hs, Hs9⟩ := (slots_split (b := G0[4]! - 72) 237 9 (by bv_omega)).1 $$ Hs
  ihave ⟨Htmp, Hs2⟩ := (slots_split (b := G0[4]! - 16) 7 2 (by bv_omega)).1 $$ Hs9
  ihave ⟨H3, H5⟩ := (slots_split (b := G0[4]! - 8) 1 1 (by bv_omega)).1 $$ Hs2
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ H3
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ H5
  rw [ptsN_eq_bytes 8 (G0[4]! - 16) w3, ptsN_eq_bytes 8 (G0[4]! - 8) w5]
  have hs0 : G0[4]! = G0[4]! - 0 := by bv_omega
  xstep Hc with H5 writes (bytesOf 8 G0[5]!)
  all_goals try pside hs0
  have hs : (f .GPR)[4]! = G0[4]! - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc with H3 writes (bytesOf 8 G0[3]!)
  all_goals try pside hs
  xstep Hc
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
  have r4 : (f .GPR)[4]! = G0[4]! - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  have r7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave K0 := ptsN_of_bytes $$ K0
  ihave T1 := tkX_close hb1 $$ K0 P1 X1 N1 L1 M1 S1 B1 P2 D1
  split at hrip
  · iapply (pn_err hal hsl hbs hsrc hcfg hrip r4 r7) $$ Hc HC HΦ Hsrc Hs HW HV T1
  ihave HF : pnFr E Φ ra dq' pm' fa src bs G0 $$ [H3 H5 Htmp Hs Hra K]
  · unfold pnFr; iframe
  ihave HR : eiRest G0[7]! src bs $$ [HL T2]
  · iexists o, ln, t2; iframe
  iapply (pn_ok hpr' hal hsl hbs hcfg hrip r4
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    r7
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))
    $$ Hc HC HΦ Hsrc HF HW HP HV HR T1

end

end SafeJIT.X86.Sep
