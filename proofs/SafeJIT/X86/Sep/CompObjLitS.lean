/-
`object_literal` (`0x403794`): a string key (`0x4037ce`): copy `cur`'s string into a fresh
`xmalloc(len + 1)` block, NUL-terminate it, and check it has no NUL (`strlen(k) == len`, else
`syntax_error`); then intern it (`CompObjLitN`).
-/
import SafeJIT.X86.Sep.CompObjLitN

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

/-- A NUL-terminated buffer up to its first NUL. -/
theorem ol_pre0 : ∀ l : List Byte, ∃ p q : List Byte, l ++ [0] = p ++ 0 :: q ∧ 0 ∉ p
  | [] => ⟨[], [], rfl, by simp⟩
  | a :: l => by
    by_cases ha : a = 0
    · exact ⟨[], l ++ [0], by simp [ha], by simp⟩
    · obtain ⟨p, q, h, h0⟩ := ol_pre0 l
      refine ⟨a :: p, q, congrArg (a :: ·) h, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => ha h.symm, h0⟩

theorem ol_pre_eq {l p q : List Byte} (h : l ++ [0] = p ++ 0 :: q) (hl : p.length = l.length) :
    p = l ∧ q = [] := by
  have hlen := congrArg List.length h
  simp at hlen
  have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hq
  exact ⟨(List.append_cancel_right h).symm, rfl⟩

theorem ol_pre_le {l p q : List Byte} (h : l ++ [0] = p ++ 0 :: q) : p.length ≤ l.length := by
  have hlen := congrArg List.length h
  simp at hlen
  omega

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_prop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.parse_prec_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.prop_index_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4037ce`: a string key `cur` (kind `2`). -/
theorem ol_str (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * (ppS (n + 1) + 14) + 8 ≤ G0[4]!.toNat) (hn : n ≤ 1000) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} (hok : ExprOk e0 e opn 1)
    {o : Nat} {ln : BitVec 32} {t1 t2 : Tok} (hk : t1.kind = 2#32)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4037ce#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : OlG G0 (f .GPR)) :
    ⊢ codeAt 0x403794#64 olCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ □ olH E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗
      olFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ olLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ lxAt G0[7]! src bs o ln -∗ tokAtX (G0[7]! + 32#64) src bs t1 -∗
      tokAtX (G0[7]! + 80#64) src bs t2 -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗
      emAt s e -∗ lvCs s e -∗ lcAt s ls e.nlocals -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HPI #HC #HΦ #Hsrc #IH HF Lo HW HGl HV HL T1 T2 Hfs HE Hcs Hlc HN
  ihave %hpm := lx_pm' $$ HC
  ihave #Ht := lx_text' $$ HC
  ihave #HRt := (SafeJIT.X86.Sep.cCtx_rt.trans SafeJIT.X86.Sep.rtCtx_rt) $$ HC
  have hp1 := ppS_le (n + 1)
  have hp0 := ppS_ge (n + 1)
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  icases D1 with (%hne | #Hstr)
  · exact absurd hk hne
  generalize hG0 : f .GPR = Gr at *
  have h3 : Gr[3]! = G0[7]! := hG.1
  have hl31 : t1.sb.length < 2 ^ 31 := by omega
  have q72 : G0[7]! + 32#64 + 40#64 = G0[7]! + 72#64 := by bv_omega
  have q64 : G0[7]! + 32#64 + 32#64 = G0[7]! + 64#64 := by bv_omega
  rw [q72, ptsN_eq_bytes 4 (G0[7]! + 72#64), q64, ptsN_eq_bytes 8 (G0[7]! + 64#64)]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, Herr, HA, HW⟩
  -- `xmalloc(len + 1)`
  ihave ⟨Hb, Hs16, S1⟩ := lo_open 16 (by omega) hsl (a := G0[4]! - 96 - 128) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w0]
  xstep Hc with Q1 (v := BitVec.ofNat 32 t1.sb.length)
  all_goals try rw [h3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  have hs96 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 96 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4037dc#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs96])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : OlG G0 (f .GPR) := by olg
  have c4 : (f .GPR)[4]! = G0[4]! - 96 := by oreg; exact hs96
  have c7 : (f .GPR)[7]! = BitVec.ofNat 64 (t1.sb.length + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [gpr32]; rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [← ei_sx (n := t1.sb.length + 1) (by omega)]; congr 1
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have M := xmalloc_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl hpm
  rw [c4, c7] at M
  iapply M $$ Ht HRt HΦ Hs16 Hos HSt Herr HA S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hm, HA, Hs16, Hos, HSt, Herr⟩ S0
  subst hra1
  clear M
  have hG2 : OlG G0 (f2 .GPR) := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 88 := by rw [h42]; bv_omega
  have hxs : xmSize (BitVec.ofNat 64 (t1.sb.length + 1)) = t1.sb.length + 1 := by
    unfold xmSize
    have : t1.sb.length + 1 < 2 ^ 64 := by omega
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
    simp; omega
  rw [hxs]
  clear hk2 hgpr hrip h42 e1 e2 e3 c4 c7 hG1 hG hcfg h4 hs96 h3
  generalize hG2' : f2 .GPR = G2 at *
  generalize hbuf : G2[0]! = buf at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := lo_close 16 (by omega) hsl (a := G0[4]! - 96 - 128) (by bv_omega) $$ Hb Hs16 S0
  unfold mblock
  icases Hm with ⟨%hmb, -, -, HB⟩
  ihave HB := (show bytesAt buf rwPerm (List.replicate (t1.sb.length + 1) 0) ⊢
    bytesAt buf rwPerm (List.replicate t1.sb.length 0 ++ [0]) by rw [List.replicate_succ']) $$ HB
  ihave ⟨HB, HZ⟩ := (bytesQ_append _ _ _).1 $$ HB
  have g3 : G2[3]! = G0[7]! := hG2.1
  -- copy the string
  xstep Hc with Q1 (v := BitVec.ofNat 32 t1.sb.length)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  xstep Hc with St1 (v := t1.str)
  all_goals try (first | rw [g3] | kept g3)
  all_goals try (pside)
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  xstep Hc
  xstep Hc
  have m6 : (f2 .GPR)[Functions.RSI]! = t1.str := by simp only [Functions.RSI]; oreg
  have m7 : (f2 .GPR)[Functions.RDI]! = buf := by
    simp only [Functions.RDI]; oreg; try exact hbuf
  have m2 : ((f2 .GPR)[Functions.RCX]!).toNat = t1.sb.length := by
    simp only [Functions.RCX]; oreg; rw [ei_sx hl31]; simp; omega
  have a5 : (f2 .GPR)[5]! = buf := by oreg; try exact hbuf
  have hG3 : OlG G0 (f2 .GPR) := by olg
  have a4 : (f2 .GPR)[4]! = G0[4]! - 88 := by oreg; exact g4
  ihave ⟨Hsb, -⟩ := (bytesQ_append t1.sb [0] t1.str).1 $$ Hstr
  iapply (wp_movsb (a := 0x403794#64) (bs := olCode) (N := t1.sb.length) (dq := .discard)
    (ps := rwPerm) (pd := rwPerm) (src := t1.sb) (dst := List.replicate t1.sb.length 0) hcfg hrip
    (by decide) m6 m7 m2 (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    rfl (by simp) rfl rfl rfl) $$ Hc Hsb HB
  inext
  iintro - HB %f3 %hm3
  obtain ⟨hcfg3, hrip3, hg3, -⟩ := hm3
  simp only [vectorUpdate, Functions.RSI, Functions.RDI, Functions.RCX] at hg3
  have hG4 : OlG G0 (f3 .GPR) := by
    rw [hg3]; repeat (first | assumption | refine OlG.set ?_ (by decide) _)
  have b4 : (f3 .GPR)[4]! = G0[4]! - 88 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact a4
  have b5 : (f3 .GPR)[5]! = buf := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact a5
  replace hrip3 : f3 .RIP = 0x4037ec#64 := by rw [hrip3]; rfl
  clear hg3 hgpr hrip hcfg hG2 hG3 g4 a4 a5 m6 m7 m2 g3 hbuf
  generalize hG3' : f3 .GPR = G3 at *
  have g3 : G3[3]! = G0[7]! := hG4.1
  rw [List.length_replicate]
  ihave HB := (bytesQ_append t1.sb [0] buf).2 $$ [HB HZ]
  · iframe
  -- `k[len] = 0`
  xstep Hc
  xstep Hc with Q1 (v := BitVec.ofNat 32 t1.sb.length)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have k5 : (f3 .GPR)[5]! = buf := by oreg; exact b5
  have k0 : (f3 .GPR)[0]! = BitVec.ofNat 64 t1.sb.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, ei_sx hl31]
  have hc : t1.sb.length < (t1.sb ++ [0]).length := by simp
  xstep Hc with HB writes ((t1.sb ++ [0]).set t1.sb.length 0)
  all_goals try simp only [k5, k0, b5, ei_sx hl31, BitVec.add_zero]
  all_goals try exact (huser t1.sb.length hc).canonical
  all_goals try exact hdat.readable hfit rfl hc
  all_goals try exact hdat.writable hfit rfl hc
  all_goals try exact writes_store1 hc _
  all_goals try exact hdat.store1 (by omega) hc _
  have hset : (t1.sb ++ [0]).set t1.sb.length 0 = t1.sb ++ [0] := by simp
  rw [hset]
  obtain ⟨p, q, hpq, hp0⟩ := ol_pre0 t1.sb
  have hple := ol_pre_le hpq
  rw [hpq, show p ++ 0 :: q = (p ++ [0]) ++ q by simp]
  ihave ⟨HP, HQ⟩ := (bytesQ_append (p ++ [0]) q buf).1 $$ HB
  -- `strlen(k)`
  ihave ⟨Hb, Hs0, S1⟩ := lo_open 0 (by omega) hsl (a := G0[4]! - 96 - 0) (by bv_omega) $$ Lo
  ihave ⟨⟨%w1, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 96) w1]
  have hs : (f3 .GPR)[4]! = G0[4]! - 88 := by oreg; exact b4
  have d5 : (f3 .GPR)[5]! = buf := by oreg; exact b5
  have hG5 : OlG G0 (f3 .GPR) := by olg
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4037fd#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; pside hs)
  rw [bytesOf_qword ra2]
  have c4 : (f3 .GPR)[4]! = G0[4]! - 96 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs]; bv_omega
  have c7 : (f3 .GPR)[7]! = buf := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, d5, b5]
  have c5 : (f3 .GPR)[5]! = buf := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, d5, b5]
  have hG6 : OlG G0 (f3 .GPR) := by olg
  have M := strlen_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    (dq := .own 1) (pm := rwPerm) (s := p) hcfg hrip hp0 rfl rfl
  rw [c4, c7] at M
  iapply M $$ Ht HP S0
  iintro %f4 %⟨hcfg4, hrip4, hg4⟩ HP S0
  rw [hra2] at hrip4
  clear M hra2
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := lo_close 0 (by omega) hsl (a := G0[4]! - 96 - 0) (by bv_omega) $$ Hb Hs0 S0
  ihave HW : rtWorld $$ [Hos HSt Herr HA HW]
  · unfold rtWorld; iexists os; iframe Hos HSt Herr HA HW
  have hG7 : OlG G0 (f4 .GPR) := by
    rw [hg4]; exact (hG6.set (by decide) _).set (by decide) _
  have n4 : (f4 .GPR)[4]! = G0[4]! - 88 := by
    rw [hg4]; simp (disch := decide) only [vector_set!_getElem!_self, c4]; bv_omega
  have n5 : (f4 .GPR)[5]! = buf := by
    rw [hg4]; simp (disch := decide) only [vector_set!_getElem!_ne, c5]
  have n0 : (f4 .GPR)[0]! = BitVec.ofNat 64 p.length := by
    rw [hg4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hg4 hgpr hrip hcfg hG4 hG5 hG6 c4 c5 c7 d5 hs b4 b5 k5 k0
  generalize hG4' : f4 .GPR = G4 at *
  have g3' : G4[3]! = G0[7]! := hG7.1
  xstep Hc
  xstep Hc with Q1 (v := BitVec.ofNat 32 t1.sb.length)
  all_goals try rw [g3']
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  xstep Hc
  xstep Hc
  rw [n0, ei_sx hl31] at hrip
  split at hrip
  · -- no NUL inside: intern it
    rename_i hc
    have h1 : BitVec.ofNat 64 p.length - BitVec.ofNat 64 t1.sb.length = 0 := by
      revert hc
      by_cases hne : BitVec.ofNat 64 p.length - BitVec.ofNat 64 t1.sb.length = 0
      · intro _; exact hne
      · rw [show (BitVec.ofNat 64 p.length - BitVec.ofNat 64 t1.sb.length == 0) = false from
          beq_eq_false_iff_ne.mpr hne]
        intro h; exact absurd h (by decide)
    have hpl : p.length = t1.sb.length := by bv_omega
    obtain ⟨hp, hq⟩ := ol_pre_eq hpq hpl
    subst hp hq
    rw [List.append_nil]
    imod bytesQ_persist _ _ _ $$ HP with #HP
    ihave #Hgn : gName buf $$ [HP]
    · unfold gName; iexists rwPerm, t1.sb; isplitr
      · ipureintro; rfl
      unfold cstrQ; isplitr
      · ipureintro; exact hp0
      iexact HP
    ihave St1 := ptsN_of_bytes $$ St1
    ihave Q1 := ptsN_of_bytes $$ Q1
    rw [← q72, ← q64]
    ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 []
    · iright; iexact Hstr
    ihave HT := cTkX_intro $$ HL T1 T2
    ihave HP : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    iapply (ol_name hpr' hal hsl hn hbs hsrc hok hcfg hrip (by kept n4) (by olg) (by kept n5)) $$ Hc
      HPI HC HΦ Hsrc Hgn IH HF Lo HW HGl HV HP HN
  · -- `syntax_error("property name contains a NUL character")`
    ihave ⟨Hb, Hs222, S1⟩ := lo_open 224 (by omega) hsl (a := G0[4]! - 96 - 1792) (by bv_omega) $$ Lo
    ihave ⟨⟨%w2, S0⟩, -⟩ := slots_succ.1 $$ S1
    rw [ptsN_eq_bytes 8 (G0[4]! - 96) w2]
    xstep Hc
    xstep Hc
    have hs' : (f4 .GPR)[4]! = G0[4]! - 88 := by kept n4
    obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x403815#64 := ⟨_, rfl⟩
    xstep Hc with S0 writes (bytesOf 8 ra3)
    all_goals try (subst hra3; pside hs')
    have h4c : (f4 .GPR)[4]! = G0[4]! - 96 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, n4]
      bv_omega
    have h7c : (f4 .GPR)[7]! = 0x418738#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
      (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h7c]; exact ol_msg) (by decide)
      (by decide)
    rw [h4c] at M
    iapply M $$ HC HV Hs222 HW HΦ

end

end SafeJIT.X86.Sep
