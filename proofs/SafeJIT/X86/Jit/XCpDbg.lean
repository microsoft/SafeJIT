import SafeJIT.X86.Jit.XCpDbgLoop
import SafeJIT.X86.Jit.XPcMap
import SafeJIT.X86.Jit.Intf.XCpDbg

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! # `compile_pass`'s debugging output after `install_code` (`xcp_dbg`)

`opt.trace_jit`'s line (`0x4117f0`, or the failure line at `0x411a10` if `install_code`
returned `NULL`) and `opt.dump_jit`'s header (`0x411830`) followed by the loop of
`XCpDbgLoop`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The facts the dump needs about the model's `pc_map`. -/
theorem xcd_model (i : Jit.JIn) :
    (Jit.compile i).pcMap.length = i.fc.len ∧
    (∀ (t : Nat) (w : Int), (Jit.compile i).pcMap[t]? = some w → 0 ≤ w →
      w ≤ (Jit.compile i).buf.length ∧ 0 ≤ i.fc.depthAt t) ∧
    (∀ w ∈ (Jit.compile i).pcMap, -1 ≤ w ∧ w ≤ (Jit.compile i).buf.length) := by
  rw [(Jit.xj_compile_facts i).1]
  have hlen : (Jit.xjLoopEnd i).pcMap.length = i.fc.len := by
    rw [Jit.xjLoopEnd_eq]; exact (Jit.xjtraj_pcMapOK i i.fc.len).1
  refine ⟨hlen, ?_, ?_⟩
  · intro t w hw hw0
    have ht : t < i.fc.len := by
      have := (List.getElem?_eq_some_iff.1 hw).1; omega
    obtain ⟨v, hv, -, h2⟩ := Jit.xjLoopEnd_pcMap i ht
    rw [hw] at hv; cases hv
    obtain ⟨m, -, hd, he⟩ := h2 hw0
    have := Jit.xj_traj_buf_le i m
    exact ⟨by omega, hd⟩
  · intro w hw
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨v, hv, h1, h2⟩ := Jit.xjLoopEnd_pcMap i (t := t) (by omega)
    rw [List.getElem?_eq_getElem ht] at hv
    cases hv
    refine ⟨h1, ?_⟩
    by_cases h0 : 0 ≤ (Jit.xjLoopEnd i).pcMap[t]
    · obtain ⟨m, -, -, he⟩ := h2 h0
      have := Jit.xj_traj_buf_le i m; omega
    · omega

theorem xcd_fnRo {p : Addr} {fi : FnInfo} : objAt p (.fn fi) ⊢ fnRo p fi := by
  unfold objAt objRo
  simp only [objRest]
  iintro ⟨-, -, -, -, H, -⟩
  iexact H

theorem xcd_fnbnd {fp : Addr} {fi : FnInfo} : fnRo fp fi ⊢ ⌜fi.fc.len ≤ 65535⌝ := by
  unfold fnRo
  iintro ⟨%h, -⟩
  ipureintro
  obtain ⟨⟨-, h1, -⟩, -⟩ := h
  exact h1

omit HG in
theorem xcd_sl6 {S : Addr} :
    slots S 6 ⊣⊢ slots S 1 ∗ slots (S + 8#64) 1 ∗ slots (S + 0x10#64) 1 ∗ slots (S + 0x18#64) 1 ∗
      slots (S + 0x20#64) 1 ∗ slots (S + 0x28#64) 1 :=
  (slots_split (b := S + 8#64) 1 5 (by bv_omega)).trans (sep_congr .rfl
    ((slots_split (a := S + 8#64) (b := S + 0x10#64) 1 4 (by bv_omega)).trans (sep_congr .rfl
      ((slots_split (a := S + 0x10#64) (b := S + 0x18#64) 1 3 (by bv_omega)).trans (sep_congr .rfl
        ((slots_split (a := S + 0x18#64) (b := S + 0x20#64) 1 2 (by bv_omega)).trans (sep_congr .rfl
          (slots_split (a := S + 0x20#64) (b := S + 0x28#64) 1 1 (by bv_omega)))))))))

variable [SafeJIT.Holds fprintf_spec.Stmt] [SafeJIT.Holds fputc_spec.Stmt] [SafeJIT.Holds fwrite_spec.Stmt]
  [SafeJIT.Holds strategy_spec.Stmt] [SafeJIT.Holds disasm_insn_spec.Stmt]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
/-- `0x411830` → `0x411963`: `opt.dump_jit`'s header and listing (`r15 = R`, `*R = v`). -/
theorem xcd_dump {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {Ee : Addr} {ob : List Byte}
    {S p pmp R v : Addr} {fi : FnInfo} {pq : Perm} {C : List Byte} {P : List Int} {gt : BitVec 32}
    {nj K : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x411830#64) (hS : (f .GPR)[4]! = S) (h15 : (f .GPR)[15]! = R)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diWx nj + 1 ≤ K) (hK1 : 197 ≤ K)
    (hpq : pq.r = true) (hC : C.length < 2 ^ 29) (hP : P.length = fi.fc.len) (hL : fi.fc.len ≤ 65535)
    (hPv : ∀ (t : Nat) (w : Int), P[t]? = some w → 0 ≤ w → w ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ w ∈ P, -1 ≤ w ∧ w < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ □ objAt p (.fn fi) -∗ □ ptsN R .discard rwPerm 8 v -∗
      □ bytesQ v .discard pq C -∗ bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
      xcpDbgFr S p pmp C.length gt -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗
      joinSt nj -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x411963#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[15]! = R⌝ -∗
        bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗ xcpDbgFr S p pmp C.length gt -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #HRo #Ho #HRv #HCv HP HF Hs HW Hg Hj K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xcd_dc $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave #O := xcd_ro 13 (by decide) $$ HRo
  rw [ptsN_eq_bytes 1 (&opt#64 + BitVec.ofNat 64 13)]
  generalize hG : f .GPR = G0 at *
  xstep Hc with O (v := ob.getD 13 0)
  all_goals try pside
  xstep Hc
  split at hrip <;> rename_i hb
  case isTrue =>
    iapply K $$ %f [] HP HF Hs HW Hg Hj
    ipureintro; exact ⟨hcfg, hrip, by rw [hgpr]; exact hS, by rw [hgpr]; exact h15⟩
  rw [← hgpr] at hS h15
  clear hzf hsf hpf hcf hof hb hgpr
  generalize hG1 : f .GPR = G1 at *
  unfold xcpDbgFr
  icases HF with ⟨H6, H30, H40, H48, H16c⟩
  rw [ptsN_eq_bytes 8 (S + 0x30#64), ptsN_eq_bytes 4 (S + 0x40#64), ptsN_eq_bytes 8 (S + 0x48#64),
    ptsN_eq_bytes 4 (S + 0x16c#64)]
  ihave ⟨H0, H8, H10, H18, H20, H28⟩ := xcd_sl6.1 $$ H6
  ihave ⟨%nm, %pn, %s, %⟨hpn, hnm, h0s, hsn⟩, #Hn, #Hs'⟩ := xcd_objAt_name $$ Ho
  ihave ⟨-, #O40, -, -⟩ := xcd_objAt_f $$ Ho
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave #Hnb := (show ptsN (p + 8#64) .discard rwPerm 8 nm ⊢ bytesQ (p + 8#64) .discard rwPerm (bytesOf 8 nm) by
    rw [ptsN_eq_bytes]) $$ Hn
  ihave #Hpb := (show ptsN &stderr#64 .discard rwPerm 8 pe ⊢ bytesQ &stderr#64 .discard rwPerm (bytesOf 8 pe) by
    rw [ptsN_eq_bytes]) $$ Hpe
  ihave #HRb := (show ptsN R .discard rwPerm 8 v ⊢ bytesQ R .discard rwPerm (bytesOf 8 v) by
    rw [ptsN_eq_bytes]) $$ HRv
  ihave #HB := (rtCtx_ro.trans (roImg_bytes xcd_ro_hd)) $$ HC
  ihave ⟨%w0, H0⟩ := xcd_unslot $$ H0
  xstep Hc with H30 (v := p)
  all_goals try (rw [hS]; first | pside | mside)
  xstep Hc with H40 (v := BitVec.ofNat 32 C.length)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS])
  all_goals try (rw [hS]; first | pside | mside)
  xstep Hc
  xstep Hc
  xstep Hc with Hpb (v := pe)
  all_goals try (first | pside | mside)
  xstep Hc with H16c (v := gt)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS])
  all_goals try (rw [hS]; first | pside | mside)
  xstep Hc with Hnb (v := nm)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (first | pside | mside)
  xstep Hc with HRb (v := v)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h15])
  all_goals try (rw [h15]; first | pside | mside)
  all_goals try (first | pside | mside)
  xstep Hc with H0 writes (bytesOf 8 p)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS])
  all_goals try (rw [hS]; first | pside | mside)
  xstep Hc
  ihave ⟨Hs, Hr⟩ := (xcd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
  ihave ⟨%w, Hr⟩ := xcd_unslot $$ Hr
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x41186f#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra)
  all_goals try (rw [hS])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hS])
  all_goals try (subst hra; mside)
  have q4 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hS]; rfl
  have q6 : (f .GPR)[6]! = 0x419c68#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q2 : (f .GPR)[2]! = nm := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  obtain ⟨mr, hmr, hV⟩ := xcd_hd_fmt nm (f .GPR)[1]! (f .GPR)[8]! pn s hnm hpn h0s
  have M := xcd_fprintf (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra) (dqf := .discard)
    (pf := pm) (fs := xcdHdF) (args := [nm, (f .GPR)[1]!, (f .GPR)[8]!]) (ss := [⟨nm, .discard, pn, s⟩])
    hcfg hrip q4 hal hK hK1 q7 hpm (by decide +kernel) (by decide +kernel)
    (fun R hR => xcd_hd_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2)
      (hR.2.1 3 (by decide) (by decide)) (hR.2.1 4 (by decide) (by decide))) hV (by omega)
  rw [q6] at M
  ihave HSs : strsAt [⟨nm, .discard, pn, s⟩] $$ []
  · simp only [strsAt]; iframe Hs'
  iapply M $$ HC Hpe Hs HW HB HSs Hr
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW - -
  rw [hra] at hrip1
  have k : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = (f .GPR)[i]! := hk1
  have k4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
  have k12 : (f1 .GPR)[12]! = pe := by
    rw [k 12 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k13 : (f1 .GPR)[13]! = v := by
    rw [k 13 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k15 : (f1 .GPR)[15]! = R := by
    rw [k 15 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  clear hgpr hk1 h41 k M hzf hsf hpf hcf hof
  generalize hG2 : f1 .GPR = G2 at *
  xstep Hc with H0 (v := p)
  all_goals try (rw [k4]; first | pside | mside)
  xstep Hc with O40 (v := BitVec.ofNat 32 fi.fc.len)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
  all_goals try (first | pside | mside)
  have e0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.len := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  split at hrip <;> rename_i hb
  · exfalso; rw [e0, xcd_msbN _ (by omega)] at hb; simp at hb
  ihave ⟨%w28, H28⟩ := xcd_unslot $$ H28
  xstep Hc with H28 writes (bytesOf 8 R)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try rw [k4]
  all_goals try rw [k15]
  all_goals try (first | pside | mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave H0 := xcd_slot $$ H0
  iapply xcd_loop (pc := 0) (st := 0) (R := R) (pmp := pmp) (p := p) (v := v) (pe := pe)
    (K := K) (nj := nj) (fi := fi) (C := C) (P := P) (pq := pq) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> first | rfl | assumption | (apply BitVec.eq_of_toNat_eq; simp; try omega))
    (Nat.zero_le _) (Nat.zero_le _) hal hK hKd hK1 hpq hC hP hL hPv hP1 $$
    HC HΦ Hpe Ho HCv HP H0 H8 H10 H18 H20 H28 H40 H48 Hs HW Hg Hj
  iintro %f' %hf' HP H0 H8 H10 H18 H20 H28 H40 H48 Hs HW Hg Hj
  ihave H28 := xcd_slot $$ H28
  iapply K $$ %f' [] HP [H0 H8 H10 H18 H20 H28 H30 H40 H48 H16c] Hs HW Hg Hj
  · ipureintro; exact hf'
  iframe H30 H40 H48 H16c
  iapply xcd_sl6.2; iframe

omit [SafeJIT.Holds fprintf_spec.Stmt] [SafeJIT.Holds fputc_spec.Stmt] [SafeJIT.Holds fwrite_spec.Stmt]
  [SafeJIT.Holds strategy_spec.Stmt] [SafeJIT.Holds disasm_insn_spec.Stmt] in
theorem xcd_frO {S p pmp : Addr} {n : Nat} {gt : BitVec 32} :
    xcpDbgFr S p pmp n gt ⊣⊢ slots S 6 ∗ ptsN (S + 0x30#64) (.own 1) rwPerm 8 p ∗
      bytesAt (S + 0x40#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 n)) ∗
      ptsN (S + 0x48#64) (.own 1) rwPerm 8 pmp ∗ bytesAt (S + 0x16c#64) rwPerm (bytesOf 4 gt) := by
  unfold xcpDbgFr
  rw [ptsN_eq_bytes 4 (S + 0x40#64), ptsN_eq_bytes 4 (S + 0x16c#64)]
  exact .rfl

set_option maxHeartbeats 4000000 in
/-- `xcd_dump` for the model's compilation, with `pc_map`'s `malloc` block. -/
theorem xcd_dumpM {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {Ee : Addr} {ob : List Byte}
    {S p pmp R v : Addr} {fi : FnInfo} {i : Jit.JIn} {gt : BitVec 32} {nj K : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x411830#64) (hS : (f .GPR)[4]! = S) (h15 : (f .GPR)[15]! = R)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diWx nj + 1 ≤ K) (hK1 : 197 ≤ K)
    (hi : i.fc = fi.fc) (hC : (Jit.compile i).buf.length < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ □ objAt p (.fn fi) -∗ □ ptsN R .discard rwPerm 8 v -∗
      □ codeAt v (Jit.compile i).buf -∗
      mblock pmp (4 * (Jit.compile i).pcMap.length) (xjI32 ((Jit.compile i).pcMap.map (BitVec.ofInt 32))) -∗
      xcpDbgFr S p pmp (Jit.compile i).buf.length gt -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗
      rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ g', ⌜Cfg g' ∧ (g' .RIP = 0x411963#64 ∧ (g' .GPR)[15]! = R ∨ g' .RIP = 0x411960#64) ∧
          (g' .GPR)[4]! = S⌝ -∗
        mblock pmp (4 * (Jit.compile i).pcMap.length) (xjI32 ((Jit.compile i).pcMap.map (BitVec.ofInt 32))) -∗
        xcpDbgFr S p pmp (Jit.compile i).buf.length gt -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #HRo #Ho #HRv #HCv HM HF Hs HW Hg Hj K
  ihave %hL := (xcd_fnRo.trans xcd_fnbnd) $$ Ho
  obtain ⟨hPl, hPv, hP1⟩ := xcd_model i
  rw [hi] at hPl hPv
  unfold mblock
  icases HM with ⟨%hmb, Hh, Hpad, HP⟩
  iapply xcd_dump (pq := ⟨true, false, true⟩) (P := (Jit.compile i).pcMap) hcfg hrip hS h15 hal hK hKd hK1
    rfl hC hPl hL hPv (fun w hw => ⟨(hP1 w hw).1, by have := (hP1 w hw).2; omega⟩) $$
    HC HΦ HRo Ho HRv HCv HP HF Hs HW Hg Hj
  iintro %f' %⟨hc', hr', h4', h15'⟩ HP HF Hs HW Hg Hj
  iapply K $$ %f' [] [Hh Hpad HP] HF Hs HW Hg Hj
  · ipureintro; exact ⟨hc', .inl ⟨hr', h15'⟩, h4'⟩
  · iframe; ipureintro; exact hmb

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
spec_holds xcp_dbg := by
  unfold xicOut
  iintro #HC #HΦ #HRo #Ho #HX HM HF Hs HW Hg Hj K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xcd_dc $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave #O := xcd_ro 12 (by decide) $$ HRo
  rw [ptsN_eq_bytes 1 (&opt#64 + BitVec.ofNat 64 12)]
  generalize hG : g .GPR = G0 at *
  xstep Hc with O (v := ob.getD 12 0)
  all_goals try pside
  xstep Hc
  xstep Hc
  have a0 : (f .GPR)[0]! = R := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h0
  have a15 : (f .GPR)[15]! = R := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h0
  have a4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hS
  have a5 : (f .GPR)[5]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  split at hrip <;> rename_i hb
  case isTrue =>
    clear hzf hsf hpf hcf hof hb hgpr
    generalize hG1 : f .GPR = G1 at *
    xstep Hc
    xstep Hc
    split at hrip <;> rename_i hb2
    case isTrue =>
      icases HX with (%hR0 | ⟨%v, #HRv, #HCv⟩)
      · exfalso; rw [a0, hR0] at hb2; simp at hb2
      · iapply xcd_dumpM hcfg hrip (by rw [hgpr]; exact a4) (by rw [hgpr]; exact a15) hal hK hKd hK1 hi hC $$
          HC HΦ HRo Ho HRv HCv HM HF Hs HW Hg Hj K
    case isFalse =>
      xstep Hc
      iapply K $$ %f [] HM HF Hs HW Hg Hj
      ipureintro; exact ⟨hcfg, .inr hrip, by rw [hgpr]; exact a4⟩
  clear hzf hsf hpf hcf hof hb hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%nm, %pn, %s, %⟨hpn, hnm, h0s, hsn⟩, #Hn, #Hs'⟩ := xcd_objAt_name $$ Ho
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave #Hnb := (show ptsN (p + 8#64) .discard rwPerm 8 nm ⊢ bytesQ (p + 8#64) .discard rwPerm (bytesOf 8 nm) by
    rw [ptsN_eq_bytes]) $$ Hn
  ihave #Hpb := (show ptsN &stderr#64 .discard rwPerm 8 pe ⊢ bytesQ &stderr#64 .discard rwPerm (bytesOf 8 pe) by
    rw [ptsN_eq_bytes]) $$ Hpe
  xstep Hc with Hnb (v := nm)
  all_goals try (rw [a5]; mside)
  xstep Hc with Hpb (v := pe)
  all_goals try mside
  xstep Hc
  xstep Hc
  have b4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact a4
  have b5 : (f .GPR)[5]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact a5
  have b15 : (f .GPR)[15]! = R := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact a15
  have b2 : (f .GPR)[2]! = nm := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have b7 : (f .GPR)[7]! = pe := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  split at hrip <;> rename_i hb2
  case isTrue =>
    clear hzf hsf hpf hcf hof hgpr
    generalize hG2 : f .GPR = G2 at *
    ihave #HB := (rtCtx_ro.trans (roImg_bytes xcd_ro_ft)) $$ HC
    ihave ⟨Hs, Hr⟩ := (xcd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
    ihave ⟨%w, Hr⟩ := xcd_unslot $$ Hr
    xstep Hc
    xstep Hc
    obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x411a1c#64 := ⟨_, rfl⟩
    xstep Hc with Hr writes (bytesOf 8 ra)
    all_goals try (rw [b4])
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [b4])
    all_goals try (subst hra; mside)
    have q4 : (f .GPR)[4]! = S - 8#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [b4]; rfl
    have q6 : (f .GPR)[6]! = 0x419c4c#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have q7 : (f .GPR)[7]! = pe := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact b7
    have q2 : (f .GPR)[2]! = nm := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact b2
    have hA : xcdFtA.length = 24 := by decide +kernel
    have M := xcd_fprintf (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra) (dqf := .discard)
      (pf := pm) (fs := xcdFt) (args := [nm]) (ss := [⟨nm, .discard, pn, s⟩]) hcfg hrip q4 hal
      hK hK1 q7 hpm (by decide +kernel) (by decide +kernel)
      (fun R hR => xcd_ft_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2))
      (xcd_ft_fmt nm pn s hnm h0s hpn) (by rw [hA]; omega)
    rw [q6] at M
    ihave HSs : strsAt [⟨nm, .discard, pn, s⟩] $$ []
    · simp only [strsAt]; iframe Hs'
    iapply M $$ HC Hpe Hs HW HB HSs Hr
    iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW - -
    rw [hra] at hrip1
    have k4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
    clear hk1 h41
    generalize hG3 : f1 .GPR = G3 at *
    xstep Hc
    iapply K $$ %f [] HM HF Hs HW Hg Hj
    ipureintro
    exact ⟨hcfg, .inr hrip, by rw [hgpr]; exact k4⟩
  case isFalse =>
    icases HX with (%hR0 | ⟨%v, #HRv, #HCv⟩)
    · exfalso; rw [a0, hR0] at hb2; simp at hb2
    clear hzf hsf hpf hcf hof hgpr
    generalize hG2 : f .GPR = G2 at *
    ihave ⟨-, #O40, -, -⟩ := xcd_objAt_f $$ Ho
    ihave ⟨H6, H30, H40, H48, H16c⟩ := xcd_frO.1 $$ HF
    ihave #HB := (rtCtx_ro.trans (roImg_bytes xcd_ro_tr)) $$ HC
    xstep Hc with O40 (v := BitVec.ofNat 32 fi.fc.len)
    all_goals try (rw [b5]; first | pside | mside)
    xstep Hc with H40 (v := BitVec.ofNat 32 (Jit.compile i).buf.length)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [b4])
    all_goals try (rw [b4]; first | pside | mside)
    xstep Hc
    xstep Hc
    xstep Hc with H16c (v := gt)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [b4])
    all_goals try (rw [b4]; first | pside | mside)
    ihave ⟨Hs, Hr⟩ := (xcd_stk_ra (S := S) (K := K) (by omega) hK).1 $$ Hs
    ihave ⟨%w, Hr⟩ := xcd_unslot $$ Hr
    obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x411830#64 := ⟨_, rfl⟩
    xstep Hc with Hr writes (bytesOf 8 ra)
    all_goals try (rw [b4])
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [b4])
    all_goals try (subst hra; mside)
    have q4 : (f .GPR)[4]! = S - 8#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [b4]; rfl
    have q6 : (f .GPR)[6]! = 0x419c08#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have q7 : (f .GPR)[7]! = pe := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact b7
    have q2 : (f .GPR)[2]! = nm := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact b2
    obtain ⟨mr, hmr, hV⟩ := xcd_tr_fmt nm (f .GPR)[1]! (f .GPR)[8]! (f .GPR)[9]! pn s hnm hpn h0s
    have M := xcd_fprintf (E := E) (Φ := Φ) (K := K) (pm := pm) (S := S) (pe := pe) (ra := ra) (dqf := .discard)
      (pf := pm) (fs := xcdTrF) (args := [nm, (f .GPR)[1]!, (f .GPR)[8]!, (f .GPR)[9]!])
      (ss := [⟨nm, .discard, pn, s⟩])
      hcfg hrip q4 hal hK hK1 q7 hpm (by decide +kernel) (by decide +kernel)
      (fun R hR => xcd_tr_va (by rw [hR.2.1 2 (by decide) (by decide)]; exact q2)
        (hR.2.1 3 (by decide) (by decide)) (hR.2.1 4 (by decide) (by decide))
        (hR.2.1 5 (by decide) (by decide))) hV (by omega)
    rw [q6] at M
    ihave HSs : strsAt [⟨nm, .discard, pn, s⟩] $$ []
    · simp only [strsAt]; iframe Hs'
    iapply M $$ HC Hpe Hs HW HB HSs Hr
    iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW - -
    rw [hra] at hrip1
    have k : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = (f .GPR)[i]! := hk1
    have k4 : (f1 .GPR)[4]! = S := by rw [h41]; bv_omega
    have k15 : (f1 .GPR)[15]! = R := by
      rw [k 15 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact b15
    ihave HF := xcd_frO.2 $$ [H6 H30 H40 H48 H16c]
    · iframe
    iapply xcd_dumpM hcfg1 hrip1 k4 k15 hal hK hKd hK1 hi hC $$
      HC HΦ HRo Ho HRv HCv HM HF Hs HW Hg Hj K

end SafeJIT.X86.Sep
