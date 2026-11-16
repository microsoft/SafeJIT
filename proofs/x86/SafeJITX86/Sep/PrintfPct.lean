/-
`__fmt`: the `%%` directive (`0x40f4ba`).
-/
import SafeJITX86.Sep.PrintfDef

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option hygiene false in
/-- `FR` of `f .GPR` after `xstep`s that only set scratch registers. -/
macro "xfr" : tactic => `(tactic| (rw [hgpr]; repeat (first | exact hF | refine FR.set ?_ _ _ (by decide))))

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.out_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.stdio_write_spec.Stmt]

omit G in
/-- The buffer facts after appending `b` (stored iff it fits). -/
theorem sinkBuf_push {acc ws : List Byte} {r cap : Nat} (b : Byte) (hr : 1 ≤ r)
    (hlr : acc.length + r + 1 < 2 ^ 64) (hws : ws.length = min (acc.length + r) (cap - 1))
    (hpre : ∀ j, j < acc.length → j < cap - 1 → ws.getD j 0 = acc.getD j 0) :
    (acc.length + 1 < cap → (acc ++ [b]).length + (r - 1) + 1 < 2 ^ 64 ∧
      (ws.set acc.length b).length = min ((acc ++ [b]).length + (r - 1)) (cap - 1) ∧
      ∀ j, j < (acc ++ [b]).length → j < cap - 1 → (ws.set acc.length b).getD j 0 = (acc ++ [b]).getD j 0) ∧
    (¬ acc.length + 1 < cap → (acc ++ [b]).length + (r - 1) + 1 < 2 ^ 64 ∧
      ws.length = min ((acc ++ [b]).length + (r - 1)) (cap - 1) ∧
      ∀ j, j < (acc ++ [b]).length → j < cap - 1 → ws.getD j 0 = (acc ++ [b]).getD j 0) := by
  simp only [List.length_append, List.length_singleton]
  refine ⟨fun hc => ⟨by omega, by rw [List.length_set, hws]; congr 1; omega, fun j h1 h2 => ?_⟩,
    fun hc => ⟨by omega, by rw [hws]; congr 1; omega, fun j h1 h2 => ?_⟩⟩
  · have hwl : acc.length < ws.length := by rw [hws]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hj : j = acc.length
    · subst hj; simp [hwl]
    · have := hpre j (by omega) h2
      simp only [List.getD_eq_getElem?_getD] at this
      rw [if_neg (Ne.symm hj), this, List.getElem?_append_left (by omega)]
  · rw [hpre j (by omega) h2, getD_append_l (by omega)]

set_option maxHeartbeats 8000000 in
/-- `0x40f4ba`: `%%` appends a `%` to the sink. -/
theorem f_pct {P : FP} (hP : FOk P) {i k js : Nat} {out : List Byte} {c c' : VaCur} {s1 ss' : List StrR}
    {b m' : Nat} {os' : OS} {f : Regs} (hD : DS P i k js out c c' s1 ss' b m') (hos : SameFds P.os os')
    (hIH : fIH P i) (hcfg : Cfg f) (hrip : f .RIP = 0x40f4ba#64) (hF : FR P (f .GPR))
    (h13 : (f .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i))
    (h37 : (parseDir (P.fs.drop (i + 1))).conv = 37) :
    ⊢ textCode -∗ codeAt 0x40ee80#64 fmtCode -∗ □ fmtRo P.pm -∗ bytesQ P.fmt P.dqf P.pf (P.fs ++ [0]) -∗
      fDirRes P i k out c os' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; P.E {{ P.Φ }} := by
  have hna : (parseDir (P.fs.drop (i + 1))).hasArg = false := by simp [Dir.hasArg, Dir.isInt, h37]
  have hv : cStar P i c = c' := hD.va.noval hna
  have hb : 1 ≤ b := hD.dirS.2.2.2.2.2.2.1 h37
  have hm := hD.hm
  have hmr := hP.mr
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB ⟨Hfr, Hs, Hos, HK, Hva, Hkp⟩
  ihave Hfr := fFr_close _ _ _ $$ Hfr
  rw [hv]
  ihave ⟨%ho, %fp, Hfp, Hlen, HT⟩ := sinkAt_open $$ HK
  rw [ptsN_eq_bytes 8 P.o fp]
  xstep Hc with Hfp (v := fp)
  all_goals try rw [hF.o]
  all_goals try mside
  xstep Hc; xstep Hc
  have e1 := hgpr
  have hr1 : 1 ≤ P.r - out.length := by omega
  by_cases hf : fp = 0
  · subst hf
    rw [if_pos (by decide)] at hrip
    icases HT with (⟨%-, HBf⟩ | ⟨%hne, -⟩)
    rotate_left
    · exact absurd rfl hne
    icases HBf with ⟨%buf, %cap, %ws, Hbuf, Hcap, %⟨hlr, hws, hpre⟩, Hws⟩
    rw [ptsN_eq_bytes 8 (P.o + 8 + 8 + 8), ptsN_eq_bytes 8 (P.o + 8 + 8) cap, ptsN_eq_bytes 8 (P.o + 8) buf]
    have g3 : (f .GPR)[3]! = P.o := by xreg; exact hF.o
    xstep Hc with Hlen (v := BitVec.ofNat 64 (P.acc ++ out).length)
    all_goals try rw [hF.o, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
    all_goals try mside
    xstep Hc
    have g3 : (f .GPR)[3]! = P.o := by xreg; exact hF.o
    xstep Hc with Hcap (v := cap)
    all_goals try rw [hF.o, show P.o + 16#64 = P.o + 8 + 8 by bv_omega]
    all_goals try mside
    xstep Hc
    have hL1 : (BitVec.ofNat 64 ((P.acc ++ out).length + 1)).toNat = (P.acc ++ out).length + 1 := by
      rw [BitVec.toNat_ofNat]; omega
    have eL : BitVec.ofNat 64 (P.acc ++ (out ++ [37])).length = BitVec.ofNat 64 ((P.acc ++ out).length + 1) := by
      congr 1; simp only [List.length_append, List.length_singleton]; omega
    have eR : P.r - (out ++ [37]).length = P.r - out.length - 1 := by simp; omega
    obtain ⟨hpush1, hpush2⟩ := sinkBuf_push (acc := P.acc ++ out) (cap := cap.toNat) 37 hr1 hlr hws hpre
    by_cases hc : (P.acc ++ out).length + 1 < cap.toNat
    · rw [if_neg (by simp only [BitVec.usubOverflow, hL1, hc]; decide)] at hrip
      xstep Hc with Hbuf (v := buf)
      all_goals try rw [hF.o, show P.o + 8#64 = P.o + 8 by bv_omega]
      all_goals try mside
      have hwi : (P.acc ++ out).length < ws.length := by rw [hws]; omega
      xstep Hc with Hws writes (ws.set (P.acc ++ out).length 37)
      all_goals try exact (huser _ hwi).canonical
      all_goals try exact hdat.readable hfit rfl (by omega)
      all_goals try exact hdat.writable hfit rfl (by omega)
      all_goals try exact writes_store1 hwi _
      all_goals try exact hdat.store1 (by omega) hwi _
      xstep Hc with Hlen (v := BitVec.ofNat 64 (P.acc ++ out).length)
      all_goals try rw [hF.o, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
      all_goals try mside
      xstep Hc; xstep Hc
      xstep Hc with Hlen writes (bytesOf 8 (BitVec.ofNat 64 ((P.acc ++ out).length + 1)))
      all_goals try rw [hF.o, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
      all_goals try mside
      xstep Hc
      ihave Hlen := ptsN_of_bytes $$ Hlen
      ihave Hfp : ptsN P.o sinkQ rwPerm 8 0 $$ [Hfp]
      · rw [ptsN_eq_bytes]; iexact Hfp
      ihave Hcap : ptsN (P.o + 8 + 8) sinkQ rwPerm 8 cap $$ [Hcap]
      · rw [ptsN_eq_bytes]; iexact Hcap
      ihave Hbuf : ptsN (P.o + 8) sinkQ rwPerm 8 buf $$ [Hbuf]
      · rw [ptsN_eq_bytes]; iexact Hbuf
      iapply (f_fin hD hIH [37] (by simpa using hb) (fun hc => absurd (h37.symm.trans hc) (by decide)) hos hcfg
        hrip (by xfr) (by xreg; exact h13)) $$ Ht Hc HR HB Hfr
      isplitl [Hs]; · iexact Hs
      isplitl [Hos]; · iexact Hos
      isplitr [Hva Hkp]
      · unfold sinkAt
        isplitr; · ipureintro; exact ho
        iexists 0
        rw [eL, eR, ← List.append_assoc]
        iframe Hfp Hlen
        ileft
        isplitr; · ipureintro; rfl
        iexists buf, cap, ws.set (P.acc ++ out).length 37
        iframe Hbuf Hcap Hws
        ipureintro; exact hpush1 hc
      iframe Hva Hkp
    · rw [if_pos (by simp only [BitVec.usubOverflow, hL1, hc]; decide)] at hrip
      xstep Hc with Hlen writes (bytesOf 8 (BitVec.ofNat 64 ((P.acc ++ out).length + 1)))
      all_goals try rw [hF.o, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
      all_goals try mside
      xstep Hc
      ihave Hlen := ptsN_of_bytes $$ Hlen
      ihave Hfp : ptsN P.o sinkQ rwPerm 8 0 $$ [Hfp]
      · rw [ptsN_eq_bytes]; iexact Hfp
      ihave Hcap : ptsN (P.o + 8 + 8) sinkQ rwPerm 8 cap $$ [Hcap]
      · rw [ptsN_eq_bytes]; iexact Hcap
      ihave Hbuf : ptsN (P.o + 8) sinkQ rwPerm 8 buf $$ [Hbuf]
      · rw [ptsN_eq_bytes]; iexact Hbuf
      iapply (f_fin hD hIH [37] (by simpa using hb) (fun hc => absurd (h37.symm.trans hc) (by decide)) hos hcfg
        hrip (by xfr) (by xreg; exact h13)) $$ Ht Hc HR HB Hfr
      isplitl [Hs]; · iexact Hs
      isplitl [Hos]; · iexact Hos
      isplitr [Hva Hkp]
      · unfold sinkAt
        isplitr; · ipureintro; exact ho
        iexists 0
        rw [eL, eR, ← List.append_assoc]
        iframe Hfp Hlen
        ileft
        isplitr; · ipureintro; rfl
        iexists buf, cap, ws
        iframe Hbuf Hcap Hws
        ipureintro; exact hpush2 hc
      iframe Hva Hkp
  · rw [if_neg (by rw [show (fp == 0) = false by simpa using hf]; decide)] at hrip
    icases HT with (⟨%h, -⟩ | ⟨%hne, Hw1, Hw2, %fd, %u, %af, %pos, %hout, HF⟩)
    · exact absurd h hf
    xstep Hc; xstep Hc
    ihave ⟨Hs, Hs2⟩ := (slots_split (b := P.sp - 96) 148 1 (by bv_omega)).1 $$ Hs
    ihave ⟨Hs, Hs1⟩ := (slots_split (b := P.sp - 176) 138 10 (by bv_omega)).1 $$ Hs
    ihave ⟨%w, Hra⟩ := slots1_word _ $$ Hs2
    rw [ptsN_eq_bytes 8 (P.sp - 96) w]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f4d1#64 := ⟨_, rfl⟩
    xstep Hc with Hra writes (bytesOf 8 ra1)
    all_goals try rw [hF.s, show P.sp - 88 - 8 = P.sp - 96 by bv_omega]
    all_goals try (subst hra1; mside)
    have q4 : (f .GPR)[4]! = P.sp - 96 := by xreg; rw [hF.s]; bv_omega
    have q7 : (f .GPR)[7]! = fp := by xreg
    have q6 : (f .GPR)[6]! = &"%"#64 := by xreg
    have q2 : (f .GPR)[2]! = 1#64 := by xreg
    have qS : ∀ j ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[j]! = G1[j]! := by
      intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> xreg
    have M := stdio_write_spec (E := P.E) (Φ := P.Φ) (os := os') (fd := fd) (u := u) (af := af) (pos := pos)
      (dq := .discard) (p := P.pm) (bs := [37]) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hout
      (by rw [q2]; rfl)
    rw [q4, q7, q6, show P.sp - 96 - 80 = P.sp - 176 by bv_omega] at M
    ihave ⟨-, #Hp, -⟩ := HR
    ihave Hra : bytesQ (P.sp - 96) (.own 1) rwPerm (qword ra1) $$ [Hra]
    · rw [← bytesOf_qword]; iexact Hra
    iapply M $$ Ht Hs1 Hos HF Hp Hra
    iintro %f' %hx ⟨%os2, %pos', %hs, Hs1, Hos, HF, -⟩ Hra
    obtain ⟨hcfg', hrip', h4', hcs'⟩ := hx
    have hF' : FR P (f' .GPR) := FR.ret hF (by rw [h4']; bv_omega) (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rw [hcs' j (by simp [calleeSaved]; omega), qS j (by simp; omega)])
    have h13' : (f' .GPR)[13]! = P.fmt + BitVec.ofNat 64 (nxt P i) := by
      rw [hcs' 13 (by simp [calleeSaved]), qS 13 (by simp), h13]
    rw [hra1] at hrip'
    clear M hgpr
    generalize hG2 : f' .GPR = G2 at *
    ihave Hra : slots (P.sp - 96) 1 $$ [Hra]
    · iapply slots_of_ptsN (w := ra1); rw [ptsN_eq_bytes, bytesOf_qword]; iexact Hra
    ihave Hs := slots_cat 138 10 (by bv_omega) $$ Hs Hs1
    ihave Hs := slots_cat 148 1 (by bv_omega) $$ Hs Hra
    rw [ptsN_eq_bytes 8 (P.o + 8 + 8 + 8)]
    xstep Hc with Hlen (v := BitVec.ofNat 64 (P.acc ++ out).length)
    all_goals try rw [hF'.o, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
    all_goals try mside
    xstep Hc; xstep Hc
    xstep Hc with Hlen writes (bytesOf 8 (BitVec.ofNat 64 (P.acc ++ out).length + 1#64))
    all_goals try rw [hF'.o, show P.o + 24#64 = P.o + 8 + 8 + 8 by bv_omega]
    all_goals try mside
    xstep Hc
    ihave Hlen := ptsN_of_bytes $$ Hlen
    ihave Hfp : ptsN P.o sinkQ rwPerm 8 fp $$ [Hfp]
    · rw [ptsN_eq_bytes]; iexact Hfp
    have eL : BitVec.ofNat 64 (P.acc ++ (out ++ [37])).length = BitVec.ofNat 64 (P.acc ++ out).length + 1#64 := by
      rw [← BitVec.ofNat_add]; congr 1; simp only [List.length_append, List.length_singleton]; omega
    iapply (f_fin hD hIH [37] (by simpa using hb) (fun hc => absurd (h37.symm.trans hc) (by decide))
      (hos.trans hs) hcfg hrip (by rw [hgpr]; exact hF'.set 0 _ (by decide) |>.set 2 _ (by decide))
      (by xreg; exact h13')) $$ Ht Hc HR HB Hfr
    isplitl [Hs]; · iexact Hs
    isplitl [Hos]; · iexact Hos
    isplitr [Hva Hkp]
    · unfold sinkAt
      isplitr; · ipureintro; exact ho
      iexists fp
      rw [eL]
      iframe Hfp Hlen
      iright
      isplitr; · ipureintro; exact hf
      unfold sinkFile
      isplitl [Hw1]; · iexact Hw1
      isplitl [Hw2]; · iexact Hw2
      iexists fd, u, af, pos'
      iframe HF
      ipureintro; exact hout.of_same hs
    iframe Hva Hkp

end SafeJIT.X86.Sep
