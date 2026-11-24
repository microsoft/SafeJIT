import SafeJIT.RV.Sep.Intf.CompFin
import SafeJIT.RV.Sep.Intf.CompStmtF
import SafeJIT.RV.Sep.Intf.Disasm

set_option linter.unusedSectionVars false

/-! # `finish_function`: freezing a function's code into a heap object -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Sep.emit_const_spec.Stmt]
variable [Holds SafeJIT.Sep.emit_op_effect_spec.Stmt]
variable [Holds SafeJIT.Sep.gc_add_fn_spec.Stmt]
variable [Holds SafeJIT.Sep.memset_spec.Stmt]
variable [Holds SafeJIT.Sep.xmalloc_spec.Stmt]
variable [Holds SafeJIT.Sep.disasm_function_spec.Stmt]
open Em

omit HG in
/-- A growable buffer is aligned. -/
theorem gbuf_al {p : Addr} {cap : Nat} {bs : List Byte} :
    gbuf p cap bs ⊢ ⌜p.toNat % 16 = 0⌝ ∗ gbuf p cap bs := by
  unfold gbuf
  iintro ⟨%rest, %h, Ho⟩
  icases Ho with (%h0 | Hm)
  · isplitr; · ipureintro; rw [h0.1]; rfl
    iexists rest; isplitr; · ipureintro; exact h
    ileft; ipureintro; exact h0
  · unfold mblock
    icases Hm with ⟨%hm, H1, H2, Hb⟩
    isplitr; · ipureintro; exact hm.1
    iexists rest; isplitr; · ipureintro; exact h
    iright; unfold mblock; isplitr; · ipureintro; exact hm
    iframe

omit HG in
/-- A growable buffer, once complete, becomes read-only. -/
theorem gbuf_freeze {p : Addr} {cap : Nat} {bs : List Byte} (hne : bs ≠ []) :
    ⊢ gbuf p cap bs ==∗ ⌜p.toNat % 16 = 0⌝ ∗ bytesQ p .discard rwPerm bs := by
  unfold gbuf
  iintro ⟨%rest, %-, Ho⟩
  ihave ⟨%hm, Hb, -⟩ := oldBlk_bytes (by simp [hne]) $$ Ho
  ihave ⟨Hb, -⟩ := (bytesQ_append bs rest p).1 $$ Hb
  imod bytesQ_persist bs p _ $$ Hb with #Hb
  imodintro
  isplitr
  · ipureintro; exact hm.1
  iexact Hb

omit HG in
theorem icBytes_cell (a : Addr) (n : Nat) : bytesAt a rwPerm (icBytes n) ⊢ icCell a n := by
  have he : icBytes n = (bytesOf 8 (0 : BitVec 64) ++ bytesOf 8 (0 : BitVec 64)) ++
      (bytesOf 4 (BitVec.ofNat 32 n) ++ bytesOf 4 (0 : BitVec 32)) := by
    have z8 : bytesOf 8 (0 : BitVec 64) = List.replicate 8 0 := by decide
    have z4 : bytesOf 4 (0 : BitVec 32) = List.replicate 4 0 := by decide
    simp only [icBytes, z8, z4, List.append_assoc]; rfl
  rw [he]
  unfold icCell
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨S0, S8⟩ := (bytesQ_append _ _ a).1 $$ H1
  ihave ⟨S16, S20⟩ := (bytesQ_append _ _ _).1 $$ H2
  iexists 0, 0, 0
  simp only [ptsN_eq_bytes, bytesOf_length, List.length_append]
  rw [show a + BitVec.ofNat 64 (8 + 8) = a + 16#64 from rfl,
    show a + 16#64 + BitVec.ofNat 64 4 = a + 20#64 by bv_omega,
    show a + BitVec.ofNat 64 8 = a + 8#64 from rfl]
  iframe
  unfold icOk; ileft; ipureintro; rfl

omit HG in
theorem icsBytes_cells : ∀ (ns : List Nat) (a : Addr),
    bytesAt a rwPerm (icsBytes ns) ⊢ [∗list] k ↦ n ∈ ns, icCell (a + BitVec.ofNat 64 (24 * k)) n
  | [], _ => BigSepL.bigSepL_nil.2
  | n :: ns, a => by
    simp only [icsBytes, List.flatMap_cons]
    refine (bytesQ_append _ _ a).1.trans (sep_mono ?_ ?_)
    · show _ ⊢ icCell (a + BitVec.ofNat 64 (24 * 0)) n
      rw [show a + BitVec.ofNat 64 (24 * 0) = a by simp]; exact icBytes_cell a n
    · refine (icsBytes_cells ns _).trans (BigSepL.bigSepL_mono fun _ => ?_)
      rw [show (icBytes n).length = 24 by simp [icBytes]]
      rw [show ∀ k : Nat, a + BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * k) =
        a + BitVec.ofNat 64 (24 * (k + 1)) by intro k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega]

omit HG in
/-- The `FnState`'s inline caches, handed to the function. -/
theorem gbuf_ics {p : Addr} {cap : Nat} {ns : List Nat} :
    gbuf p cap (icsBytes ns) ⊢ [∗list] k ↦ n ∈ ns, icCell (p + BitVec.ofNat 64 (24 * k)) n := by
  cases ns with
  | nil => iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  | cons n ns =>
    unfold gbuf
    iintro ⟨%rest, %-, Ho⟩
    ihave ⟨%-, Hb, -⟩ := oldBlk_bytes (by simp [icsBytes, icBytes]) $$ Ho
    ihave ⟨Hb, -⟩ := (bytesQ_append _ rest p).1 $$ Hb
    iapply icsBytes_cells $$ Hb

omit HG in
theorem cCtx_dump {pm : Perm} {fa : Addr} {fn : List Byte} :
    cCtx pm fa fn ⊢ ∃ b : Byte, ptsN &opt+0xe#64 .discard rwPerm 1 b := by
  unfold cCtx; iintro ⟨-, -, -, H⟩; iexact H

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in

spec_holds finish_function_spec := by
  iintro #HC #HΦ HV Hs HW HG Hfs Hfn HE Hcs Hlc Hp K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave Hs := slots_mvk (a := x 2 - BitVec.ofNat 64 (8 * ffW)) (k := ffW) (k' := 32236 + 4) rfl rfl $$ Hs
  ihave ⟨Hs, H4⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * ffW)) (b := x 2 - 32) 32236 4
    (by unfold ffW; bv_omega)).1 $$ Hs
  ihave Hs := slots_mvk (a := x 2 - BitVec.ofNat 64 (8 * ffW)) (k := 32236) (k' := 32040 + 196) rfl rfl $$ Hs
  ihave ⟨Hbig, Hs⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * ffW)) (b := x 2 - 1600) 32040 196
    (by unfold ffW; bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w1, S1⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w2, S2⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w3, S3⟩, -⟩ := slots_succ.1 $$ H4
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs y hy
  have y0 : y 0 = 0 := by rw [← hy]; sl_simp; try exact hx0
  have y2 : y 2 = x 2 - 32 := by rw [← hy]; sl_simp; bv_omega
  have y3 : y 3 = gpAddr := by rw [← hy]; sl_simp; try exact hgp
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp
  ihave ⟨%hcl, Hcs⟩ := csAt_len $$ Hcs
  iapply emit_const_spec (x := y) (f := f) (cs := cs) (val := undefV) y0 y3 (by rw [y2]; bv_omega)
    (by rw [y2]; unfold ffW at hsl; bv_omega) (by rw [y10]; exact hc) hal
    (by rw [← hy]; sl_simp <;> first | rfl | (unfold undefV; rfl) | decide) $$ HC HΦ [] HV [Hs] HW [Hfs] HE Hcs
  · unfold valOk; iright; ileft; ipureintro; unfold IsSpecial ptrMask undefV; constructor <;> decide
  · iapply slots_mv (by rw [y2]; bv_omega) $$ Hs
  · rw [y10]; iexact Hfs
  iintro %z %hz %- Hs HW HV Hfs Hcs HE
  rw [show y 1 &&& 18446744073709551614#64 = &finish_function+0x28#64 by rw [← hy]; sl_simp]
  obtain ⟨e1, he1⟩ : ∃ e1 : Em, e1 = ({ e with nconsts := (addC cs undefV).length } : Em).emitIns
      Op.CONST 0 1 (Em.u16b (cs.idxOf undefV)) := ⟨_, rfl⟩
  rw [← he1]
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := const_ok (e0 := e) (e := e) (val := undefV)
    ⟨Em.Ext.refl _, hI, by simp, rfl, Em.PS.refl _⟩ hn hcl (he1 ▸ hb1.2) (he1 ▸ hb1.1)
  rw [← he1] at ok1
  have z2 : z 2 = x 2 - 32 := by rw [hz 2 (by decide), y2]
  have z8 : z 8 = x 10 := by rw [hz 8 (by decide)]; rw [← hy]; sl_simp
  have z9 : z 9 = s := by rw [hz 9 (by decide)]; rw [← hy]; sl_simp
  have z0 : z 0 = 0 := by rw [hz 0 (by decide), y0]
  have z3 : z 3 = gpAddr := by rw [hz 3 (by decide), y3]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have u2 : u 2 = x 2 - 32 := by rw [← hu]; sl_simp; exact z2
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact z8
  ihave Hs := slots_mvk (a := y 2 - 1568) (k := 196) (k' := 6 + 190) rfl rfl $$ Hs
  ihave ⟨H6, Hs⟩ := (slots_split (a := y 2 - 1568) (b := u 2 - 1520) 6 190
    (by rw [u2, y2]; bv_omega)).1 $$ Hs
  iapply emit_op_effect_spec (x := u) (f := f) (e := e1) (op := 37) (pops := 1) (pushes := 0)
    (by rw [← hu]; sl_simp <;> first | rfl | exact z0) (by rw [← hu]; sl_simp <;> exact z3) (by rw [u2]; bv_omega)
    (by rw [u2]; unfold ffW at hsl; bv_omega) (by rw [u10]; exact hc) hal
    (by rw [← hu]; sl_simp <;> rfl) (by rw [← hu]; sl_simp <;> rfl) (by rw [← hu]; sl_simp <;> rfl) (by decide)
    (by rw [ok1.2.2.1]; omega) (by decide) $$ HC HΦ HV Hs HW [Hfs] HE
  · rw [u10, ← y10]; iexact Hfs
  iintro %- %v %hv Hs HW HV Hfs HE
  rw [show u 1 &&& 18446744073709551614#64 = &finish_function+0x3c#64 by rw [← hu]; sl_simp]
  obtain ⟨e2, he2⟩ : ∃ e2 : Em, e2 = e1.emitOpEffect 37 1 0 := ⟨_, rfl⟩
  rw [← he2]
  ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
  have heq : e1.emitIns 37 1 0 [] = e2 := by rw [he2]; rfl
  have ok2 := ins_ok ok1 (op := 37) (po := 1) (pu := 0) (args := []) (by decide) (by decide) rfl
    (by decide) (Nat.le_refl _) (heq ▸ hb2.2) (heq ▸ hb2.1) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have ok3 : ExprOk e e2 [] 0 := heq ▸ ok2
  have v2 : v 2 = x 2 - 32 := by rw [hv 2 (by decide), u2]
  have v8 : v 8 = x 10 := by rw [hv 8 (by decide)]; rw [← hu]; sl_simp; exact z8
  have v9 : v 9 = s := by rw [hv 9 (by decide)]; rw [← hu]; sl_simp; exact z9
  have v0 : v 0 = 0 := by rw [hv 0 (by decide)]; rw [← hu]; sl_simp <;> first | rfl | exact z0
  have v3 : v 3 = gpAddr := by rw [hv 3 (by decide)]; rw [← hu]; sl_simp <;> exact z3
  unfold emAt
  icases HE with ⟨%hbe, HB, Hsp, Hmx, Hpt, Hlo, Hpo, Hbar⟩
  unfold bufAt
  icases HB with ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩
  unfold csAt csAt0
  icases Hcs with ⟨⟨%pk, %capk, %hk, H64, H72, H76, Bk, #Hvs⟩, Hic⟩
  unfold icTab
  icases Hic with ⟨%ip, %icap, %ns, %hns, I0, I8, I12, Bi, #Hpn⟩
  ihave ⟨%hipA, Bi⟩ := gbuf_al $$ Bi
  unfold lcAt
  icases Hlc with ⟨%hlo, La, Ls, Hnn, Hns, Hsd, #Hnm⟩
  unfold fnFresh
  icases Hp with ⟨%hp, ⟨%t0, P0⟩, ⟨%pn, %sn, %hsn, P8, #Hsn⟩, P16, ⟨%t20, P20⟩, ⟨%t24, P24⟩,
    ⟨%t32, P32⟩, ⟨%t40, P40⟩, ⟨%t48, P48⟩, ⟨%t56, P56⟩, ⟨%t64, P64⟩, ⟨%t72, P72⟩, ⟨%t80, P80⟩,
    ⟨%t88, P88⟩, ⟨%t92, P92⟩, ⟨%t96, P96⟩, P104, ⟨%t112, P112⟩, ⟨%t120, P120⟩, ⟨%t128, P128⟩⟩
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_step Hc
  all_goals try first | bv_omega | (rw [v9]; bv_omega)
  sl_regs w hw
  rw [sext_lo32F, sext_lo32F, sext_lo32F, sext_lo32F, lo32_sext_inc, show BitVec.ofNat 32 e2.maxSp + 1#32 =
    BitVec.ofNat 32 (e2.maxSp + 1) by rw [BitVec.ofNat_add]]
  have w2 : w 2 = x 2 - 32 := by rw [← hw]; sl_simp; exact v2
  have hl1 : 1 ≤ e2.code.length := by rw [he2]; simp [emitOpEffect]
  have hxs : xmSize (w 10) = e2.code.length := by
    have : w 10 = BitVec.ofNat 64 e2.code.length := by
      rw [← hw]; sl_simp; have := hinv.2.2.1; exact ei_sx (by omega)
    rw [this]; unfold xmSize; rw [if_neg (by have := hinv.2.2.1; bv_omega)]; simp
    have := hinv.2.2.1; omega
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HRo := rtCtx_rt $$ HR
  ihave Hs := slots_mvk (a := u 2 - 1520) (k := 190) (k' := 172 + 18) rfl rfl $$ Hs
  ihave ⟨Hs, H18⟩ := (slots_split (a := u 2 - 1520) (b := w 2 - 144) 172 18
    (by rw [u2, w2]; bv_omega)).1 $$ Hs
  ihave ⟨%os, Hos, HSt, He, HA, HW⟩ := rtWorld_open.1 $$ HW
  iapply xmalloc_spec (x := w) (f := f) (os := os) (Φ := Φ) (pm := pm)
    (by rw [← hw]; sl_simp <;> first | rfl | exact v0) (by rw [← hw]; sl_simp <;> exact v3)
    (by rw [w2]; bv_omega) hpm $$ Hc HRo HΦ H18 Hos HSt He HA
  iintro %x1 %hc1 Hm HA H18 Hos HSt He
  rw [show w 1 &&& 18446744073709551614#64 = &finish_function+0xa8#64 by rw [← hw]; sl_simp, hxs]
  have a8 : x1 8 = p := by rw [hc1 8 (by decide)]; rw [← hw]; sl_simp
  have a9 : x1 9 = s := by rw [hc1 9 (by decide)]; rw [← hw]; sl_simp; exact v9
  have a2 : x1 2 = x 2 - 32 := by rw [hc1 2 (by decide), w2]
  have a0 : x1 0 = 0 := by rw [hc1 0 (by decide)]; rw [← hw]; sl_simp <;> first | rfl | exact v0
  have a3 : x1 3 = gpAddr := by rw [hc1 3 (by decide)]; rw [← hw]; sl_simp <;> exact v3
  unfold mblock
  icases Hm with ⟨%hmb, -, -, HB⟩
  sl_step Hc
  all_goals try (rw [a8]; bv_omega)
  sl_step Hc
  all_goals try (rw [a8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs r hr
  have hL : e2.code.length < 2 ^ 31 := by have := hinv.2.2.1; omega
  iapply memset_spec r f rwPerm rfl rfl (List.replicate e2.code.length 0) (by
      rw [← hr]; sl_simp; rw [ei_sx hL]; simp; omega)
    (by rw [← hr]; sl_simp <;> first | rfl | exact a0) Φ $$ Hc [HB]
  · rw [show r 10 = x1 10 by rw [← hr]; sl_simp]; iexact HB
  iintro HB %r1 %hr1
  rw [show r 1 &&& ~~~1#64 = &finish_function+0xb8#64 by rw [← hr]; sl_simp]
  have b0 : r1 0 = 0 := by rw [hr1 0 (by decide)]; rw [← hr]; sl_simp <;> first | rfl | exact a0
  have b2 : r1 2 = x 2 - 32 := by rw [hr1 2 (by decide)]; rw [← hr]; sl_simp; exact a2
  have b3 : r1 3 = gpAddr := by rw [hr1 3 (by decide)]; rw [← hr]; sl_simp; exact a3
  have b8 : r1 8 = p := by rw [hr1 8 (by decide)]; rw [← hr]; sl_simp; exact a8
  sl_step Hc
  sl_step Hc
  sl_regs g hg
  have g0 : g 0 = 0 := by rw [← hg]; sl_simp <;> first | rfl | exact b0
  have g2 : g 2 = x 2 - 32 := by rw [← hg]; sl_simp; exact b2
  have g3 : g 3 = gpAddr := by rw [← hg]; sl_simp <;> exact b3
  have g10 : g 10 = p := by rw [← hg]; sl_simp; exact b8
  -- freeze the code
  have hl2 : e2.code.length = e1.code.length + 1 := by rw [he2]; simp [emitOpEffect]
  have hne : ∀ {α} (l : List α), 0 < l.length → l ≠ [] := fun l h hn => by subst hn; simp at h
  imod gbuf_freeze (hne _ (by omega)) $$ Bc with ⟨%hpcA, #Bc⟩
  imod gbuf_freeze (bs := halfsBytes e2.depth) (by
    unfold halfsBytes
    match hd : e2.depth with
    | [] => have := hinv.2.2.2.1; rw [hd] at this; simp at this; omega
    | a :: l => simp [bytesOf]) $$ Bd with ⟨%hpdA, #Bd⟩
  imod gbuf_freeze (hne _ (by have := hinv.2.2.2.2; omega)) $$ Bt with ⟨%hptA, #Bt⟩
  imod gbuf_freeze (hne _ (by rw [wordsBytes_length]; have := addC_idx cs undefV; omega)) $$ Bk
    with ⟨%hpkA, #Bk⟩
  imod ptsN_persist 8 _ _ _ $$ P8 with #P8
  imod ptsN_persist 4 _ _ _ $$ P16 with #P16
  imod ptsN_persist 4 _ _ _ $$ P20 with #P20
  imod ptsN_persist 4 _ _ _ $$ P24 with #P24
  imod ptsN_persist 8 _ _ _ $$ P32 with #P32
  imod ptsN_persist 4 _ _ _ $$ P40 with #P40
  imod ptsN_persist 8 _ _ _ $$ P48 with #P48
  imod ptsN_persist 4 _ _ _ $$ P56 with #P56
  imod ptsN_persist 8 _ _ _ $$ P64 with #P64
  imod ptsN_persist 8 _ _ _ $$ P72 with #P72
  imod ptsN_persist 8 _ _ _ $$ P80 with #P80
  imod ptsN_persist 8 _ _ _ $$ P120 with #P120
  imod ptsN_persist 4 _ _ _ $$ P128 with #P128
  have hr10 : r 10 = x1 10 := by rw [← hr]; sl_simp
  have hr11 : r 11 = 0 := by rw [← hr]; sl_simp
  ihave HB := (show bytesAt (r 10) rwPerm (List.replicate (List.replicate e2.code.length (0 : Byte)).length
      ((r 11).extractLsb' 0 8)) ⊢ bytesAt (x1 10) rwPerm (List.replicate e2.code.length 0) by
    rw [hr10, hr11, List.length_replicate]; exact .rfl) $$ HB
  iapply wp_ptsN_user (n := 3) $$ P0
  iintro %hpu P0
  have hp47 : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 47 :=
    ⟨hp.1, hp.2, by simpa [UserAddr, Sys.userTop] using hpu.1⟩
  -- the code is well-formed
  have hl : e2.lastOp = ((e1.len : Nat) : Int) := by rw [he2]; rfl
  have hret : e2.byte e1.len = Op.RETURN := by
    rw [he2]; simp [Em.byte, emitOpEffect, Em.len, Op.RETURN]
  have hnl2 : e2.nlocals = e.nlocals := ok3.2.2.2.1
  have hnc2 : e2.nconsts = (addC cs undefV).length := by rw [he2, eoe_nc, he1, emitIns_nc]
  have hpt2 : e2.pt = false := by rw [he2]; rfl
  obtain ⟨wf1, wf2, wf3⟩ := Em.finish ok3.2.1 hl hret hpt2 (by rw [hnl2]; exact hlo.2.1)
  ihave HP0 := (show ptsN p (.own 1) rwPerm (3 + 1) 2#32 ⊢ ptsN p (.own 1) rwPerm 4
    (Kind.fn ⟨e2.fc, np, addC cs undefV, e2.tgt, pc, pk, pd, pt, x1 10, ip, ns⟩).code from .rfl) $$ P0
  ihave HRest : objRest p (.fn ⟨e2.fc, np, addC cs undefV, e2.tgt, pc, pk, pd, pt, x1 10, ip, ns⟩) $$ [P8 Hsn P16 P20 P24 P32 P40 P48 P56 P64 P72 P80 P120 P128 Bc Bk Bd Bt]
  · simp only [objRest]
    isplitl []
    · unfold nameAt; iexists nm, pn, sn; iframe P8 Hsn; ipureintro; exact hsn
    isplitr [P120 P128]
    rotate_left
    · unfold fnIcRo; isplitr
      · ipureintro
        have hni : e2.nics = e.nics := by rw [he2, he1]; rfl
        refine ⟨hns.2.2.1, by show ip.toNat % 8 = 0; omega, fun pc hd hp => ?_⟩
        have := Em.ics_ok ok3.2.1 pc hd hp
        show e2.fc.u16 (pc + 1) < ns.length
        omega
      iframe P120 P128; imodintro; iexact Hpn
    unfold fnRo
    have hfnl : e2.fc.nlocals = e.nlocals := hnl2
    have hfnc : e2.fc.nconsts = (addC cs undefV).length := hnc2
    ihave P20' := (show ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.nlocals) ⊢
      ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e2.fc.nlocals) by rw [hfnl]) $$ P20
    ihave P56' := (show ptsN (p + 56#64) .discard rwPerm 4 (BitVec.ofNat 32 (addC cs undefV).length) ⊢
      ptsN (p + 56#64) .discard rwPerm 4 (BitVec.ofNat 32 e2.fc.nconsts) by rw [hfnc]) $$ P56
    isplitl []
    · ipureintro
      refine ⟨wf1, (show np ≤ e2.fc.nlocals by rw [hfnl]; exact hnp), hfnc.symm, hinv.2.2.2.2,
        (show pk.toNat % 8 = 0 by omega), (show pd.toNat % 2 = 0 by omega), wf2, wf3, (show 1 ≤ e2.maxSp + 1 by omega), by rw [hfnc]; exact hk.2.2⟩
    ihave P24' := (show ptsN (p + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 (e2.maxSp + 1)) ⊢
      ptsN (p + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 e2.fc.maxStack) from .rfl) $$ P24
    ihave P40' := (show ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 e2.code.length) ⊢
      ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 e2.fc.len) from .rfl) $$ P40
    ihave Bc' := (show bytesQ pc .discard rwPerm e2.code ⊢ bytesQ pc .discard rwPerm e2.fc.code from .rfl) $$ Bc
    ihave Bd' := (show bytesQ pd .discard rwPerm (halfsBytes e2.depth) ⊢
      bytesQ pd .discard rwPerm (halfsBytes e2.fc.depth) from .rfl) $$ Bd
    iframe P16 P20' P24' P32 P40' P48 P56' P64 P72 P80 Bc' Bk Bd' Bt P120
  ihave HBody : objBody p (.fn ⟨e2.fc, np, addC cs undefV, e2.tgt, pc, pk, pd, pt, x1 10, ip, ns⟩) $$ [HB P88 P92 P96 P104 P112 Hvs Bi]
  · simp only [objBody, fnBody]
    isplitr [Bi]
    rotate_left
    · iapply fnIcs_of_cells; iapply gbuf_ics $$ Bi
    iexists (List.replicate e2.code.length 0), t88, t92, t96, 0#64, t112
    isplitl []
    · ipureintro; simp [Em.fc, FnCode.len]
    iframe HB P88 P92 P96 P104
    isplitl []
    · unfold jitOk; ileft; ipureintro; rfl
    iframe P112
    imodintro; iexact Hvs
  icases HW with ⟨HH, HW⟩
  ihave Hs := slots_mvk (a := u 2 - 1520) (k := 172) (k' := 170 + 2) rfl rfl $$ Hs
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := u 2 - 1520) (b := x 2 - 192) 170 2 (by rw [u2]; bv_omega)).1 $$ Hs
  ihave Hg : slots (g 2 - 160) 20 $$ [Hs2 H18]
  · iapply slots_mvk (a := x 2 - 192) (b := g 2 - 160) (k := 2 + 18) (k' := 20) (by rw [g2]; bv_omega) rfl
    iapply (slots_split (a := x 2 - 192) (b := w 2 - 144) 2 18 (by rw [w2]; bv_omega)).2
    iframe Hs2 H18
  iapply gc_add_fn_spec (x := g) (f := f) (os := os) (Φ := Φ) (pm := pm) (fi := ⟨e2.fc, np, addC cs undefV, e2.tgt, pc, pk, pd, pt, x1 10, ip, ns⟩)
    g0 g3 (by rw [g2]; bv_omega) hpm g10 hp47 $$ Hc HRo HΦ Hg Hos HSt He HA HH HP0 HRest HBody
  iintro %x2 %hc2 Hg Hos HSt He HA HH #Ho
  rw [show g 1 &&& 18446744073709551614#64 = &finish_function+0xc0#64 by rw [← hg]; sl_simp]
  have b0 : x2 0 = 0 := by rw [hc2 0 (by decide), g0]
  have b2 : x2 2 = x 2 - 32 := by rw [hc2 2 (by decide), g2]
  -- the stack below the saved registers, and the world
  ihave Hlow : slots (x 2 - BitVec.ofNat 64 (8 * ffW)) 32236 $$ [Hbig H6 Hs Hg]
  · iapply slots_mvk (a := x 2 - BitVec.ofNat 64 (8 * ffW)) (k := 32040 + 196) (k' := 32236) rfl rfl
    iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * ffW)) (b := x 2 - 1600) 32040 196
      (by unfold ffW; bv_omega)).2
    iframe Hbig
    iapply slots_mvk (a := x 2 - 1600) (k := 6 + 190) (k' := 196) rfl rfl
    iapply (slots_split (a := x 2 - 1600) (b := u 2 - 1520) 6 190 (by rw [u2]; bv_omega)).2
    isplitl [H6]; · iapply slots_mv (by rw [y2]; bv_omega) $$ H6
    iapply slots_mvk (a := u 2 - 1520) (k := 170 + 20) (k' := 190) rfl rfl
    iapply (slots_split (a := u 2 - 1520) (b := x 2 - 192) 170 20 (by rw [u2]; bv_omega)).2
    iframe Hs; iapply slots_mv (by rw [g2]; bv_omega) $$ Hg
  ihave HW : rtWorld $$ [Hos HSt He HA HH HW]
  · iapply rtWorld_open.2; iexists os; iframe
  ihave #Hv := objAt_valOk $$ Ho
  -- the registers
  have mo : ∀ {a b : Nat → BitVec 64} {L : List Nat}, Clobbers a b L → (∀ j ∈ L, j ∈ callerSaved) →
      Clobbers a b (1 :: 2 :: 8 :: 9 :: callerSaved) := fun h hL =>
    h.mono fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (hL j hj))))
  have cs0 : ∀ j ∈ callerSaved, j ∈ callerSaved := fun _ h => h
  have c0 : Clobbers x x (1 :: 2 :: 8 :: 9 :: callerSaved) := fun _ _ => rfl
  have cy : Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← hy]; eclobu c0
  have cz := cy.trans (mo hz cs0)
  have cu : Clobbers x u (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← hu]; eclobu cz
  have cv := cu.trans (mo hv cs0)
  have cw : Clobbers x w (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← hw]; eclobu cv
  have c1 := cw.trans (mo hc1 cs0)
  have cr : Clobbers x r (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← hr]; eclobu c1
  have cr1 := cr.trans (mo hr1 (by decide))
  have cg : Clobbers x g (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← hg]; eclobu cr1
  have cx2 := cg.trans (mo hc2 cs0)
  have b8' : x2 8 = p := by rw [hc2 8 (by decide)]; rw [← hg]; sl_simp; exact b8
  have b3 : x2 3 = gpAddr := by rw [hc2 3 (by decide), g3]
  -- `opt.dump_bytecode`
  ihave ⟨%bd, #HD⟩ := cCtx_dump $$ HC
  sl_step Hc
  sl_step Hc with HD
  all_goals try bv_omega
  sl_step Hc
  try rw [b0]
  by_cases hbd : BitVec.setWidth 64 bd = 0
  · rw [if_neg (show ¬¬(BitVec.setWidth 64 bd = 0) from fun h => h hbd)]
    have x28 := b8'
    sl_step Hc
    all_goals try (rw [b2]; bv_omega)
    sl_step Hc
    sl_step Hc
    all_goals try (rw [b2]; bv_omega)
    sl_step Hc
    all_goals try (rw [b2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs q hq
    have cq : Clobbers x q callerSaved := by
      intro j hj
      rw [← hq]
      by_cases hL : j ∈ (1 :: 2 :: 8 :: 9 :: callerSaved)
      · have : j = 1 ∨ j = 2 ∨ j = 8 ∨ j = 9 := by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hL hj; omega
        rcases this with rfl | rfl | rfl | rfl
        · simp [updX]
        · simp [updX]; rw [b2]; bv_omega
        · simp [updX]
        · simp [updX]
      · have : j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 10 ∧ j ≠ 15 := by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hL; omega
        simp [updX, this]; exact cx2 j hL
    have q10 : q 10 = p := by rw [← hq]; simp [updX]; exact x28
    iapply K $$ %q %f %⟨cq, FKeep.rfl', q10⟩ Hv [S0 S1 S2 S3 Hlow] HW HG HV [Hfs] Hfn
      [La Ls Hnn Hns Hsd Hnm] [Hpc Hlen Hcap Hpd Hptr Hsp Hmx Hpt H64 H72 H76 Hlo Hpo Hbar I0 I8 I12]
    · iapply slots_mvk (a := x 2 - BitVec.ofNat 64 (8 * ffW)) (k := 32236 + 4) (k' := ffW) rfl rfl
      iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * ffW)) (b := x 2 - 32) 32236 4
        (by unfold ffW; bv_omega)).2
      iframe Hlow
      iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
      iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
      iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
      iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
      simp only [slots]; iempintro
    · rw [u10]; iexact Hfs
    · unfold lcAt; isplitl []; · ipureintro; exact hlo
      iframe
      imodintro; iexact Hnm
    · unfold fsShell
      isplitl [Hpc]; · iexists _; iexact Hpc
      isplitl [Hlen]; · iexists _; iexact Hlen
      isplitl [Hcap]; · iexists _; iexact Hcap
      isplitl [Hpd]; · iexists _; iexact Hpd
      isplitl [Hptr]; · iexists _; iexact Hptr
      isplitl [Hsp]; · iexists _; iexact Hsp
      isplitl [Hmx]; · iexists _; iexact Hmx
      isplitl [Hpt]; · iexists _; iexact Hpt
      isplitl [H64]; · iexists _; iexact H64
      isplitl [H72]; · iexists _; iexact H72
      isplitl [H76]; · iexists _; iexact H76
      isplitl [Hlo]; · iexists _; iexact Hlo
      isplitl [Hpo]; · iexists _; iexact Hpo
      isplitl [Hbar]; · iexists _; iexact Hbar
      isplitl [I0]; · iexists _; iexact I0
      isplitl [I8]; · iexists _; iexact I8
      iexists _; iexact I12
  · rw [if_pos hbd]
    -- `disasm_function(stderr, fn)`
    ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
    sl_step Hc with Hpe
    all_goals try (rw [b3]; rfl)
    sl_step Hc
    sl_step Hc
    sl_regs t ht
    have t0 : t 0 = 0 := by rw [← ht]; sl_simp <;> first | rfl | exact b0
    have t2 : t 2 = x 2 - 32 := by rw [← ht]; sl_simp; exact b2
    have t3 : t 3 = gpAddr := by rw [← ht]; sl_simp <;> exact b3
    have t10 : t 10 = pe := by rw [← ht]; sl_simp
    have t11 : t 11 = p := by rw [← ht]; sl_simp; exact b8'
    have ct : Clobbers x t (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← ht]; eclobu cx2
    ihave ⟨Hfa, Hln, HJ⟩ := (show cpVarsF fa ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
      (∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) ∗ joinSt 0) from .rfl) $$ HV
    ihave Hlow := slots_mvk (a := x 2 - BitVec.ofNat 64 (8 * ffW)) (k := 32236) (k' := 10 + dfW 0) rfl
      (by unfold dfW tsW; rfl) $$ Hlow
    ihave ⟨Hl10, Hdf⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * ffW))
      (b := t 2 - BitVec.ofNat 64 (8 * dfW 0)) 10 (dfW 0) (by rw [t2]; unfold ffW dfW tsW; bv_omega)).1 $$ Hlow
    ihave #Hpe' : ptsN &stderr#64 .discard rwPerm 8 (t 10) $$ []
    · rw [t10]; iexact Hpe
    iapply disasm_function_spec (x := t) (f := f) (nj := 0) (pm := pm)
      (fi := ⟨e2.fc, np, addC cs undefV, e2.tgt, pc, pk, pd, pt, x1 10, ip, ns⟩) t0 t3
      (by rw [t2]; bv_omega) (by rw [t2]; unfold dfW tsW; unfold ffW at hsl; bv_omega) hpm t11
      $$ HR HΦ Hpe' Ho Hdf HW HG HJ
    iintro %x3 %f3 %⟨hc3, hf3, -⟩ Hdf HW HG HJ
    rw [show t 1 &&& 18446744073709551614#64 = &finish_function+0xf0#64 by rw [← ht]; sl_simp]
    have cx3 := ct.trans (mo hc3 cs0)
    have d2 : x3 2 = x 2 - 32 := by rw [hc3 2 (by decide), t2]
    have x38 : x3 8 = p := by rw [hc3 8 (by decide)]; rw [← ht]; sl_simp; exact b8'
    ihave HV : cpVarsF fa $$ [Hfa Hln HJ]
    · unfold cpVarsF; iframe
    ihave Hlow : slots (x 2 - BitVec.ofNat 64 (8 * ffW)) 32236 $$ [Hl10 Hdf]
    · iapply slots_mvk (a := x 2 - BitVec.ofNat 64 (8 * ffW)) (k := 10 + dfW 0) (k' := 32236) rfl
        (by unfold dfW tsW; rfl)
      iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * ffW))
        (b := t 2 - BitVec.ofNat 64 (8 * dfW 0)) 10 (dfW 0) (by rw [t2]; unfold ffW dfW tsW; bv_omega)).2
      iframe
    sl_step Hc
    all_goals try (rw [d2]; bv_omega)
    sl_step Hc
    sl_step Hc
    all_goals try (rw [d2]; bv_omega)
    sl_step Hc
    all_goals try (rw [d2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs q hq
    have cq : Clobbers x q callerSaved := by
      intro j hj
      rw [← hq]
      by_cases hL : j ∈ (1 :: 2 :: 8 :: 9 :: callerSaved)
      · have : j = 1 ∨ j = 2 ∨ j = 8 ∨ j = 9 := by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hL hj; omega
        rcases this with rfl | rfl | rfl | rfl
        · simp [updX]
        · simp [updX]; rw [d2]; bv_omega
        · simp [updX]
        · simp [updX]
      · have : j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 10 ∧ j ≠ 15 := by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hL; omega
        simp [updX, this]; exact cx3 j hL
    have q10 : q 10 = p := by rw [← hq]; simp [updX]; exact x38
    iapply K $$ %q %f3 %⟨cq, hf3.fkeep, q10⟩ Hv [S0 S1 S2 S3 Hlow] HW HG HV [Hfs] Hfn
      [La Ls Hnn Hns Hsd Hnm] [Hpc Hlen Hcap Hpd Hptr Hsp Hmx Hpt H64 H72 H76 Hlo Hpo Hbar I0 I8 I12]
    · iapply slots_mvk (a := x 2 - BitVec.ofNat 64 (8 * ffW)) (k := 32236 + 4) (k' := ffW) rfl rfl
      iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * ffW)) (b := x 2 - 32) 32236 4
        (by unfold ffW; bv_omega)).2
      iframe Hlow
      iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
      iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
      iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
      iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
      simp only [slots]; iempintro
    · rw [u10]; iexact Hfs
    · unfold lcAt; isplitl []; · ipureintro; exact hlo
      iframe
      imodintro; iexact Hnm
    · unfold fsShell
      isplitl [Hpc]; · iexists _; iexact Hpc
      isplitl [Hlen]; · iexists _; iexact Hlen
      isplitl [Hcap]; · iexists _; iexact Hcap
      isplitl [Hpd]; · iexists _; iexact Hpd
      isplitl [Hptr]; · iexists _; iexact Hptr
      isplitl [Hsp]; · iexists _; iexact Hsp
      isplitl [Hmx]; · iexists _; iexact Hmx
      isplitl [Hpt]; · iexists _; iexact Hpt
      isplitl [H64]; · iexists _; iexact H64
      isplitl [H72]; · iexists _; iexact H72
      isplitl [H76]; · iexists _; iexact H76
      isplitl [Hlo]; · iexists _; iexact Hlo
      isplitl [Hpo]; · iexists _; iexact Hpo
      isplitl [Hbar]; · iexists _; iexact Hbar
      isplitl [I0]; · iexists _; iexact I0
      isplitl [I8]; · iexists _; iexact I8
      iexists _; iexact I12
end SafeJIT.Sep
