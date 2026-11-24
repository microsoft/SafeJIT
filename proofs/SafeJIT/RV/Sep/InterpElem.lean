/-
The interpreter's element instructions `GET_ELEM` and `SET_ELEM`, with their inline fast paths
for arrays.
-/
import SafeJIT.RV.Sep.Intf.InterpElem
import SafeJIT.RV.Sep.Intf.InterpBin

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.rt_get_elem_spec.Stmt]
variable [Holds SafeJIT.Sep.rt_set_elem_spec.Stmt]
variable [Holds SafeJIT.Sep.run_adv.Stmt]
variable [HG : HeapGS]

/-- Open the heap at two objects of different kinds at once. -/
theorem heap_open2 {p q : Addr} {k l : Kind} (hkl : k ≠ l) :
    ⊢ heapInv -∗ tyIs p k -∗ tyIs q l -∗
      objBody p k ∗ objBody q l ∗ (objBody p k -∗ objBody q l -∗ heapInv) := by
  unfold heapInv heapL heapEnt tyIs
  iintro ⟨%M, %L, %FS, Hauth, Hm, HgS⟩ #Hp #Hq
  ihave %hp := ghost_map_lookup $$ Hauth Hp
  ihave %hq := ghost_map_lookup $$ Hauth Hq
  have hne : p ≠ q := by rintro rfl; rw [hp] at hq; exact hkl (Option.some.inj hq)
  have hq' : get? (delete M p) q = some l := by rw [get?_delete_ne hne]; exact hq
  icases (BigSepM.bigSepM_delete hp).1 $$ Hm with ⟨⟨#Hro, Hm1, Hb, Hk1⟩, Hm⟩
  icases (BigSepM.bigSepM_lookup_acc hq').1 $$ Hm with ⟨⟨#Hro2, Hm2, Hc, Hk2⟩, Hcl⟩
  iframe Hb Hc
  iintro Hb Hc
  iexists M, L, FS; iframe Hauth HgS
  iapply (BigSepM.bigSepM_delete hp).2
  isplitl [Hb Hm1 Hk1]; · iframe Hb Hm1 Hk1; iexact Hro
  iapply Hcl; iframe Hc Hm2 Hk2; iexact Hro2

/-- Access to the feedback byte at `pc` of a live function and to an array at once. -/
theorem rtWorld_fbArr {p q : Addr} {fi : FnInfo} {pc : Nat} (hpc : pc < fi.fc.len) :
    ⊢ objAt p (.fn fi) -∗ objAt q .arr -∗ rtWorld -∗ ∃ (b : Byte) (vs : List (BitVec 64)),
      (fi.fbP + BitVec.ofNat 64 pc) ↦ₘ{.own 1} ⟨rwPerm, b⟩ ∗ arrRaw q vs ∗ ([∗list] v ∈ vs, valOk v) ∗
      (∀ b', (fi.fbP + BitVec.ofNat 64 pc) ↦ₘ{.own 1} ⟨rwPerm, b'⟩ -∗ arrBody q -∗ rtWorld) := by
  iintro #Hp #Hq HW
  unfold objAt
  icases Hp with ⟨-, #Htp, -⟩
  icases Hq with ⟨-, #Htq, -⟩
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave ⟨Hb, Ha, Hcl⟩ := heap_open2 (k := .fn fi) (l := .arr) (by nofun) $$ HH Htp Htq
  simp only [objBody]
  ihave ⟨%vs, Hr, Hvs⟩ := (show arrBody q ⊢ iprop(∃ vs, arrRaw q vs ∗ [∗list] v ∈ vs, valOk v)
    from .rfl) $$ Ha
  unfold fnBody
  icases Hb with ⟨⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hc, Hl, Hd', Hj, #Hjo, Hn, #Hcs⟩, Hi⟩
  ihave ⟨Hx, Hw⟩ := bytesQ_write fb pc fi.fbP (by omega) $$ Hfb
  iexists fb.getD pc 0, vs
  iframe Hx Hr Hvs
  iintro %b' Hx Ha
  ihave Hfb := Hw $$ %b' Hx
  ihave HH := Hcl $$ [Hfb Hc Hl Hd' Hj Hn Hi] Ha
  · isplitr [Hi]; rotate_left; · iexact Hi
    iexists fb.set pc b', calls, loops, deopts, j, nj
    iframe; isplitr; · ipureintro; simp [hfb]
    isplitr; · iexact Hjo
    iexact Hcs
  iapply rtWorld_open.2
  iexists os; iframe

omit G HG in
theorem ge_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 39) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 1 ∧ 2 ≤ k ∧ fc.depthAt (pc + 1) = ((k - 1 : Nat) : Int) ∧
      k - 1 ≤ fc.maxStack ∧ pc + 1 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, -, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

/-- The registers at the end of `GET_ELEM`: the loop's, with `s0` the opcode and `a7` the stack
pointer after the instruction. -/
structure GT (x y : Nat → BitVec 64) (fi : FnInfo) (p a : Addr) (pc : Nat) (ls st : List (BitVec 64)) :
    Prop extends RS x y fi p a pc (ls.length + st.length + 2) where
  h8 : y 8 = BitVec.ofNat 64 (fi.fc.byte pc)
  hop : fi.fc.byte pc = 39
  h17 : y 17 = a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))

/-- `GT`, with the operands in `a0` and `a1` and the feedback cell's address in `a3`. -/
structure GH (x y : Nat → BitVec 64) (fi : FnInfo) (p a : Addr) (pc : Nat) (ls st : List (BitVec 64))
    (va vb : BitVec 64) : Prop extends GT x y fi p a pc ls st where
  h10 : y 10 = va
  h11 : y 11 = vb
  h13 : y 13 = fi.fbP + BitVec.ofNat 64 pc

omit G HG in
theorem GT.clob {y y' : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)}
    (h : GT x y fi p a pc ls st) (hc : Clobbers y y' (1 :: callerSaved)) (h17 : y' 17 = y 17) :
    GT x y' fi p a pc ls st :=
  ⟨h.toRS.clob hc, by rw [hc 8 (by decide)]; exact h.h8, h.hop, h17.trans h.h17⟩

omit G HG in
theorem GH.clob {y y' : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    (h : GH x y fi p a pc ls st va vb) (hc : Clobbers y y' (1 :: callerSaved)) (h10 : y' 10 = y 10)
    (h11 : y' 11 = y 11) (h13 : y' 13 = y 13) (h17 : y' 17 = y 17) : GH x y' fi p a pc ls st va vb :=
  ⟨h.toGT.clob hc h17, h10.trans h.h10, h11.trans h.h11, h13.trans h.h13⟩

set_option maxHeartbeats 8000000 in
/-- `40004ce8`: store the result `a0` over the array operand and advance. -/
theorem ge_tail {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hb : GT x y fi p a pc ls st) (hg : FKeep f g) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ □ valOk (y 10) -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x694#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH #Hr Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop, h17⟩ := hb
  obtain ⟨hsz, -, hnext, hd1, hlen⟩ := ge_wf hop (wf_at hfx.wf hd)
  simp only [List.length_append, List.length_cons, List.length_nil] at hd hm hsm hnext hd1
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [show ls ++ (st ++ [va, vb]) = ls ++ st ++ [va] ++ [vb] by simp]
  ihave ⟨Hv, Hb, -⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
    (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega) $$ Hv
  ihave ⟨Hv, Ha, -⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  sl_step Hc with Ha
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_step Hc
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Ha]
  · iframe Hv Ha; iexact Hr
  have hsb : a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [va, vb]).length)) =
      a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) + 8 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  ihave Hsl := slots_mv hsb $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Hb Hsl]
  · iframe
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [y 10]) (n := n + 1) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by omega) (by rw [hsz]; have := hfx.wf.2.1; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hsz]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by rw [hnext]; omega, by omega, by omega⟩
  rw [← List.append_assoc]
  ihave Hfr := rsFr_step (pc := pc) (ls := ls) (Bc.Step.getElem (y 10) hop) $$ Hfr
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 16000000 in
/-- `40004cd4`: record the generic feedback bit and call `rt_get_elem`. -/
theorem ge_slow {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hxf : XF x nj d) (hb : GH x y fi p a pc ls st va vb)
    (hg : FKeep f g) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x680#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  have hb' := hb
  obtain ⟨⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop, h17⟩,
    h10, h11, h13⟩ := hb'
  have hgw : vcF + geW nj ≤ vcW nj d := by unfold vcW vcR; omega
  have hF : vcF = 20 := rfl
  have hsl := hxf.sl
  have hsp := hxf.sp
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  have hpc := depth_pc hs.2.1
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [show ls ++ (st ++ [va, vb]) = (ls ++ st) ++ [va, vb] by simp]
  ihave ⟨Hv, #Hva, #Hvb⟩ := vstk_ops $$ Hv
  ihave ⟨⟨%w0, H0⟩, Hl, HW, HJ, Hfc⟩ := rsFr_call (k := geW nj) (by omega) hsl $$ Hfr
  ihave ⟨%b, Hb, Hbc⟩ := rtWorld_fb hpc $$ Ho HW
  sl_step Hc
  sl_step Hc with Hb
  ihave HW := Hbc $$ Hb
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers y z (1 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
  have hz2 : z 2 = x 2 - 160 := by subst hz; sl_simp; exact h2
  ihave Hl := slots_mv (b := z 2 - BitVec.ofNat 64 (8 * geW nj)) (by rw [hz2]) $$ Hl
  iapply rt_get_elem_spec (x := z) (pm := pm) (by subst hz; sl_simp)
    (by subst hz; sl_simp; exact h3) (by rw [hz2]; bv_omega) (by rw [hz2]; bv_omega) hxf.nj
    $$ HC HΦ [] [] Hl HW HJ
  · rw [show z 10 = va by subst hz; sl_simp; exact h10]; iexact Hva
  · rw [show z 11 = vb by subst hz; sl_simp; exact h11]; iexact Hvb
  iintro %x1 %f1 %⟨hc1, hf1⟩ #Hr Hl HW HJ
  sl_ret hz
  have hx1 : Clobbers y x1 (1 :: callerSaved) :=
    hzA.trans (hc1.mono fun j hj => List.mem_cons_of_mem _ hj)
  have hx12 : x1 2 = x 2 - 160 := (hx1 2 (by decide)).trans h2
  sl_step Hc
  ihave Hl := slots_mv (b := x 2 - 160 - BitVec.ofNat 64 (8 * geW nj)) (by rw [hz2]) $$ Hl
  ihave Hfr := Hfc $$ H0 Hl HW HJ
  sl_regs w hw
  iapply ge_tail (va := va) (vb := vb) hfx (hb.toGT.clob (by rw [← hw]; eclobu hx1)
    (by rw [← hw]; sl_simp; try (subst hz; sl_simp))) (hg.trans hf1) $$ HR IH [] [Hv Hsl Hfr]
  · rw [show w 10 = x1 10 by rw [← hw]; sl_simp]; iexact Hr
  unfold rsRes
  rw [show ls ++ (st ++ [va, vb]) = (ls ++ st) ++ [va, vb] by simp]
  iframe; ipureintro; exact hs

set_option hygiene false in
/-- Continue with the slow path of `GET_ELEM`. -/
macro "ge_go" : tactic => `(tactic| (
  sl_regs w hw
  iapply ge_slow hfx hxf (hb.clob (by rw [← hw]; eclobu (fun _ _ => rfl)) (by rw [← hw]; sl_simp)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)) hg $$ HR IH Hs))

omit G HG in
theorem shl3_lt {e : BitVec 64} (h : e.toNat < 2 ^ 28) : e <<< (3#6) = BitVec.ofNat 64 (8 * e.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

set_option maxHeartbeats 16000000 in
/-- `40004db0`: the array fast path of `GET_ELEM`, for an object `a0`. -/
theorem ge_fast {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hxf : XF x nj d) (hb : GH x y fi p a pc ls st va vb)
    (hg : FKeep f g) (hva : va >>> 48 = 0xFFFC#64) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x75c#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  have hb' := hb
  obtain ⟨⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop, h17⟩,
    h10, h11, h13⟩ := hb'
  unfold rsRes
  icases Hs with ⟨%hs, Hst, Hsl, Hfr⟩
  have hpc := depth_pc hs.2.1
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [show ls ++ (st ++ [va, vb]) = (ls ++ st) ++ [va, vb] by simp]
  ihave ⟨Hst, #Hva, -⟩ := vstk_ops $$ Hst
  ihave Hs : rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n $$ [Hst Hsl Hfr]
  · unfold rsRes; rw [show ls ++ (st ++ [va, vb]) = (ls ++ st) ++ [va, vb] by simp]
    iframe; ipureintro; exact hs
  ihave Hv' := valOk_open va $$ Hva
  icases Hv' with (%hn | %hs' | ⟨%k, %ht, #Hob⟩)
  · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
  · exfalso; obtain ⟨h1, -⟩ := hs'; bv_decide
  have t5 : y 10 <<< 16#6 >>> 16#6 = va &&& ptrMask := by rw [h10]; unfold ptrMask; bv_decide
  ihave %hpa := objAt_pure $$ Hob
  ihave ⟨%dqT, Hty, HretT⟩ := rsRes_ty $$ Hs Hob
  sl_step Hc
  sl_step Hc
  rw [t5]
  cases k
  case arr =>
    simp only [Kind.code]
    sl_step Hc with Hty
    ihave Hs := HretT $$ Hty
    sl_step Hc
    sl_step Hc
    simp (config := {decide := true}) only [↓reduceIte]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases hti
    · ge_go
    unfold rsRes
    icases Hs with ⟨%hs, Hst, Hsl, Hfr⟩
    ihave ⟨HW, Hfc⟩ := rsFr_world $$ Hfr
    ihave ⟨%b, %vs, Hfb, Hraw, Hvs, Hcl⟩ := rtWorld_fbArr hpc $$ Ho Hob HW
    unfold arrRaw
    icases Hraw with ⟨%acap, %dd, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
    ihave ⟨%hdm, Hdh, Hdp, Hdb⟩ := (show mblock dd (8 * acap) (wordsBytes vs ++ rest) ⊢
      iprop(⌜dd.toNat % 16 = 0 ∧ 16 ≤ dd.toNat ∧ dd.toNat + 8 * acap < 2 ^ 64 ∧
        (wordsBytes vs ++ rest).length = 8 * acap⌝ ∗
        ptsN (dd - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * acap)) ∗
        mpad dd (8 * acap) ∗ bytesAt dd rwPerm (wordsBytes vs ++ rest)) from .rfl) $$ Hdm
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have hw16 : w 16 = BitVec.ofNat 64 vs.length := by
      rw [← hw]; sl_simp; exact se_sext _ (by omega)
    have hbw : GH x w fi p a pc ls st va vb :=
      hb.clob (by rw [← hw]; eclobu (fun _ _ => rfl)) (by rw [← hw]; sl_simp)
        (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
    clear hb
    have hb := hbw
    have hw13 := hb.h13
    have hw14 : w 14 = va &&& ptrMask := by rw [← hw]; sl_simp
    sl_step Hc
    sl_cases hbd
    · ihave HW := Hcl $$ %b Hfb [Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs]
      · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, dd, rest
        isplitr; · ipureintro; exact hac
        iframe; unfold mblock; iframe; ipureintro; exact hdm
      ihave Hfr := Hfc $$ HW
      ihave Hs : rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n $$ [Hst Hsl Hfr]
      · unfold rsRes; iframe; ipureintro; exact hs
      ge_go
    have hi : (w 12).toNat < vs.length := by rw [hw16] at hbd; bv_omega
    sl_step Hc
    sl_step Hc with Hfb
    sl_step Hc with Hd
    sl_step Hc
    rw [shl3_lt (by omega)]
    ihave ⟨Hv, Hdb⟩ := arr_elem vs rest _ dd hi $$ Hdb
    ihave #Hvi := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hi)) $$ Hvs
    sl_step Hc
    sl_step Hc with Hv
    sl_step Hc
    ihave Hdb := Hdb $$ Hv
    ihave HW := Hcl $$ Hfb [Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs]
    · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, dd, rest
      isplitr; · ipureintro; exact hac
      iframe; unfold mblock; iframe; ipureintro; exact hdm
    ihave Hfr := Hfc $$ HW
    sl_regs w' hw'
    iapply ge_tail (va := va) (vb := vb) hfx (hb.toGT.clob (by rw [← hw']; eclobu (fun _ _ => rfl))
      (by rw [← hw']; sl_simp)) hg $$ HR IH [] [Hst Hsl Hfr]
    · rw [show w' 10 = vs[(w 12).toNat] by rw [← hw']; sl_simp]; iexact Hvi
    unfold rsRes; iframe; ipureintro; exact hs
  all_goals
    simp only [Kind.code]
    sl_step Hc with Hty
    ihave Hs := HretT $$ Hty
    sl_step Hc
    sl_step Hc
    simp (config := {decide := true}) only [↓reduceIte]
    ge_go

set_option maxHeartbeats 16000000 in

spec_holds op_getelem := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨-, h2le, -, -, -⟩ := ge_wf hop (wf_at hfx.wf hd)
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨st, va, vb, rfl⟩ := pop2 h2le
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hd hm hsm hpc
  rw [show ls ++ (st ++ [va, vb]) = ls ++ st ++ [va] ++ [vb] by simp]
  ihave ⟨Hv, Hb, #Hvb⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
    (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega) $$ Hv
  ihave ⟨Hv, Ha, #Hva⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  sl_step Hc with Ha
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb
  any_goals (have := hfx.al; bv_omega)
  ihave ⟨HW, Hfc⟩ := rsFr_world $$ Hfr
  ihave ⟨%b, Hfb, Hbc⟩ := rtWorld_fb hpc $$ Ho HW
  sl_step Hc with Hfb
  ihave HW := Hbc $$ Hfb
  ihave Hfr := Hfc $$ HW
  sl_step Hc
  sl_step Hc
  ihave Hs : rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb]) n $$ [Hv Ha Hb Hsl Hfr]
  · unfold rsRes; iframe Hsl Hfr
    isplitr
    · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
      exact ⟨hls, hd, hsm, by omega⟩
    rw [show ls ++ (st ++ [va, vb]) = ls ++ st ++ [va] ++ [vb] by simp]
    iapply vstk_push (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega)
    iframe Hb Hvb
    iapply vstk_push (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp)
    iframe; iexact Hva
  sl_regs w hw
  have hb : GH x w fi p a pc ls st va vb := by
    refine ⟨⟨?rs, ?h8, hop, ?h17⟩, ?h10, ?h11, ?h13⟩
    case rs => rs_close hw
    case h8 => rw [← hw]; sl_simp; exact h8
    case h17 => rw [← hw]; sl_simp; rw [h21]; bv_omega
    case h10 => rw [← hw]; sl_simp
    case h11 => rw [← hw]; sl_simp
    case h13 => rw [← hw]; sl_simp; try (rw [h20, h22])
  have e12 : w 12 = va >>> 48#6 := by rw [← hw]; sl_simp
  have e14 : w 14 = 0xFFFC#64 := by rw [← hw]; sl_simp; try rfl
  sl_cases hq
  · iapply ge_fast hfx hxf hb hg (by first | exact hq | bv_decide) $$ HR IH Hs
  · iapply ge_slow hfx hxf hb hg $$ HR IH Hs

omit G HG in
theorem se_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 40) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 1 ∧ 3 ≤ k ∧ fc.depthAt (pc + 1) = ((k - 2 : Nat) : Int) ∧
      k - 2 ≤ fc.maxStack ∧ pc + 1 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, -, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega

/-- The three operands on top of the VM stack are valid. -/
theorem vstk_ops3 {a : Addr} {vs : List (BitVec 64)} {va vb vc : BitVec 64} :
    vstk a (vs ++ [va, vb, vc]) ⊢ vstk a (vs ++ [va, vb, vc]) ∗ □ valOk va ∗ □ valOk vb ∗ □ valOk vc := by
  rw [show vs ++ [va, vb, vc] = vs ++ [va, vb] ++ [vc] by simp]
  iintro H
  ihave ⟨H, Hc, #Hvc⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (vs.length + 2))) (by simp) $$ H
  ihave ⟨H, #Hva, #Hvb⟩ := vstk_ops $$ H
  isplitl [H Hc]
  · iapply vstk_push (a := a) (b := a + BitVec.ofNat 64 (8 * (vs.length + 2))) (by simp)
    iframe Hc Hvc; iexact H
  isplitr
  · imodintro; iexact Hva
  isplitr
  · imodintro; iexact Hvb
  · imodintro; iexact Hvc

/-- The loop frame's two scratch words `0(sp)` and `8(sp)`, with a callee's stack. -/
theorem rsFrV_call2 {vs : List (BitVec 64)} {k : Nat} (hk : k ≤ vcW nj d - vcF) (hx : 8 * vcW nj d ≤ (x 2).toNat) :
    rsFrV x f nj d m Φ p a vs ⊢ (∃ w, ptsN (x 2 - 160) (.own 1) rwPerm 8 w) ∗
      (∃ w, ptsN (x 2 - 160 + 8) (.own 1) rwPerm 8 w) ∗
      slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k ∗ rtWorld ∗ joinSt nj ∗
      (∀ w w', ptsN (x 2 - 160) (.own 1) rwPerm 8 w -∗ ptsN (x 2 - 160 + 8) (.own 1) rwPerm 8 w' -∗
        slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k -∗ rtWorld -∗ joinSt nj -∗ rsFrV x f nj d m Φ p a vs) := by
  have hF : vcF = 20 := rfl
  have : 20 ≤ vcW nj d := by unfold vcW vcF; omega
  have := hx
  have hb : x 2 - 160 - BitVec.ofNat 64 (8 * k) = x 2 - BitVec.ofNat 64 (8 * vcW nj d) +
      BitVec.ofNat 64 (8 * (vcW nj d - vcF - k)) := by rw [hF] at hk ⊢; bv_omega
  unfold rsFrV
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, ⟨HW, HG, HJ, HD⟩, HK⟩
  ihave ⟨⟨%w, H0⟩, H1⟩ := slots_succ.1 $$ H1
  ihave ⟨⟨%w1, Hx⟩, H1⟩ := slots_succ.1 $$ H1
  ihave ⟨H7, H8⟩ := (slots_split_top k hk hb).1 $$ H7
  isplitl [H0]; · iexists w; iexact H0
  isplitl [Hx]; · iexists w1; iexact Hx
  iframe H8 HW HJ
  iintro %w' %w'' H0 Hx H8 HW HJ
  iframe H2 H3 H4 H5 H6 HK
  isplitl [H0 Hx H1]
  · iapply slots_succ.2; isplitl [H0]; · iexists w'; iexact H0
    iapply slots_succ.2; iframe H1; iexists w''; iexact Hx
  isplitl [H7 H8]
  · iapply (slots_split_top k hk hb).2; iframe
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  iframe
theorem rsFr_call2 {pc : Nat} {ls st : List (BitVec 64)} {k : Nat} (hk : k ≤ vcW nj d - vcF) (hx : 8 * vcW nj d ≤ (x 2).toNat) :
    rsFr x f nj d m Φ p fi a pc ls st ⊢ (∃ w, ptsN (x 2 - 160) (.own 1) rwPerm 8 w) ∗
      (∃ w, ptsN (x 2 - 160 + 8) (.own 1) rwPerm 8 w) ∗
      slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k ∗ rtWorld ∗ joinSt nj ∗
      (∀ w w', ptsN (x 2 - 160) (.own 1) rwPerm 8 w -∗ ptsN (x 2 - 160 + 8) (.own 1) rwPerm 8 w' -∗
        slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k -∗ rtWorld -∗ joinSt nj -∗ rsFr x f nj d m Φ p fi a pc ls st) :=
  rsFr_liftK (fun R => iprop((∃ w, ptsN (x 2 - 160) (.own 1) rwPerm 8 w) ∗ (∃ w, ptsN (x 2 - 160 + 8) (.own 1) rwPerm 8 w) ∗ slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k ∗ rtWorld ∗ joinSt nj ∗ (∀ w w', ptsN (x 2 - 160) (.own 1) rwPerm 8 w -∗ ptsN (x 2 - 160 + 8) (.own 1) rwPerm 8 w' -∗ slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k -∗ rtWorld -∗ joinSt nj -∗ R)))
    (fun hPQ => by iintro ⟨H1, H5, H2, H3, H4, H⟩; iframe H1 H5 H2 H3 H4; iintro %w %w' H0 Hx H8 HW HJ; iapply hPQ; iapply H $$ H0 Hx H8 HW HJ)
    (fun _ => rsFrV_call2 hk hx)

/-- The registers at the end of `SET_ELEM`: the loop's, with `s0` the opcode and `t1` the stack
pointer after the instruction. -/
structure SN (x y : Nat → BitVec 64) (fi : FnInfo) (p a : Addr) (pc : Nat) (ls st : List (BitVec 64)) :
    Prop extends RS x y fi p a pc (ls.length + st.length + 3) where
  h8 : y 8 = BitVec.ofNat 64 (fi.fc.byte pc)
  hop : fi.fc.byte pc = 40
  h6 : y 6 = a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))

/-- `SN`, with the operands in `a0`, `a1`, `a2` and the feedback cell's address in `a7`. -/
structure SH (x y : Nat → BitVec 64) (fi : FnInfo) (p a : Addr) (pc : Nat) (ls st : List (BitVec 64))
    (va vb vc : BitVec 64) : Prop extends SN x y fi p a pc ls st where
  h10 : y 10 = va
  h11 : y 11 = vb
  h12 : y 12 = vc
  h17 : y 17 = fi.fbP + BitVec.ofNat 64 pc

omit G HG in
theorem SN.clob {y y' : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)}
    (h : SN x y fi p a pc ls st) (hc : Clobbers y y' (1 :: callerSaved)) (h6 : y' 6 = y 6) :
    SN x y' fi p a pc ls st :=
  ⟨h.toRS.clob hc, by rw [hc 8 (by decide)]; exact h.h8, h.hop, h6.trans h.h6⟩

omit G HG in
theorem SH.clob {y y' : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb vc : BitVec 64}
    (h : SH x y fi p a pc ls st va vb vc) (hc : Clobbers y y' (1 :: callerSaved)) (h6 : y' 6 = y 6)
    (h10 : y' 10 = y 10) (h11 : y' 11 = y 11) (h12 : y' 12 = y 12) (h17 : y' 17 = y 17) :
    SH x y' fi p a pc ls st va vb vc :=
  ⟨h.toSN.clob hc h6, h10.trans h.h10, h11.trans h.h11, h12.trans h.h12, h17.trans h.h17⟩

set_option maxHeartbeats 8000000 in
/-- `40004ca4`: store `a2` over the array operand and advance. -/
theorem sx_tail {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb vc : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hb : SN x y fi p a pc ls st) (hg : FKeep f g) (hvc : y 12 = vc) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ □ valOk (y 12) -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb, vc]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x650#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH #Hr Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop, h6⟩ := hb
  obtain ⟨hsz, -, hnext, hd1, hlen⟩ := se_wf hop (wf_at hfx.wf hd)
  simp only [List.length_append, List.length_cons, List.length_nil] at hd hm hsm hnext hd1
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [show ls ++ (st ++ [va, vb, vc]) = ls ++ st ++ [va] ++ [vb] ++ [vc] by simp]
  ihave ⟨Hv, Hc3, -⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 2)))
    (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega) $$ Hv
  ihave ⟨Hv, Hb, -⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
    (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega) $$ Hv
  ihave ⟨Hv, Ha, -⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  sl_step Hc with Ha
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_step Hc
  ihave Hv := vstk_push (a := a) (vs := ls ++ st) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ [Hv Ha]
  · iframe Hv Ha; iexact Hr
  have hsb : a + BitVec.ofNat 64 (8 * (ls.length + (st ++ [va, vb, vc]).length)) =
      a + BitVec.ofNat 64 (8 * (ls.length + st.length + 2)) + 8 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega
  ihave Hsl := slots_mv hsb $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Hc3 Hsl]
  · iframe
  ihave Hsl := slots_mv (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)) + 8)
    (by bv_omega) $$ Hsl
  ihave Hsl := slots_give1 rfl $$ [Hb Hsl]
  · iframe
  sl_regs w hw
  iapply run_adv (pc := pc) (ls := ls) (st := st ++ [y 12]) (n := n + 1 + 1) ?rs hg
    (by rw [← hw]; sl_simp; exact h8) (by omega) (by rw [hsz]; have := hfx.wf.2.1; omega) $$ HR IH
  case rs => rs_close hw
  unfold rsRes
  rw [hsz]
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨hls, by rw [hnext]; omega, by omega, by omega⟩
  rw [← List.append_assoc]
  ihave Hfr := rsFr_stepE (pc' := pc + 1) (ls' := ls) (st' := st ++ [y 12]) (Bc.Step.setElem hop) (by rw [hvc]) $$ Hfr
  iframe Hv Hfr
  iapply slots_mv ?_ $$ Hsl
  simp only [List.length_append, List.length_cons, List.length_nil]; bv_omega

set_option maxHeartbeats 16000000 in
/-- `40004c88`: record the generic feedback bit and call `rt_set_elem`. -/
theorem sx_slow {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb vc : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hxf : XF x nj d) (hb : SH x y fi p a pc ls st va vb vc)
    (hg : FKeep f g) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb, vc]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x634#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  have hb' := hb
  obtain ⟨⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop, h6⟩,
    h10, h11, h12, h17⟩ := hb'
  have hsw : vcF + seW nj ≤ vcW nj d := by unfold vcW vcR; omega
  have hF : vcF = 20 := rfl
  have hsl := hxf.sl
  have hsp := hxf.sp
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  have hpc := depth_pc hs.2.1
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [show ls ++ (st ++ [va, vb, vc]) = (ls ++ st) ++ [va, vb, vc] by simp]
  ihave ⟨Hv, #Hva, #Hvb, #Hvc⟩ := vstk_ops3 $$ Hv
  ihave ⟨⟨%w0, H0⟩, ⟨%w1, H1⟩, Hl, HW, HJ, Hfc⟩ := rsFr_call2 (k := seW nj) (by omega) hsl $$ Hfr
  ihave ⟨%b, Hb, Hbc⟩ := rtWorld_fb hpc $$ Ho HW
  sl_step Hc
  sl_step Hc with Hb
  ihave HW := Hbc $$ Hb
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers y z (1 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
  have hz2 : z 2 = x 2 - 160 := by subst hz; sl_simp; exact h2
  ihave Hl := slots_mv (b := z 2 - BitVec.ofNat 64 (8 * seW nj)) (by rw [hz2]) $$ Hl
  iapply rt_set_elem_spec (x := z) (pm := pm) (by subst hz; sl_simp)
    (by subst hz; sl_simp; exact h3) (by rw [hz2]; bv_omega) (by rw [hz2]; bv_omega) hxf.nj
    $$ HC HΦ [] [] [] Hl HW HJ
  · rw [show z 10 = va by subst hz; sl_simp; exact h10]; iexact Hva
  · rw [show z 11 = vb by subst hz; sl_simp; exact h11]; iexact Hvb
  · rw [show z 12 = vc by subst hz; sl_simp; exact h12]; iexact Hvc
  iintro %x1 %f1 %⟨hc1, hf1, -⟩ Hl HW HJ
  sl_ret hz
  have hx1 : Clobbers y x1 (1 :: callerSaved) :=
    hzA.trans (hc1.mono fun j hj => List.mem_cons_of_mem _ hj)
  have hx12 : x1 2 = x 2 - 160 := (hx1 2 (by decide)).trans h2
  sl_step Hc
  sl_step Hc
  ihave Hl := slots_mv (b := x 2 - 160 - BitVec.ofNat 64 (8 * seW nj)) (by rw [hz2]) $$ Hl
  ihave Hfr := Hfc $$ H0 H1 Hl HW HJ
  sl_regs w hw
  iapply sx_tail (va := va) (vb := vb) (vc := vc) hfx (hb.toSN.clob (by rw [← hw]; eclobu hx1)
    (by rw [← hw]; sl_simp; try (subst hz; sl_simp))) (hg.trans hf1)
    (by rw [← hw]; sl_simp; try (subst hz; sl_simp; exact h12)) $$ HR IH [] [Hv Hsl Hfr]
  · rw [show w 12 = vc by rw [← hw]; sl_simp; try (subst hz; sl_simp; exact h12)]; iexact Hvc
  unfold rsRes
  rw [show ls ++ (st ++ [va, vb, vc]) = (ls ++ st) ++ [va, vb, vc] by simp]
  iframe; ipureintro; exact hs

set_option hygiene false in
/-- Continue with the slow path of `SET_ELEM`. -/
macro "sx_go" : tactic => `(tactic| (
  sl_regs w hw
  iapply sx_slow hfx hxf (hb.clob (by rw [← hw]; eclobu (fun _ _ => rfl)) (by rw [← hw]; sl_simp)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp))
    hg $$ HR IH Hs))

set_option maxHeartbeats 16000000 in
/-- `40004dfc`: the array fast path of `SET_ELEM`, for an object `a0`. -/
theorem sx_fast {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {va vb vc : BitVec 64}
    {n : Nat} (hfx : Fix fi a E m) (hxf : XF x nj d) (hb : SH x y fi p a pc ls st va vb vc)
    (hg : FKeep f g) (hva : va >>> 48 = 0xFFFC#64) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗
      rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb, vc]) n -∗
      WP (AExpr.run ⟨&vm_call_body+0x7a8#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  have hb' := hb
  obtain ⟨⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h8, hop, h6⟩,
    h10, h11, h12, h17⟩ := hb'
  unfold rsRes
  icases Hs with ⟨%hs, Hst, Hsl, Hfr⟩
  have hpc := depth_pc hs.2.1
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  rw [show ls ++ (st ++ [va, vb, vc]) = (ls ++ st) ++ [va, vb, vc] by simp]
  ihave ⟨Hst, #Hva, -, #Hvc⟩ := vstk_ops3 $$ Hst
  ihave Hs : rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb, vc]) n $$ [Hst Hsl Hfr]
  · unfold rsRes; rw [show ls ++ (st ++ [va, vb, vc]) = (ls ++ st) ++ [va, vb, vc] by simp]
    iframe; ipureintro; exact hs
  ihave Hv' := valOk_open va $$ Hva
  icases Hv' with (%hn | %hs' | ⟨%k, %ht, #Hob⟩)
  · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
  · exfalso; obtain ⟨h1, -⟩ := hs'; bv_decide
  have t5 : y 10 <<< 16#6 >>> 16#6 = va &&& ptrMask := by rw [h10]; unfold ptrMask; bv_decide
  ihave %hpa := objAt_pure $$ Hob
  ihave ⟨%dqT, Hty, HretT⟩ := rsRes_ty $$ Hs Hob
  sl_step Hc
  sl_step Hc
  rw [t5]
  cases k
  case arr =>
    simp only [Kind.code]
    sl_step Hc with Hty
    ihave Hs := HretT $$ Hty
    sl_step Hc
    sl_step Hc
    simp (config := {decide := true}) only [↓reduceIte]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases hti
    · sx_go
    unfold rsRes
    icases Hs with ⟨%hs, Hst, Hsl, Hfr⟩
    ihave ⟨HW, Hfc⟩ := rsFr_world $$ Hfr
    ihave ⟨%b, %vs, Hfb, Hraw, Hvs, Hcl⟩ := rtWorld_fbArr hpc $$ Ho Hob HW
    unfold arrRaw
    icases Hraw with ⟨%acap, %dd, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
    ihave ⟨%hdm, Hdh, Hdp, Hdb⟩ := (show mblock dd (8 * acap) (wordsBytes vs ++ rest) ⊢
      iprop(⌜dd.toNat % 16 = 0 ∧ 16 ≤ dd.toNat ∧ dd.toNat + 8 * acap < 2 ^ 64 ∧
        (wordsBytes vs ++ rest).length = 8 * acap⌝ ∗
        ptsN (dd - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * acap)) ∗
        mpad dd (8 * acap) ∗ bytesAt dd rwPerm (wordsBytes vs ++ rest)) from .rfl) $$ Hdm
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have hw16 : w 16 = BitVec.ofNat 64 vs.length := by
      rw [← hw]; sl_simp; exact se_sext _ (by omega)
    have hbw : SH x w fi p a pc ls st va vb vc :=
      hb.clob (by rw [← hw]; eclobu (fun _ _ => rfl)) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
        (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
    clear hb
    have hb := hbw
    have hw17 := hb.h17
    have hw12 := hb.h12
    have hw14 : w 14 = va &&& ptrMask := by rw [← hw]; sl_simp
    sl_step Hc
    sl_cases hbd
    · ihave HW := Hcl $$ %b Hfb [Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs]
      · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, dd, rest
        isplitr; · ipureintro; exact hac
        iframe; unfold mblock; iframe; ipureintro; exact hdm
      ihave Hfr := Hfc $$ HW
      ihave Hs : rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb, vc]) n $$ [Hst Hsl Hfr]
      · unfold rsRes; iframe; ipureintro; exact hs
      sx_go
    have hi : (w 13).toNat < vs.length := by rw [hw16] at hbd; bv_omega
    have hl' : (wordsBytes (vs.set (w 13).toNat vc) ++ rest).length = 8 * acap := by
      have := hdm.2.2.2
      simp only [List.length_append, wordsBytes_length, List.length_set] at this ⊢; exact this
    sl_step Hc
    sl_step Hc with Hfb
    sl_step Hc with Hd
    sl_step Hc
    rw [shl3_lt (by omega)]
    ihave ⟨Hv, Hset⟩ := arr_set vs rest _ dd hi $$ Hdb
    sl_step Hc
    try rw [hw12]
    sl_step Hc with Hv
    sl_step Hc
    ihave Hv : ptsN (dd + BitVec.ofNat 64 (8 * (w 13).toNat)) (.own 1) rwPerm 8 vc $$ [Hv]
    · rw [← hw12]; iexact Hv
    ihave Hdb := Hset $$ %vc Hv
    ihave HW := Hcl $$ Hfb [Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs]
    · unfold arrBody arrRaw; iexists vs.set (w 13).toNat vc
      isplitl [Hal Hacap Hpad Hd Hdh Hdp Hdb]
      · iexists acap, dd, rest
        rw [List.length_set]
        isplitr; · ipureintro; exact hac
        iframe; unfold mblock; iframe; ipureintro; exact ⟨hdm.1, hdm.2.1, hdm.2.2.1, hl'⟩
      iapply valOks_set vs (w 13).toNat vc hi
      isplitl [Hvs]; · iexact Hvs
      iexact Hvc
    ihave Hfr := Hfc $$ HW
    sl_regs w' hw'
    iapply sx_tail (va := va) (vb := vb) (vc := vc) hfx (hb.toSN.clob (by rw [← hw']; eclobu (fun _ _ => rfl))
      (by rw [← hw']; sl_simp)) hg (by rw [← hw']; sl_simp; try exact hw12) $$ HR IH [] [Hst Hsl Hfr]
    · rw [show w' 12 = vc by rw [← hw']; sl_simp; try exact hw12]; iexact Hvc
    unfold rsRes; iframe; ipureintro; exact hs
  all_goals
    simp only [Kind.code]
    sl_step Hc with Hty
    ihave Hs := HretT $$ Hty
    sl_step Hc
    sl_step Hc
    simp (config := {decide := true}) only [↓reduceIte]
    sx_go

set_option maxHeartbeats 16000000 in

spec_holds op_setelem := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨-, h3le, -, -, -⟩ := se_wf hop (wf_at hfx.wf hd)
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨st, vc, rfl⟩ := pop1 (by omega : 1 ≤ st.length)
  obtain ⟨st, va, vb, rfl⟩ := pop2 (by simp at h3le; omega : 2 ≤ st.length)
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hd hm hsm hpc
  rw [show ls ++ (st ++ [va, vb] ++ [vc]) = ls ++ st ++ [va] ++ [vb] ++ [vc] by simp]
  ihave ⟨Hv, Hc3, #Hvc⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 2)))
    (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega) $$ Hv
  ihave ⟨Hv, Hb, #Hvb⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
    (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega) $$ Hv
  ihave ⟨Hv, Ha, #Hva⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp) $$ Hv
  sl_step Hc with Ha
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hc3
  any_goals (have := hfx.al; bv_omega)
  sl_step Hc with Hb
  any_goals (have := hfx.al; bv_omega)
  ihave ⟨HW, Hfc⟩ := rsFr_world $$ Hfr
  ihave ⟨%b, Hfb, Hbc⟩ := rtWorld_fb hpc $$ Ho HW
  sl_step Hc with Hfb
  ihave HW := Hbc $$ Hfb
  ihave Hfr := Hfc $$ HW
  sl_step Hc
  sl_step Hc
  ihave Hs : rsRes x f nj d m Φ p fi a pc ls (st ++ [va, vb, vc]) n $$ [Hv Ha Hb Hc3 Hsl Hfr]
  · unfold rsRes
    rw [show (st ++ [va, vb, vc]).length = (st ++ [va, vb] ++ [vc]).length by simp]
    ihave Hfr := rsFr_eq (st' := st ++ [va, vb, vc]) (by simp) $$ Hfr
    iframe Hsl Hfr
    isplitr
    · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]
      exact ⟨hls, by rw [← hd]; try (congr 2; try omega), by omega, by omega⟩
    rw [show ls ++ (st ++ [va, vb, vc]) = ls ++ st ++ [va] ++ [vb] ++ [vc] by simp]
    iapply vstk_push (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 2)))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega)
    iframe Hc3 Hvc
    iapply vstk_push (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1)))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; try bv_omega)
    iframe Hb Hvb
    iapply vstk_push (a := a) (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp)
    iframe; iexact Hva
  sl_regs w hw
  have hb : SH x w fi p a pc ls st va vb vc := by
    refine ⟨⟨?rs, ?h8, hop, ?h6⟩, ?h10, ?h11, ?h12, ?h17⟩
    case rs => rs_close hw
    case h8 => rw [← hw]; sl_simp; exact h8
    case h6 => rw [← hw]; sl_simp; rw [h21]; bv_omega
    case h10 => rw [← hw]; sl_simp
    case h11 => rw [← hw]; sl_simp
    case h12 => rw [← hw]; sl_simp
    case h17 => rw [← hw]; sl_simp; try (rw [h20, h22])
  have e13 : w 13 = va >>> 48#6 := by rw [← hw]; sl_simp
  have e14 : w 14 = 0xFFFC#64 := by rw [← hw]; sl_simp; try rfl
  sl_cases hq
  · iapply sx_fast hfx hxf hb hg (by first | exact hq | bv_decide) $$ HR IH Hs
  · iapply sx_slow hfx hxf hb hg $$ HR IH Hs

end run
end SafeJIT.Sep
