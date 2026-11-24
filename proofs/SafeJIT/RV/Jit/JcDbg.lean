import SafeJIT.RV.Jit.Intf.JcDbg
import SafeJIT.RV.Sep.Intf.BinopE
import SafeJIT.RV.Sep.Intf.BinopF
import SafeJIT.RV.Sep.Intf.BinopT
import SafeJIT.RV.Sep.Intf.BinopS
import SafeJIT.RV.Sep.Intf.InterpRun
import SafeJIT.RV.Sep.Intf.Natives
import SafeJIT.RV.Sep.Intf.Perror
import SafeJIT.RV.Sep.Intf.CompErr
import SafeJIT.RV.Sep.Intf.Value
import SafeJIT.RV.Jit.Intf.ForgetAllBin

set_option linter.unusedSectionVars false

/-! # `jit_compile`'s debugging output (`opt.trace_jit`, `opt.dump_jit`) -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem jd_agS {f g : Nat → BitVec 64} (h : FAg f g) : FAgS f g := fun r hr _ _ => h r hr
theorem jd_fT {f g h : Nat → BitVec 64} (h1 : FAgS f g) (h2 : FAgS g h) : FAgS f h :=
  fun r a b c => (h2 r a b c).trans (h1 r a b c)
theorem jd_fR {f : Nat → BitVec 64} : FAgS f f := fun _ _ _ _ => rfl

/-- Registers kept by a segment: the callee-saved ones except `L`. -/
def jd_Kp (z z' : Nat → BitVec 64) (L : List Nat) : Prop := ∀ r, r ∉ callerSaved → r ∉ L → z' r = z r
theorem jd_Kp.trans {z1 z2 z3 : Nat → BitVec 64} {L : List Nat} (h1 : jd_Kp z1 z2 L) (h2 : jd_Kp z2 z3 L) :
    jd_Kp z1 z3 L := fun r a b => (h2 r a b).trans (h1 r a b)
theorem jd_Kp.mono {z z' : Nat → BitVec 64} {L L' : List Nat} (h : jd_Kp z z' L) (hL : ∀ r ∈ L, r ∈ L') :
    jd_Kp z z' L' := fun r a b => h r a (fun h' => b (hL r h'))
theorem jd_Kp.clob {z z' : Nat → BitVec 64} {L : List Nat} (h : Clobbers z z' callerSaved) : jd_Kp z z' L :=
  fun r a _ => h r a
theorem jd_ncs {r : Nat} (a : r ∉ callerSaved) : r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧
    r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31 := by
  simp [callerSaved] at a; omega

/-- The registers the dump may change (besides the caller-saved ones). -/
def jd_L : List Nat := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The dump's register invariant: `zero`, `sp`, `gp`, `s1 = stderr`, and `tp`. -/
structure jd_E (y z : Nat → BitVec 64) (S pe : Addr) : Prop where
  r0 : z 0 = 0
  r2 : z 2 = S
  r3 : z 3 = gpAddr
  r9 : z 9 = pe
  ro : ∀ j, j ∉ callerSaved → j ∉ jd_L → z j = y j

def jd_free : List Nat := [1, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
  28, 29, 30, 31]

theorem jd_E.upd {y z : Nat → BitVec 64} {S pe : Addr} (h : jd_E y z S pe) {r : Nat}
    (v : BitVec 64) (hr : r ∈ jd_free) : jd_E y (updX z r v) S pe := by
  have hn : ∀ j ∈ [0, 2, 3, 9], j ≠ r := (show ∀ r ∈ jd_free, ∀ j ∈ [0, 2, 3, 9], j ≠ r by decide) r hr
  have e : ∀ j ∈ [0, 2, 3, 9], updX z r v j = z j := fun j hj => by simp [updX, hn j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e 0 (by decide)]; exact h.r0
  · rw [e 2 (by decide)]; exact h.r2
  · rw [e 3 (by decide)]; exact h.r3
  · rw [e 9 (by decide)]; exact h.r9
  · intro j h1 h2
    have : j ≠ r := by
      rintro rfl
      exact (show ∀ r ∈ jd_free, r ∈ callerSaved ∨ r ∈ jd_L by decide) j hr |>.elim h1 h2
    simp [updX, this]; exact h.ro j h1 h2

theorem jd_E.clob {y z z' : Nat → BitVec 64} {S pe : Addr} (h : jd_E y z S pe)
    (hc : Clobbers z z' callerSaved) : jd_E y z' S pe :=
  ⟨by rw [hc 0 (by decide)]; exact h.r0, by rw [hc 2 (by decide)]; exact h.r2,
   by rw [hc 3 (by decide)]; exact h.r3, by rw [hc 9 (by decide)]; exact h.r9,
   fun j h1 h2 => by rw [hc j h1]; exact h.ro j h1 h2⟩

/-- Peel register updates off a `jd_E` goal. -/
macro "jd_jce" h:ident : tactic => `(tactic| (repeat (first | exact $h | refine jd_E.upd ?_ _ (by decide))))

/-- `jd_kp hz`: `jd_Kp z z' L` for `z'` an update chain of `z` (given as `hz : chain = z'`). -/
macro "jd_kp" hz:ident : tactic => `(tactic| (
  intro r h1 h2; have h3 := jd_ncs h1
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at h2
  rw [← $hz]; simp [updX, h3, h2]))

theorem jd_strategy_le (i : JIn) (pc : Nat) : strategy i pc ≤ 5 := by
  unfold strategy
  simp only [S_NO_FEEDBACK, S_ARRAY, S_GENERIC, S_BOOL, S_INT, S_DOUBLE]
  repeat (first | omega | split)

theorem jd_slt_ofInt0 {v : Int} (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    (BitVec.ofInt 64 v).slt 0#64 = true ↔ v < 0 := by
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  simp

theorem jd_sext_ofInt {v : Int} (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le_mul_two (by omega) (by omega), Int.bmod_eq_of_le_mul_two (by omega) (by omega)]

theorem jd_inc_bv {k : Nat} (h : k + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k + 1#64)) = BitVec.ofNat 64 (k + 1) := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k + 1#64) = BitVec.ofNat 32 (k + 1) by
    apply BitVec.eq_of_toNat_eq; simp; try omega]
  exact sext_ofNat h

theorem jd_shl2 {k : Nat} (hk : k < 2 ^ 60) : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega

section
variable [G : EngineGS]

theorem jd_code_rd0 (ws : List W) (b : Addr) (i : Nat) (w : W) (hi : ws[i]? = some w) :
    bytesAt b rwPerm (codeBytes ws) ⊢
      ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w ∗
      (ptsN (b + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗ bytesAt b rwPerm (codeBytes ws)) := by
  have hl : i < ws.length := by
    rcases Nat.lt_or_ge i ws.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hi
  have e : ws[i] = w := by simpa [List.getElem?_eq_getElem hl] using hi
  iintro H
  ihave ⟨Hw, K⟩ := code_upd ws [] b i hl $$ [H]
  · simp only [List.append_nil]; iexact H
  rw [e]; iframe Hw
  iintro Hw
  ihave H := K $$ %w Hw
  rw [← e, List.set_getElem_self]; simp only [List.append_nil]; iexact H

/-- The top `W` words of a stack chunk of `K` words below `a`. -/
theorem jd_stk_top {a : Addr} {K W : Nat} (hW : W ≤ K) (hK : 8 * K ≤ a.toNat) :
    slots (a - BitVec.ofNat 64 (8 * K)) K ⊣⊢
      slots (a - BitVec.ofNat 64 (8 * K)) (K - W) ∗ slots (a - BitVec.ofNat 64 (8 * W)) W :=
  slots_split_top W hW (by bv_omega)

end

section
variable [G : EngineGS] [HG : HeapGS]

theorem jd_bytesQ_addr {a b : Addr} {dq : DFrac} {p : Perm} {s : List Byte} (h : a = b) :
    bytesQ a dq p s ⊢ bytesQ b dq p s := h ▸ .rfl

theorem jd_objAt_fnRo {p : Addr} {fi : FnInfo} : objAt p (.fn fi) ⊢ fnRo p fi := by
  unfold objAt objRo
  simp only [objRest]
  iintro ⟨-, -, -, -, H, -⟩
  iexact H

theorem jd_objAt_name {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ∃ (nm : Addr) (pn : Perm) (s : List Byte), ⌜pn.r = true ∧ nm ≠ 0 ∧ 0 ∉ s ∧ s.length < 2 ^ 32⌝ ∗
      ptsN (p + 8#64) .discard rwPerm 8 nm ∗ bytesQ nm .discard pn (s ++ [0]) := by
  unfold objAt objRo objRest nameAt cstrQ
  iintro ⟨-, -, -, ⟨%nm, %pn, %s, %⟨h1, h2, h3⟩, Hn, %h0, Hs⟩, -⟩
  iexists nm, pn, s; iframe Hn Hs; ipureintro; exact ⟨h1, h2, h0, h3⟩

theorem jd_fnRo_bnd {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ⌜1 ≤ fi.fc.len ∧ fi.fc.len ≤ 65535⌝ := by
  unfold fnRo
  iintro ⟨%h, -⟩
  ipureintro
  obtain ⟨⟨h0, h1, -, -, -, -⟩, -⟩ := h
  refine ⟨?_, h1⟩
  rcases Nat.lt_or_ge fi.fc.len 1 with c | c
  · simp [FnCode.depthAt, show fi.fc.len = 0 by omega] at h0
  · exact c

/-- `stderr` out of the world, with a closer that forgets the stream's state. -/
theorem jd_rtWorld_err {pe : Addr} : ⊢ ptsN &stderr#64 .discard rwPerm 8 pe -∗ rtWorld -∗
    ∃ os fe ue ae qe, osIs os ∗ fileAt pe fe ue ae qe ∗ ⌜OutFd os fe ∧ pe ≠ 0⌝ ∗ bnAt eBn ∗
      anyBytes eDig 780 ∗
      (∀ os' fd u af q, ⌜SameFds os os' ∧ OutFd os fd⌝ -∗ osIs os' -∗ fileAt pe fd u af q -∗ bnAt eBn -∗
        anyBytes eDig 780 -∗ rtWorld) := by
  iintro #Hp HW
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  icases HS with ⟨%po, %pe', %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  ihave %e := (ptsN_agree (p := rwPerm) (dq1 := .discard) (dq2 := .discard) 8 &stderr#64 pe pe') $$ [$Hp $Hpe]
  subst e
  iexists os, fe, ue, ae, qe
  iframe Hos HFe Hbn Hd
  isplitr; · ipureintro; exact ⟨he, hpe⟩
  iintro %os' %fd %u %af %q %⟨hs, hfd⟩ Hos HFe Hbn Hd
  iapply rtWorld_open.2; iexists os'; iframe
  iexists po, pe, fo, uo, ao, fd, u, af, qo, q; iframe; iframe Hp
  ipureintro; exact ⟨ho.of_same hs, hfd.of_same hs, hpo, hpe⟩

/-! ### Library calls on `stderr`, with the world and a stack chunk of `K` words -/

section calls
variable [Holds SafeJIT.Sep.fprintf_spec.Stmt]
variable [Holds SafeJIT.Sep.fputc_spec.Stmt]
variable [Holds SafeJIT.Sep.fwrite_spec.Stmt]
variable [Holds SafeJIT.Sep.rv_disasm_spec.Stmt]
variable [Holds SafeJIT.Sep.disasm_insn_spec.Stmt]
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {K : Nat}

/-- `fprintf(stderr, fs, …)`. -/
theorem jd_err_fprintf {fs : List Byte} {ss : List StrR} {mr : Nat} {dqf : DFrac} {pf : Perm}
    (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hK : 8 * K ≤ (x 2).toNat) (hK1 : 166 ≤ K)
    (hpr : pr.r = true) (hpf : pf.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 63)
    (hV : FmtS fs (regArgs x) ss mr) (hmr : mr < 2 ^ 63) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗ strsAt ss -∗
      (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fprintf#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HC #Hpe Hs HW HB HSs K
  ihave #HF := rtCtx_fmt $$ HC
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨ho, hpe⟩, Hbn, Hd, Hcl⟩ := jd_rtWorld_err $$ Hpe HW
  ihave ⟨Hlo, Hhi⟩ := (jd_stk_top (a := x 2) (W := 166) hK1 hK).1 $$ Hs
  iapply fprintf_spec (x := x) (m := mr) hx0 hsp hpf h0 (by omega) (by omega) pr hpr ⟨mr, hV, le_refl _⟩
    hpe ho (by omega) $$ Hc HF [Hhi] Hos HFe HB HSs Hbn Hd
  · rw [show x 2 - 1328 = x 2 - BitVec.ofNat 64 (8 * 166) from rfl]; iexact Hhi
  iintro %os' %x' %f' %⟨hc, hg, hs⟩ Hhi Hos ⟨%fd, %u, %af, %pos, %hfd, HFe⟩ - - Hbn Hd
  iapply K $$ %x' %f' %⟨hc, jd_agS hg⟩ [Hlo Hhi] [Hos HFe Hbn Hd Hcl]
  · iapply (jd_stk_top (a := x 2) (W := 166) hK1 hK).2; iframe Hlo; iexact Hhi
  · iapply Hcl $$ %os' %fd %u %af %pos %⟨hs, hfd⟩ Hos HFe Hbn Hd

/-- `fputc(c, stderr)`. -/
theorem jd_err_fputc (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hK : 8 * K ≤ (x 2).toNat) (hK1 : 18 ≤ K) :
    ⊢ textCode -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 11) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fputc#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #Hpe Hs HW K
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨ho, hpe⟩, Hbn, Hd, Hcl⟩ := jd_rtWorld_err $$ Hpe HW
  ihave ⟨Hlo, Hhi⟩ := (jd_stk_top (a := x 2) (W := 18) hK1 hK).1 $$ Hs
  iapply fputc_spec (x := x) hx0 hsp ho $$ Hc [Hhi] Hos HFe
  · rw [show x 2 - 144 = x 2 - BitVec.ofNat 64 (8 * 18) from rfl]; iexact Hhi
  iintro %os' %x' %pos %⟨hc, hs⟩ Hhi Hos HFe
  iapply K $$ %x' %hc [Hlo Hhi] [Hos HFe Hbn Hd Hcl]
  · iapply (jd_stk_top (a := x 2) (W := 18) hK1 hK).2; iframe Hlo; iexact Hhi
  · iapply Hcl $$ %os' %fe %ue %ae %pos %⟨hs, ho⟩ Hos HFe Hbn Hd

/-- `fwrite(p, 1, n, stderr)`. -/
theorem jd_err_fwrite {dq : DFrac} {p : Perm} {bs : List Byte} (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0)
    (hK : 8 * K ≤ (x 2).toNat) (hK1 : 16 ≤ K) (hlen : bs.length = (x 11).toNat * (x 12).toNat)
    (hr : p.r = true) :
    ⊢ textCode -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 13) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ bytesQ (x 10) dq p bs -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fwrite#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #Hpe Hs HW HB K
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨ho, hpe⟩, Hbn, Hd, Hcl⟩ := jd_rtWorld_err $$ Hpe HW
  ihave ⟨Hlo, Hhi⟩ := (jd_stk_top (a := x 2) (W := 16) hK1 hK).1 $$ Hs
  iapply fwrite_spec (x := x) (Φ := Φ) (f := f) hx0 hsp ho hlen hr $$ Hc [Hhi] Hos HFe HB
  · rw [show x 2 - 128 = x 2 - BitVec.ofNat 64 (8 * 16) from rfl]; iexact Hhi
  iintro %os' %x' %pos %⟨hc, hs⟩ Hhi Hos HFe -
  iapply K $$ %x' %hc [Hlo Hhi] [Hos HFe Hbn Hd Hcl]
  · iapply (jd_stk_top (a := x 2) (W := 16) hK1 hK).2; iframe Hlo; iexact Hhi
  · iapply Hcl $$ %os' %fe %ue %ae %pos %⟨hs, ho⟩ Hos HFe Hbn Hd

/-- `rv_disasm(stderr, w, addr)`. -/
theorem jd_err_rv (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hK : 8 * K ≤ (x 2).toNat)
    (hK1 : rvW ≤ K) (hpr : pr.r = true) :
    ⊢ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rv_disasm#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hpe Hs HW K
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨ho, hpe⟩, Hbn, Hd, Hcl⟩ := jd_rtWorld_err $$ Hpe HW
  ihave ⟨Hlo, Hhi⟩ := (jd_stk_top (a := x 2) (W := rvW) hK1 hK).1 $$ Hs
  iapply rv_disasm_spec (x := x) (f := f) (Φ := Φ) hx0 hgp hsp (by unfold rvW at *; omega) pr hpr hpe ho
    $$ HC Hhi Hos HFe Hbn Hd
  iintro %os' %x' %f' %⟨hc, hg, hs⟩ Hhi Hos ⟨%fd, %u, %af, %pos, %hfd, HFe⟩ Hbn Hd
  iapply K $$ %x' %f' %⟨hc, jd_agS hg⟩ [Hlo Hhi] [Hos HFe Hbn Hd Hcl]
  · iapply (jd_stk_top (a := x 2) (W := rvW) hK1 hK).2; iframe Hlo; iexact Hhi
  · iapply Hcl $$ %os' %fd %u %af %pos %⟨hs, hfd⟩ Hos HFe Hbn Hd

/-- `disasm_insn(stderr, p, pc)` on the top `diW nj` words of the stack chunk. -/
theorem jd_err_di {fi : FnInfo} {p : Addr} {pc nj : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hK : 8 * K ≤ (x 2).toNat)
    (hK1 : diW nj ≤ K) (hpr : pr.r = true) (hp : x 11 = p) (hpc : x 12 = BitVec.ofNat 64 pc)
    (hd : 0 ≤ fi.fc.depthAt pc) :
    ⊢ □ rtCtx pr -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗ □ objAt p (.fn fi) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ globalsInv -∗ joinSt nj -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&disasm_insn#64, x, f⟩) {{ Φ }} := by
  iintro #HC #H1 #Hpe #Ho Hs HW HG HJ K
  ihave ⟨Hlo, Hhi⟩ := (jd_stk_top (a := x 2) (W := diW nj) hK1 hK).1 $$ Hs
  iapply disasm_insn_spec (x := x) (f := f) (Φ := Φ) (nj := nj) (pm := pr) (fi := fi) (pc := pc)
    hx0 hgp hsp (by omega) hpr hp hpc hd $$ HC H1 Hpe Ho Hhi HW HG HJ
  iintro %x' %f' %⟨hc, hg, -⟩ Hhi HW HG HJ
  iapply K $$ %x' %f' %⟨hc, hg⟩ [Hlo Hhi] HW HG HJ
  iapply (jd_stk_top (a := x 2) (W := diW nj) hK1 hK).2; iframe Hlo; iexact Hhi

end calls
end

/-! ### The format strings and tables -/

theorem jd_FmtS_dI {t r : List Byte} {wl : Nat} {c : Byte} {v : BitVec 64} {args : List (BitVec 64)}
    {ss : List StrR} {m : Nat} (h : parseDir t = ⟨false, wl, none, 0, c, r⟩) (hc : c = 100 ∨ c = 120)
    (hw : wl ≤ 26) (hr : FmtS r args ss m) : FmtS (37 :: t) (v :: args) ss (26 + m) := by
  refine (show ss = [] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · rcases hc with rfl | rfl <;>
    simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, intMax] <;> omega
  rcases hc with rfl | rfl <;> simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

/-- `"[jit] failed to compile %s\n"` -/
def jd_failA : List Byte := sb "[jit] failed to compile "
def jd_failF : List Byte := jd_failA ++ 37 :: 115 :: [10]
/-- `"[jit] compiled %s: %d bytecode bytes -> %d RV64 insns, %d guards\n"` -/
def jd_trF3 : List Byte := sb " RV64 insns, " ++ 37 :: 100 :: sb " guards\n"
def jd_trF2 : List Byte := sb " bytecode bytes -> " ++ 37 :: 100 :: jd_trF3
def jd_trF1 : List Byte := sb ": " ++ 37 :: 100 :: jd_trF2
def jd_trF : List Byte := sb "[jit] compiled " ++ 37 :: 115 :: jd_trF1
/-- `"== RV64 code for %s (%d insns, %d guards) ==\n"` -/
def jd_hdF2 : List Byte := sb " insns, " ++ 37 :: 100 :: sb " guards) ==\n"
def jd_hdF1 : List Byte := sb " (" ++ 37 :: 100 :: jd_hdF2
def jd_hdF : List Byte := sb "== RV64 code for " ++ 37 :: 115 :: jd_hdF1
/-- `"    %4x:  %08x  "` -/
def jd_inF1 : List Byte := sb ":  " ++ 37 :: 48 :: 56 :: 120 :: sb "  "
def jd_inF : List Byte := sb "    " ++ 37 :: 52 :: 120 :: jd_inF1
/-- `"%s%s"` -/
def jd_ssF : List Byte := [37, 115, 37, 115]
/-- `" -> %s"` -/
def jd_arF : List Byte := sb " -> " ++ [37, 115]

theorem jd_failF_img : (postText.drop 5560).take (jd_failF.length + 1) = jd_failF ++ [0] := by decide +kernel
theorem jd_trF_img : (postText.drop 5488).take (jd_trF.length + 1) = jd_trF ++ [0] := by decide +kernel
theorem jd_hdF_img : (postText.drop 5592).take (jd_hdF.length + 1) = jd_hdF ++ [0] := by decide +kernel
theorem jd_inF_img : (postText.drop 5640).take (jd_inF.length + 1) = jd_inF ++ [0] := by decide +kernel
theorem jd_ssF_img : (postText.drop 5688).take (jd_ssF.length + 1) = jd_ssF ++ [0] := by decide +kernel
theorem jd_arF_img : (postText.drop 5696).take (jd_arF.length + 1) = jd_arF ++ [0] := by decide +kernel
theorem jd_emp_img : (postText.drop 5656).take (([] : List Byte).length + 1) = [] ++ [0] := by decide +kernel
theorem jd_com_img : (postText.drop 536).take ([44].length + 1) = [(44 : Byte)] ++ [0] := by decide +kernel
theorem jd_semi_img : (postText.drop 5664).take (sb "  ;").length = sb "  ;" := by decide +kernel
theorem jd_fbk_img : (postText.drop 5672).take (sb "   feedback=").length = sb "   feedback=" := by
  decide +kernel

/-- The feedback names (`"int"`, …, `"other"`) and `strategy_names`. -/
def jd_fbNames : List (BitVec 64) := [0x40019648, 0x40019650, 0x40019658, 0x40019660, 0x40019668]
def jd_stNames : List (BitVec 64) := [0x40019670, 0x40019648, 0x40019678, 0x40019658, 0x40018ca8, 0x40019680]
theorem jd_fbNames_img : (postText.drop 10776).take (wordsBytes jd_fbNames).length = wordsBytes jd_fbNames := by
  decide +kernel
theorem jd_stNames_img : (postText.drop 10816).take (wordsBytes jd_stNames).length = wordsBytes jd_stNames := by
  decide +kernel

/-- The C string at offset `j` of the read-only data. -/
def jd_roStr (j : Nat) : List Byte := (postText.drop j).takeWhile (· ≠ 0)
theorem jd_fbNames_ok : ∀ i < 5, (jd_fbNames.getD i 0 - &_etext#64).toNat ≤ postTextLen ∧
    &_etext#64 + BitVec.ofNat 64 (jd_fbNames.getD i 0 - &_etext#64).toNat = jd_fbNames.getD i 0 ∧
    (postText.drop (jd_fbNames.getD i 0 - &_etext#64).toNat).take
      ((jd_roStr (jd_fbNames.getD i 0 - &_etext#64).toNat).length + 1) =
      jd_roStr (jd_fbNames.getD i 0 - &_etext#64).toNat ++ [0] := by decide +kernel
theorem jd_stNames_ok : ∀ i < 6, (jd_stNames.getD i 0 - &_etext#64).toNat ≤ postTextLen ∧
    &_etext#64 + BitVec.ofNat 64 (jd_stNames.getD i 0 - &_etext#64).toNat = jd_stNames.getD i 0 ∧
    (postText.drop (jd_stNames.getD i 0 - &_etext#64).toNat).take
      ((jd_roStr (jd_stNames.getD i 0 - &_etext#64).toNat).length + 1) =
      jd_roStr (jd_stNames.getD i 0 - &_etext#64).toNat ++ [0] := by decide +kernel

theorem jd_failF_fmt (a : BitVec 64) (args : List (BitVec 64)) (pn : Perm) (s : List Byte) (ha : a ≠ 0)
    (hp : pn.r = true) (h0 : 0 ∉ s) :
    FmtS jd_failF (a :: args) [⟨a, .discard, pn, s⟩] (jd_failA.length + (s.length + (1 + 0))) :=
  FmtS.lits jd_failA (by decide +kernel) <| FmtS.dS (r := [10]) rfl ha rfl hp h0 <|
    FmtS.lits [10] (by decide) (FmtS.nil _)

theorem jd_trF_fmt (a b c d e g : BitVec 64) (pn : Perm) (s : List Byte) (ha : a ≠ 0) (hp : pn.r = true)
    (h0 : 0 ∉ s) : ∃ m, m ≤ s.length + 200 ∧ FmtS jd_trF [a, b, c, d, e, g] [⟨a, .discard, pn, s⟩] m :=
  ⟨_, by simp [sb]; omega,
    FmtS.lits (sb "[jit] compiled ") (t := 37 :: 115 :: jd_trF1) (by decide +kernel) <|
    FmtS.dS (r := jd_trF1) rfl ha rfl hp h0 <|
    FmtS.lits (sb ": ") (t := 37 :: 100 :: jd_trF2) (by decide +kernel) <|
    jd_FmtS_dI (r := jd_trF2) (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    FmtS.lits (sb " bytecode bytes -> ") (t := 37 :: 100 :: jd_trF3) (by decide +kernel) <|
    jd_FmtS_dI (r := jd_trF3) (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    FmtS.lits (sb " RV64 insns, ") (t := 37 :: 100 :: sb " guards\n") (by decide +kernel) <|
    jd_FmtS_dI (r := sb " guards\n") (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    (List.append_nil (sb " guards\n")) ▸ FmtS.lits (sb " guards\n") (by decide +kernel) (FmtS.nil _)⟩

theorem jd_hdF_fmt (a b c d e g : BitVec 64) (pn : Perm) (s : List Byte) (ha : a ≠ 0) (hp : pn.r = true)
    (h0 : 0 ∉ s) : ∃ m, m ≤ s.length + 200 ∧ FmtS jd_hdF [a, b, c, d, e, g] [⟨a, .discard, pn, s⟩] m :=
  ⟨_, by simp [sb]; omega,
    FmtS.lits (sb "== RV64 code for ") (t := 37 :: 115 :: jd_hdF1) (by decide +kernel) <|
    FmtS.dS (r := jd_hdF1) rfl ha rfl hp h0 <|
    FmtS.lits (sb " (") (t := 37 :: 100 :: jd_hdF2) (by decide +kernel) <|
    jd_FmtS_dI (r := jd_hdF2) (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    FmtS.lits (sb " insns, ") (t := 37 :: 100 :: sb " guards) ==\n") (by decide +kernel) <|
    jd_FmtS_dI (r := sb " guards) ==\n") (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    (List.append_nil (sb " guards) ==\n")) ▸ FmtS.lits (sb " guards) ==\n") (by decide +kernel) (FmtS.nil _)⟩

theorem jd_inF_fmt (a b c d e g : BitVec 64) : ∃ m, m ≤ 200 ∧ FmtS jd_inF [a, b, c, d, e, g] [] m :=
  ⟨_, by simp [sb],
    FmtS.lits (sb "    ") (t := 37 :: 52 :: 120 :: jd_inF1) (by decide +kernel) <|
    jd_FmtS_dI (r := jd_inF1) (wl := 4) (c := 120) rfl (by decide) (by decide) <|
    FmtS.lits (sb ":  ") (t := 37 :: 48 :: 56 :: 120 :: sb "  ") (by decide +kernel) <|
    jd_FmtS_dI (r := sb "  ") (wl := 8) (c := 120) rfl (by decide) (by decide) <|
    (List.append_nil (sb "  ")) ▸ FmtS.lits (sb "  ") (by decide +kernel) (FmtS.nil _)⟩

theorem jd_ssF_fmt (a b c d e g : BitVec 64) (p1 p2 : Perm) (s1 s2 : List Byte) (ha : a ≠ 0) (hb : b ≠ 0)
    (hp1 : p1.r = true) (hp2 : p2.r = true) (h1 : 0 ∉ s1) (h2 : 0 ∉ s2) :
    ∃ m, m ≤ s1.length + s2.length ∧
      FmtS jd_ssF [a, b, c, d, e, g] [⟨a, .discard, p1, s1⟩, ⟨b, .discard, p2, s2⟩] m :=
  ⟨_, by simp, FmtS.dS (r := [37, 115]) rfl ha rfl hp1 h1 <| FmtS.dS (r := []) rfl hb rfl hp2 h2 (FmtS.nil _)⟩

theorem jd_arF_fmt (a b c d e g : BitVec 64) (pn : Perm) (s : List Byte) (ha : a ≠ 0) (hp : pn.r = true)
    (h0 : 0 ∉ s) : ∃ m, m ≤ s.length + 10 ∧ FmtS jd_arF [a, b, c, d, e, g] [⟨a, .discard, pn, s⟩] m :=
  ⟨_, by simp [sb]; omega,
    FmtS.lits (sb " -> ") (t := [37, 115]) (by decide +kernel) <| FmtS.dS (r := []) rfl ha rfl hp h0 (FmtS.nil _)⟩

section
variable [G : EngineGS] [HG : HeapGS]

/-- A pointer `vs[i]` of a table at offset `o` of the read-only data, and its C string. -/
theorem jd_ro_tbl {pr : Perm} (vs : List (BitVec 64)) (o : Nat)
    (himg : (postText.drop o).take (wordsBytes vs).length = wordsBytes vs) (ho : o ≤ postTextLen)
    (i : Nat) (hi : i < vs.length)
    (hok : (vs.getD i 0 - &_etext#64).toNat ≤ postTextLen ∧
      &_etext#64 + BitVec.ofNat 64 (vs.getD i 0 - &_etext#64).toNat = vs.getD i 0 ∧
      (postText.drop (vs.getD i 0 - &_etext#64).toNat).take
        ((jd_roStr (vs.getD i 0 - &_etext#64).toNat).length + 1) =
        jd_roStr (vs.getD i 0 - &_etext#64).toNat ++ [0]) :
    rtCtx pr ⊢ ptsN (&_etext#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * i)) .discard pr 8 (vs.getD i 0) ∗
      bytesQ (vs.getD i 0) .discard pr (jd_roStr (vs.getD i 0 - &_etext#64).toNat ++ [0]) := by
  iintro #HC
  ihave #HR := rtCtx_ro $$ HC
  obtain ⟨h1, h2, h3⟩ := hok
  isplitl []
  · ihave #Hd := roImg_bytes o _ himg ho $$ HR
    ihave ⟨Hw, -⟩ := args_elem vs i _ hi $$ Hd
    rw [show vs.getD i 0 = vs[i] by simp [hi]]; iexact Hw
  · ihave Hs := roImg_str _ _ h3 h1 $$ HR
    rw [h2]; iexact Hs

/-- The feedback list's separator: `","` or `""`. -/
theorem jd_sep_str {pr : Perm} {v : BitVec 64} (hv : v = 0x40018218#64 ∨ v = 0x40019618#64) :
    rtCtx pr ⊢ ∃ s : List Byte, ⌜0 ∉ s ∧ s.length ≤ 1⌝ ∗ bytesQ v .discard pr (s ++ [0]) := by
  iintro #HC
  ihave #HR := rtCtx_ro $$ HC
  rcases hv with rfl | rfl
  · iexists [44]
    isplitr; · ipureintro; decide
    ihave H := roImg_str (pm := pr) 536 [44] jd_com_img (by decide) $$ HR
    rw [show (0x40018218#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 536 by decide]
    iexact H
  · iexists []
    isplitr; · ipureintro; decide
    ihave H := roImg_str (pm := pr) 5656 [] jd_emp_img (by decide) $$ HR
    rw [show (0x40019618#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 5656 by decide]
    iexact H

end

/-- The registers `jit_compile`'s debugging output may change. -/
def jd_C : List Nat := [1, 8, 9, 18, 19, 22] ++ callerSaved

theorem jd_JdK {y z : Nat → BitVec 64} (h : Clobbers y z jd_C) : JdK y z := fun r h1 h2 =>
  h r (by simp only [jd_C, List.mem_append, not_or]; exact ⟨h2, h1⟩)

theorem jd_csm {y z : Nat → BitVec 64} (h : Clobbers y z callerSaved) : Clobbers y z jd_C :=
  h.mono fun _ hj => List.mem_append_right _ hj

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Sep.fprintf_spec.Stmt]
variable [Holds SafeJIT.Sep.fputc_spec.Stmt]
variable [Holds SafeJIT.Sep.fwrite_spec.Stmt]
variable [Holds SafeJIT.Sep.rv_disasm_spec.Stmt]
variable [Holds SafeJIT.Sep.disasm_insn_spec.Stmt]
variable [Holds SafeJIT.Jit.strategy_spec.Stmt]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
-- `4001046c` (`+0x420`): `opt.trace_jit`'s failure line.
spec_holds jc_fail := by
  iintro #Hc #HC #Ho #O12 Hs HW K
  sl_step Hc
  sl_step Hc with O12
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    iapply K $$ %_ %f %⟨jd_JdK (by eclobu (fun _ _ => rfl)), by sl_simp, jd_fR⟩ Hs HW
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave ⟨%nm, %pn, %s, %⟨hpn, hnm, h0, hsl⟩, #H8, #Hs0⟩ := jd_objAt_name $$ Ho
  ihave %hal := objAt_al $$ Ho
  sl_step Hc with H8
  all_goals try bv_omega
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzC : Clobbers y z jd_C := by subst hz; eclobu (fun _ _ => rfl)
  have z0 : z 0 = 0 := (hzC 0 (by decide)).trans y0
  have z2 : z 2 = S := (hzC 2 (by decide)).trans y2
  ihave ⟨-, -, -, #HI⟩ := rtCtx_open $$ HC
  ihave HM := roImg_str (pm := pr) 5560 jd_failF jd_failF_img (by decide) $$ HI
  iapply jd_err_fprintf (x := z) (K := K) (pr := pr) (fs := jd_failF) (ss := [⟨nm, .discard, pn, s⟩])
    z0 (by rw [z2]; exact hS) (by rw [z2]; exact hK) hK1 hpr hpr (by decide +kernel) (by decide +kernel)
    (by subst hz; simp only [updX, regArgs]; simp; exact jd_failF_fmt nm _ pn s hnm hpn h0)
    (by simp [jd_failA, sb]; omega) $$ Hc HC [] [Hs] HW [HM] [Hs0]
  · rw [← hz]; sl_simp; iexact Hpe
  · rw [z2]; iexact Hs
  · iapply jd_bytesQ_addr (by subst hz; sl_simp; try rfl) $$ HM
  · simp only [strsAt]; iframe Hs0
  iintro %z' %f' %⟨hc, hg⟩ Hs HW
  sl_ret hz
  sl_step Hc
  sl_step Hc
  have hC' := hzC.trans (jd_csm hc)
  iapply K $$ %_ %f' %⟨jd_JdK (by eclobu hC'), by sl_simp; exact (hC' 0 (by decide)).trans y0, hg⟩ [Hs] HW
  · rw [z2]; iexact Hs

end


theorem jd_fbNames_len : ∀ i < 5, (jd_roStr (jd_fbNames.getD i 0 - &_etext#64).toNat).length ≤ 16 := by
  decide +kernel
theorem jd_stNames_len : ∀ i < 6, (jd_roStr (jd_stNames.getD i 0 - &_etext#64).toNat).length ≤ 16 := by
  decide +kernel

theorem jd_shl3 {s : Nat} (hs : s ≤ 5) : BitVec.ofNat 64 s <<< (3#6 : BitVec 6) = BitVec.ofNat 64 (8 * s) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega


section
variable [G : EngineGS]
theorem jd_open4 {a : Addr} : slots a 4 ⊢ (∃ w : BitVec 64, ptsN a (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a + 8#64) (.own 1) rwPerm 8 w) ∗ (∃ w : BitVec 64, ptsN (a + 16#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a + 24#64) (.own 1) rwPerm 8 w) := by
  simp only [slots, BitVec.add_assoc, BitVec.reduceAdd]
  iintro ⟨H0, H1, H2, H3, -⟩
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  iexact H3

theorem jd_open6 {a : Addr} : slots a 6 ⊢ (∃ w : BitVec 64, ptsN a (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a + 8#64) (.own 1) rwPerm 8 w) ∗ (∃ w : BitVec 64, ptsN (a + 16#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a + 24#64) (.own 1) rwPerm 8 w) ∗ (∃ w : BitVec 64, ptsN (a + 32#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a + 40#64) (.own 1) rwPerm 8 w) := by
  simp only [slots, BitVec.add_assoc, BitVec.reduceAdd]
  iintro ⟨H0, H1, H2, H3, H4, H5, -⟩
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  iexact H5
theorem jd_open2 {a : Addr} : slots a 2 ⊢ (∃ w : BitVec 64, ptsN a (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a + 8#64) (.own 1) rwPerm 8 w) := by
  simp only [slots, BitVec.add_assoc, BitVec.reduceAdd]
  iintro ⟨H0, H1, -⟩
  isplitl [H0]; · iexact H0
  iexact H1

theorem jd_close2 {a : Addr} : (∃ w : BitVec 64, ptsN a (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a + 8#64) (.own 1) rwPerm 8 w) ⊢ slots a 2 := by
  simp only [slots, BitVec.add_assoc, BitVec.reduceAdd]
  iintro ⟨H0, H1⟩
  iframe H0 H1

theorem jd_close4 {a : Addr} : (∃ w : BitVec 64, ptsN a (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a + 8#64) (.own 1) rwPerm 8 w) ∗ (∃ w : BitVec 64, ptsN (a + 16#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a + 24#64) (.own 1) rwPerm 8 w) ⊢ slots a 4 := by
  simp only [slots, BitVec.add_assoc, BitVec.reduceAdd]
  iintro ⟨H0, H1, H2, H3⟩
  iframe H0 H1 H2 H3

theorem jd_close6 {a : Addr} : (∃ w : BitVec 64, ptsN a (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a + 8#64) (.own 1) rwPerm 8 w) ∗ (∃ w : BitVec 64, ptsN (a + 16#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a + 24#64) (.own 1) rwPerm 8 w) ∗ (∃ w : BitVec 64, ptsN (a + 32#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a + 40#64) (.own 1) rwPerm 8 w) ⊢ slots a 6 := by
  simp only [slots, BitVec.add_assoc, BitVec.reduceAdd]
  iintro ⟨H0, H1, H2, H3, H4, H5⟩
  iframe H0 H1 H2 H3 H4 H5
end

section dump
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Sep.fprintf_spec.Stmt]
variable [Holds SafeJIT.Sep.fputc_spec.Stmt]
variable [Holds SafeJIT.Sep.fwrite_spec.Stmt]
variable [Holds SafeJIT.Sep.rv_disasm_spec.Stmt]
variable [Holds SafeJIT.Sep.disasm_insn_spec.Stmt]
variable [Holds SafeJIT.Jit.strategy_spec.Stmt]

/-- Where the feedback loop goes after bit `j - 1`. -/
def jd_fbNext (j : Nat) : Addr := if j < 5 then &compile_pass+0x338#64 else &compile_pass+0x370#64

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x390`: the feedback loop's step. -/
theorem jd_fbtail {y z f : Nat → BitVec 64} {Φ : Byte → IP} {S pe : Addr} {j : Nat} (hj : j < 5)
    (g : jd_E y z S pe) (h27 : z 27 = BitVec.ofNat 64 j) (h24 : z 24 = 0x4001aa18#64 + BitVec.ofNat 64 (8 * j))
    (h26 : z 26 = 5#64) :
    ⊢ textCode -∗
      (∀ z', ⌜jd_E y z' S pe ∧ jd_Kp z z' [1, 24, 27] ∧ z' 27 = BitVec.ofNat 64 (j + 1) ∧
          z' 24 = 0x4001aa18#64 + BitVec.ofNat 64 (8 * (j + 1))⌝ -∗
        WP (AExpr.run ⟨jd_fbNext (j + 1), z', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&compile_pass+0x364#64, z, f⟩) {{ Φ }} := by
  iintro #Hc K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have ek0 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (z 27 + 1#64)) = BitVec.ofNat 64 (j + 1) := by
    rw [h27, show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) by
      apply BitVec.eq_of_toNat_eq; simp,
      show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (j + 1)) = BitVec.ofNat 32 (j + 1) by
        apply BitVec.eq_of_toNat_eq; simp]
    exact sext_ofNat (by omega)
  have ek : z1 27 = BitVec.ofNat 64 (j + 1) := by rw [← hz1]; sl_simp; exact ek0
  rw [ek0, h26]
  rw [show (if ¬BitVec.ofNat 64 (j + 1) = 5#64 then (1073809200#64 : BitVec 64) else 1073809256#64) =
    jd_fbNext (j + 1) by
      unfold jd_fbNext; have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide]
  iapply K
  ipureintro
  refine ⟨by subst hz1; jd_jce g, by jd_kp hz1, ek, by rw [← hz1]; sl_simp; rw [h24]; bv_omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x384`: a set feedback bit's name, after the separator `a2`. -/
theorem jd_fbcall {y z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {S pe : Addr} {K j : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 166 ≤ K) (hpr : pr.r = true) (hj : j < 5)
    (g : jd_E y z S pe) (h10 : z 10 = pe) (h11 : z 11 = 0x40019638#64)
    (h12 : z 12 = 0x40018218#64 ∨ z 12 = 0x40019618#64)
    (h24 : z 24 = 0x4001aa18#64 + BitVec.ofNat 64 (8 * j)) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ z' f', ⌜jd_E y z' S pe ∧ jd_Kp z z' [1] ∧ FAgS f f'⌝ -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ WP (AExpr.run ⟨&compile_pass+0x364#64, z', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&compile_pass+0x358#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #Hpe Hs HW K
  obtain ⟨o1, o2, o3⟩ := jd_fbNames_ok j hj
  ihave ⟨#Hp, #Hn⟩ := jd_ro_tbl (pr := pr) jd_fbNames 10776 jd_fbNames_img (by decide) j
    (by simp [jd_fbNames]; omega) ⟨o1, o2, o3⟩ $$ HC
  ihave ⟨%s1, %⟨hs1, hs1l⟩, #H1⟩ := jd_sep_str h12 $$ HC
  rw [show &_etext#64 + BitVec.ofNat 64 10776 + BitVec.ofNat 64 (8 * j) = z 24 + 0#64 by rw [h24]; bv_omega]
  sl_step Hc with Hp
  sl_step Hc
  sl_regs z1 hz1
  have g1 : jd_E y z1 S pe := by subst hz1; jd_jce g
  ihave HM := roImg_str (pm := pr) 5688 jd_ssF jd_ssF_img (by decide) $$ [HC]
  · iapply rtCtx_ro; iexact HC
  have hnz : ∀ j < 5, jd_fbNames.getD j 0 ≠ 0 := by decide
  obtain ⟨m1, hm1, hf1⟩ := jd_ssF_fmt (z1 12) (z1 13) (z1 14) (z1 15) (z1 16) (z1 17) pr pr s1
    (jd_roStr (jd_fbNames.getD j 0 - &_etext#64).toNat)
    (by rw [← hz1]; sl_simp; rcases h12 with h | h <;> rw [h] <;> decide)
    (by rw [← hz1]; sl_simp; exact hnz j hj) hpr hpr hs1 (nz_takeWhile _)
  iapply jd_err_fprintf (x := z1) (K := K) (pr := pr) (fs := jd_ssF)
    (ss := [⟨z1 12, .discard, pr, s1⟩, ⟨z1 13, .discard, pr, jd_roStr (jd_fbNames.getD j 0 - &_etext#64).toNat⟩])
    g1.r0 (by rw [g1.r2]; exact hS) (by rw [g1.r2]; exact hK) hK1 hpr hpr
    (by decide +kernel) (by decide +kernel) hf1 (by have := jd_fbNames_len j hj; omega) $$ Hc HC [] [Hs] HW [HM] []
  · rw [← hz1]; sl_simp; rw [h10]; iexact Hpe
  · rw [g1.r2]; iexact Hs
  · rw [← hz1]; sl_simp; rw [h11]
    rw [show (0x40019638#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 5688 by decide]; iexact HM
  · simp only [strsAt]
    rw [← hz1]; sl_simp
    isplitl []; · iexact H1
    isplitl []; · iexact Hn
    iempintro
  iintro %z2 %f2 %⟨hc2, hg2⟩ Hs HW
  have g2 : jd_E y z2 S pe := g1.clob hc2
  sl_ret hz1
  sl_step Hc
  sl_regs z3 hz3
  have kp3 : jd_Kp z z3 [1] := by
    intro r a b
    have := jd_ncs a
    have : r ≠ 1 := by simpa using b
    rw [← hz3]; simp [updX, *]; rw [hc2 r a, ← hz1]; simp [updX, *]
  iapply K $$ %z3 %f2 %⟨by subst hz3; jd_jce g2, kp3, hg2⟩ [Hs] HW
  · rw [g1.r2]; iexact Hs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x364`: feedback bit `j`. -/
theorem jd_fbstep {y z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {S pe : Addr} {K j : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 166 ≤ K) (hpr : pr.r = true) (hj : j < 5)
    (g : jd_E y z S pe) (h23 : z 23 = 0x40018218#64) (h25 : z 25 = 0x40019000#64) (h26 : z 26 = 5#64)
    (h24 : z 24 = 0x4001aa18#64 + BitVec.ofNat 64 (8 * j)) (h27 : z 27 = BitVec.ofNat 64 j) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
      ptsN (S + 24#64) (.own 1) rwPerm 8 0x40019618#64 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ z' f', ⌜jd_E y z' S pe ∧ jd_Kp z z' [1, 24, 27] ∧ z' 27 = BitVec.ofNat 64 (j + 1) ∧
          z' 24 = 0x4001aa18#64 + BitVec.ofNat 64 (8 * (j + 1)) ∧ FAgS f f'⌝ -∗
        ptsN (S + 24#64) (.own 1) rwPerm 8 0x40019618#64 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run ⟨jd_fbNext (j + 1), z', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&compile_pass+0x338#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #Hpe H24 Hs HW K
  have fin : ∀ z3, jd_E y z3 S pe → jd_Kp z z3 [1] → z3 10 = pe → z3 11 = 0x40019638#64 →
      (z3 12 = 0x40018218#64 ∨ z3 12 = 0x40019618#64) →
      ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
        ptsN (S + 24#64) (.own 1) rwPerm 8 0x40019618#64 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        (∀ z' f', ⌜jd_E y z' S pe ∧ jd_Kp z z' [1, 24, 27] ∧ z' 27 = BitVec.ofNat 64 (j + 1) ∧
          z' 24 = 0x4001aa18#64 + BitVec.ofNat 64 (8 * (j + 1)) ∧ FAgS f f'⌝ -∗
          ptsN (S + 24#64) (.own 1) rwPerm 8 0x40019618#64 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
          WP (AExpr.run ⟨jd_fbNext (j + 1), z', f'⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&compile_pass+0x358#64, z3, f⟩) {{ Φ }} := by
    intro z3 g3 kp3 h10 h11 h12
    have q : ∀ r ∈ [24, 26, 27], z3 r = z r := by
      intro r hr; simp at hr; exact kp3 r (by rcases hr with rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl <;> decide)
    iintro #Hc #HC #Hpe H24 Hs HW K
    iapply (jd_fbcall (f := f) (j := j) hS hK hK1 hpr hj g3 h10 h11 h12 (by rw [q 24 (by simp), h24]))
      $$ Hc HC Hpe Hs HW
    iintro %z4 %f4 %⟨g4, kp4, hg4⟩ Hs HW
    have kp5 := jd_Kp.trans kp3 kp4
    have q4 : ∀ r ∈ [24, 26, 27], z4 r = z r := by
      intro r hr; simp at hr
      exact kp5 r (by rcases hr with rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl <;> decide)
    iapply (jd_fbtail (f := f4) hj g4 (by rw [q4 27 (by simp), h27]) (by rw [q4 24 (by simp), h24])
      (by rw [q4 26 (by simp), h26])) $$ Hc
    iintro %z' %⟨g', kp', e27, e24⟩
    iapply K $$ %z' %f4 %⟨g', jd_Kp.trans (kp5.mono (by simp)) kp', e27, e24, hg4⟩ H24 Hs HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : jd_E y z1 S pe := by subst hz1; jd_jce g
  have kp1 : jd_Kp z z1 [1] := by jd_kp hz1
  sl_cases hb
  · have q : ∀ r ∈ [24, 26, 27], z1 r = z r := by
      intro r hr; simp at hr; exact kp1 r (by rcases hr with rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl <;> decide)
    iapply (jd_fbtail (f := f) hj g1 (by rw [q 27 (by simp), h27]) (by rw [q 24 (by simp), h24])
      (by rw [q 26 (by simp), h26])) $$ Hc
    iintro %z' %⟨g', kp', e27, e24⟩
    iapply K $$ %z' %f %⟨g', jd_Kp.trans (kp1.mono (by simp)) kp', e27, e24, jd_fR⟩ H24 Hs HW
  sl_step Hc
  sl_step Hc
  sl_regs z2 hz2
  have g2 : jd_E y z2 S pe := by subst hz2; jd_jce g1
  have kp2 : jd_Kp z z2 [1] := jd_Kp.trans kp1 (by jd_kp hz2)
  sl_cases ha
  · iapply (fin z2 g2 kp2 (by rw [← hz2, ← hz1]; sl_simp; exact g.r9) (by rw [← hz2, ← hz1]; sl_simp; rw [h25]; rfl)
      (Or.inl (by rw [← hz2, ← hz1]; sl_simp; exact h23))) $$ Hc HC Hpe H24 Hs HW K
  sl_step Hc with H24
  all_goals try (rw [g2.r2])
  sl_regs z3 hz3
  iapply (fin z3 (by subst hz3; jd_jce g2) (jd_Kp.trans kp2 (by jd_kp hz3))
    (by rw [← hz3, ← hz2, ← hz1]; sl_simp; exact g.r9) (by rw [← hz3, ← hz2, ← hz1]; sl_simp; rw [h25]; rfl)
    (Or.inr (by rw [← hz3]; sl_simp))) $$ Hc HC Hpe H24 Hs HW K

set_option maxRecDepth 20000 in
/-- `+0x364`: the feedback bits `j`, …, `4`. -/
theorem jd_fb {y : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {S pe : Addr} {K : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 166 ≤ K) (hpr : pr.r = true) :
    ∀ (n j : Nat) (z f : Nat → BitVec 64), j + n + 1 = 5 → jd_E y z S pe → z 23 = 0x40018218#64 →
      z 25 = 0x40019000#64 → z 26 = 5#64 → z 24 = 0x4001aa18#64 + BitVec.ofNat 64 (8 * j) →
      z 27 = BitVec.ofNat 64 j →
      ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
        ptsN (S + 24#64) (.own 1) rwPerm 8 0x40019618#64 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        (∀ z' f', ⌜jd_E y z' S pe ∧ jd_Kp z z' [1, 24, 27] ∧ FAgS f f'⌝ -∗
          ptsN (S + 24#64) (.own 1) rwPerm 8 0x40019618#64 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
          WP (AExpr.run ⟨&compile_pass+0x370#64, z', f'⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&compile_pass+0x338#64, z, f⟩) {{ Φ }} := by
  intro n
  induction n with
  | zero =>
    intro j z f hj g h23 h25 h26 h24 h27
    iintro #Hc #HC #Hpe H24 Hs HW K
    iapply (jd_fbstep hS hK hK1 hpr (by omega) g h23 h25 h26 h24 h27) $$ Hc HC Hpe H24 Hs HW
    iintro %z' %f' %⟨g', kp', -, -, hf'⟩ H24 Hs HW
    unfold jd_fbNext; rw [if_neg (by omega)]
    iapply K $$ %_ %_ %⟨g', kp', hf'⟩ H24 Hs HW
  | succ n ih =>
    intro j z f hj g h23 h25 h26 h24 h27
    iintro #Hc #HC #Hpe H24 Hs HW K
    iapply (jd_fbstep hS hK hK1 hpr (by omega) g h23 h25 h26 h24 h27) $$ Hc HC Hpe H24 Hs HW
    iintro %z' %f' %⟨g', kp', e27, e24, hf'⟩ H24 Hs HW
    unfold jd_fbNext; rw [if_pos (by omega)]
    have kq : ∀ r, r ∉ callerSaved → r ∉ [1, 24, 27] → z' r = z r := kp'
    iapply (ih (j + 1) z' f' (by omega) g' (by rw [kq 23 (by decide) (by decide), h23])
      (by rw [kq 25 (by decide) (by decide), h25]) (by rw [kq 26 (by decide) (by decide), h26]) e24 e27)
      $$ Hc HC Hpe H24 Hs HW
    iintro %z'' %f'' %⟨g'', kp'', hf''⟩ H24 Hs HW
    iapply K $$ %_ %_ %⟨g'', jd_Kp.trans kp' kp'', jd_fT hf' hf''⟩ H24 Hs HW

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x31c`: an instruction's feedback and strategy, `"   feedback={…} -> strategy"`. -/
theorem jd_fbk {y z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo} {S pe fp : Addr}
    {K pc : Nat} {w0 : BitVec 64}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 166 ≤ K) (hpr : pr.r = true)
    (hpc : pc < fi.fc.len) (g : jd_E y z S pe) (h21 : z 21 = fp) (h19 : z 19 = BitVec.ofNat 64 pc)
    (h20 : z 20 = BitVec.ofNat 64 pc) (h23 : z 23 = 0x40018218#64) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt fp (.fn fi) -∗
      ptsN S (.own 1) rwPerm 8 w0 -∗ ptsN (S + 8#64) (.own 1) rwPerm 8 0x4001a950#64 -∗
      ptsN (S + 24#64) (.own 1) rwPerm 8 0x40019618#64 -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ z' f', ⌜jd_E y z' S pe ∧ jd_Kp z z' [1, 8, 24, 25, 26, 27] ∧ FAgS f f'⌝ -∗
        ptsN S (.own 1) rwPerm 8 w0 -∗ ptsN (S + 8#64) (.own 1) rwPerm 8 0x4001a950#64 -∗
        ptsN (S + 24#64) (.own 1) rwPerm 8 0x40019618#64 -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run ⟨&compile_pass+0x3ac#64, z', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&compile_pass+0x2f0#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #Hpe #Ho H0 H8 H24 Hs HW K
  have z0 : z 0 = 0 := g.r0
  ihave #Hfn := jd_objAt_fnRo $$ Ho
  unfold fnRo
  icases Hfn with ⟨%hwf, -, -, -, #Hcp, -, -, -, -, -, #Hfbp, #Hcode, -, -, -, -⟩
  ihave #HR := rtCtx_ro $$ HC
  ihave %hal := objAt_al $$ Ho
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : jd_E y z1 S pe := by subst hz1; jd_jce g
  ihave HB := roImg_bytes (pm := pr) 5672 _ jd_fbk_img (by decide) $$ HR
  iapply jd_err_fwrite (x := z1) (K := K) (bs := sb "   feedback=") g1.r0 (by rw [g1.r2]; exact hS)
    (by rw [g1.r2]; exact hK) (by omega) (by rw [← hz1]; sl_simp; decide) hpr $$ Hc [] [Hs] HW [HB]
  · rw [← hz1]; sl_simp; rw [g.r9]; iexact Hpe
  · rw [g1.r2]; iexact Hs
  · rw [← hz1]; sl_simp
    rw [show (0x40019628#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 5672 by decide]; iexact HB
  iintro %z2 %hc2 Hs HW
  have g2 : jd_E y z2 S pe := g1.clob hc2
  sl_ret hz1
  have kp2 : jd_Kp z z2 [1] := jd_Kp.trans (by jd_kp hz1) (jd_Kp.clob hc2)
  have q2 : ∀ r ∈ [19, 20, 21, 23], z2 r = z r := by
    intro r hr; simp at hr; exact kp2 r (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
  ihave ⟨%b, Hf0, Hfcl⟩ := rtWorld_fb hpc $$ Ho HW
  sl_step Hc with Hfbp
  all_goals try (rw [q2 21 (by simp), h21])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hf0
  all_goals try (simp [updX, q2 19 (by simp), h19])
  sl_step Hc
  sl_regs z3 hz3
  have g3 : jd_E y z3 S pe := by subst hz3; jd_jce g2
  ihave HW := Hfcl $$ Hf0
  iapply jd_err_fputc (x := z3) (K := K) g3.r0 (by rw [g3.r2]; exact hS) (by rw [g3.r2]; exact hK) (by omega)
    $$ Hc [] [Hs] HW
  · rw [← hz3]; sl_simp; rw [g2.r9]; iexact Hpe
  · rw [g3.r2, g1.r2]; iexact Hs
  iintro %z4 %hc4 Hs HW
  have g4 : jd_E y z4 S pe := g3.clob hc4
  have := g4.r0
  sl_ret hz3
  have kp4 : jd_Kp z z4 [1, 8] := jd_Kp.trans (kp2.mono (by simp)) (jd_Kp.trans (by jd_kp hz3) (jd_Kp.clob hc4))
  sl_step Hc with H8
  all_goals try (rw [g4.r2])
  sl_step Hc with H0
  all_goals try (rw [g4.r2])
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z5 hz5
  have g5 : jd_E y z5 S pe := by subst hz5; jd_jce g4
  have kp5 : jd_Kp z z5 [1, 8, 24, 25, 26, 27] := jd_Kp.trans (kp4.mono (by simp)) (by jd_kp hz5)
  have q5 : ∀ r ∈ [19, 20, 21, 23], z5 r = z r := by
    intro r hr; simp at hr; exact kp5 r (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
  iapply (jd_fb hS hK hK1 hpr 4 0 z5 f rfl g5 (by rw [q5 23 (by simp), h23])
    (by rw [← hz5]; sl_simp) (by rw [← hz5]; sl_simp) (by rw [← hz5]; sl_simp; rfl)
    (by rw [← hz5]; sl_simp; rfl)) $$ Hc HC Hpe H24 [Hs] HW
  · rw [g3.r2]; iexact Hs
  iintro %z6 %f6 %⟨g6, kp6, hg6⟩ H24 Hs HW
  have kp6' : jd_Kp z z6 [1, 8, 24, 25, 26, 27] := jd_Kp.trans kp5 (kp6.mono (by simp))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z7 hz7
  have g7 : jd_E y z7 S pe := by subst hz7; jd_jce g6
  iapply jd_err_fputc (x := z7) (K := K) g7.r0 (by rw [g7.r2]; exact hS) (by rw [g7.r2]; exact hK) (by omega)
    $$ Hc [] [Hs] HW
  · rw [← hz7]; sl_simp; rw [g6.r9]; iexact Hpe
  · rw [g7.r2]; iexact Hs
  iintro %z8 %hc8 Hs HW
  have g8 : jd_E y z8 S pe := g7.clob hc8
  sl_ret hz7
  have kp8 : jd_Kp z z8 [1, 8, 24, 25, 26, 27] :=
    jd_Kp.trans kp6' (jd_Kp.trans ((by jd_kp hz7 : jd_Kp z6 z7 [1]).mono (by simp)) (jd_Kp.clob hc8))
  have k8 : ∀ r ∈ [19, 20, 21], z8 r = z r := by
    intro r hr; simp at hr; exact kp8 r (by rcases hr with rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl <;> decide)
  sl_step Hc with Hfbp
  all_goals try (rw [k8 21 (by simp), h21])
  all_goals try bv_omega
  sl_step Hc with Hcp
  all_goals try (simp [k8 21 (by simp), h21])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs z9 hz9
  ihave ⟨%b', Hf0, Hfcl⟩ := rtWorld_fb hpc $$ Ho HW
  ihave ⟨#Hb0, -⟩ := bytesQ_read _ pc fi.codeP (by unfold Sep.FnCode.len at hpc; omega) $$ Hcode
  have e10 : z9 10 = fi.codeP := by subst hz9; sl_simp
  have e11 : z9 11 = fi.fbP := by subst hz9; sl_simp
  have e12 : z9 12 = BitVec.ofNat 64 pc := by subst hz9; sl_simp; rw [k8 20 (by simp), h20]
  let i : JIn := { fc := fi.fc, consts := [], tgts := [], fb := List.replicate pc 0 ++ [b'], ics := 0 }
  have SS := strategy_spec (x := z9) (f := f6) (Φ := Φ) (dq1 := .discard) (dq2 := .own 1)
    (o := fi.fc.code.getD pc 0) (b := b') (i := i)
    (by subst hz9; sl_simp; exact g8.r0) e12 rfl (by simp [fbAt, i])
  rw [e10, e11] at SS
  iapply SS $$ Hc Hb0 Hf0
  iintro - Hf0 %z10 %⟨hc10, hst⟩
  ihave HW := Hfcl $$ Hf0
  have g10 : jd_E y z10 S pe := by
    have g9 : jd_E y z9 S pe := by subst hz9; jd_jce g8
    exact g9.clob hc10
  sl_ret hz9
  have hsl := jd_strategy_le i pc
  obtain ⟨o1, o2, o3⟩ := jd_stNames_ok (strategy i pc) (by omega)
  ihave ⟨#Hp, #Hn⟩ := jd_ro_tbl (pr := pr) jd_stNames 10816 jd_stNames_img (by decide) (strategy i pc)
    (by simp [jd_stNames]; omega) ⟨o1, o2, o3⟩ $$ HC
  sl_step Hc with H8
  all_goals try (rw [g10.r2])
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hp
  all_goals try (rw [hst])
  all_goals try (rw [jd_shl3 hsl])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z11 hz11
  have g11 : jd_E y z11 S pe := by subst hz11; jd_jce g10
  ihave HM := roImg_str (pm := pr) 5696 jd_arF jd_arF_img (by decide) $$ HR
  have hnz : ∀ j ≤ 5, jd_stNames.getD j 0 ≠ 0 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨m1, hm1, hf1⟩ := jd_arF_fmt (z11 12) (z11 13) (z11 14) (z11 15) (z11 16) (z11 17) pr
    (jd_roStr (jd_stNames.getD (strategy i pc) 0 - &_etext#64).toNat)
    (by rw [← hz11]; sl_simp; exact hnz _ hsl) hpr (nz_takeWhile _)
  iapply jd_err_fprintf (x := z11) (K := K) (pr := pr) (fs := jd_arF)
    (ss := [⟨z11 12, .discard, pr, jd_roStr (jd_stNames.getD (strategy i pc) 0 - &_etext#64).toNat⟩]) g11.r0
    (by rw [g11.r2]; exact hS) (by rw [g11.r2]; exact hK) hK1 hpr hpr
    (by decide +kernel) (by decide +kernel) hf1 (by have := jd_stNames_len _ (show strategy i pc < 6 by omega); omega)
    $$ Hc HC [] [Hs] HW [HM] []
  · rw [← hz11]; sl_simp; rw [g10.r9]; iexact Hpe
  · rw [g11.r2, ← g7.r2]; iexact Hs
  · rw [← hz11]; sl_simp
    rw [show (0x40019640#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 5696 by decide]; iexact HM
  · simp only [strsAt]
    rw [← hz11]; sl_simp
    isplitl []; · iexact Hn
    iempintro
  iintro %z12 %f12 %⟨hc12, hg12⟩ Hs HW
  have g12 : jd_E y z12 S pe := g11.clob hc12
  sl_ret hz11
  have q12 : jd_Kp z z12 [1, 8, 24, 25, 26, 27] := by
    refine jd_Kp.trans kp8 (jd_Kp.trans ((by jd_kp hz9 : jd_Kp z8 z9 [1]).mono (by simp))
      (jd_Kp.trans (jd_Kp.clob hc10) (jd_Kp.trans ((by jd_kp hz11 : jd_Kp z10 z11 [1]).mono (by simp))
      (jd_Kp.clob hc12))))
  iapply K $$ %z12 %f12 %⟨g12, q12, jd_fT hg6 hg12⟩ H0 H8 H24 [Hs] HW
  rw [← g11.r2]; iexact Hs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x27c`: one iteration (code word `k`). -/
theorem jd_step {y z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {S pe mem : Addr} {C : List W}
    {K e k : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : rvW ≤ K) (hpr : pr.r = true)
    (hC : C.length < 2 ^ 28) (he : e ≤ C.length) (hm : mem.toNat % 4 = 0)
    (hk : k < e) (g : jd_E y z S pe) (h8 : z 8 = BitVec.ofNat 64 k)
    (h24 : z 24 = mem + BitVec.ofNat 64 (4 * k)) (h18 : z 18 = BitVec.ofNat 64 e) (h27 : z 27 = 0x40019000#64) :
      ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ codeRd mem C -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        (∀ z' f', ⌜jd_E y z' S pe ∧ jd_Kp z z' [1, 8, 24] ∧ z' 8 = BitVec.ofNat 64 (k + 1) ∧
            z' 24 = mem + BitVec.ofNat 64 (4 * (k + 1)) ∧ FAgS f f'⌝ -∗
          slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
          WP (AExpr.run ⟨if k + 1 < e then &compile_pass+0x250#64 else &compile_pass+0x290#64, z', f'⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&compile_pass+0x250#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #Hpe #HCd Hs HW K
  have z0 := g.r0
  ihave #Hw : ptsN (mem + BitVec.ofNat 64 (4 * k)) .discard (Perm.ofProt 5#64) 4 (C.getD k 0) $$ [HCd]
  · unfold codeRd; iapply HCd; ipureintro; omega
  sl_step Hc with Hw
  all_goals try (rw [h24])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : jd_E y z1 S pe := by subst hz1; jd_jce g
  have e1 : z1 10 = pe := by rw [← hz1, ← g.r9]; sl_simp
  ihave HM := roImg_str (pm := pr) 5640 jd_inF jd_inF_img (by decide) $$ [HC]
  · iapply rtCtx_ro; iexact HC
  obtain ⟨m1, hm1, hf1⟩ := jd_inF_fmt (z1 12) (z1 13) (z1 14) (z1 15) (z1 16) (z1 17)
  iapply jd_err_fprintf (x := z1) (K := K) (pr := pr) (fs := jd_inF) (ss := []) g1.r0
    (by rw [g1.r2]; exact hS) (by rw [g1.r2]; exact hK) (by unfold rvW at hK1; omega) hpr hpr
    (by decide +kernel) (by decide +kernel) hf1 (by omega) $$ Hc HC [] [Hs] HW [HM] []
  · rw [e1]; iexact Hpe
  · rw [g1.r2]; iexact Hs
  · rw [← hz1]; sl_simp; rw [h27]
    rw [show (0x40019000#64 : BitVec 64) + 1544#64 = 1073845768#64 by decide]; iexact HM
  · simp only [strsAt]; iempintro
  iintro %z2 %f2 %⟨hc2, hg2⟩ Hs HW
  have g2 : jd_E y z2 S pe := g1.clob hc2
  sl_ret hz1
  have kp2 : jd_Kp z z2 [1] := jd_Kp.trans (by jd_kp hz1) (jd_Kp.clob hc2)
  have q2 : ∀ r ∈ [8, 18, 24], z2 r = z r := by
    intro r hr; simp at hr; exact kp2 r (by rcases hr with rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl <;> decide)
  sl_step Hc with Hw
  all_goals try (rw [q2 24 (by simp), h24])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z3 hz3
  have g3 : jd_E y z3 S pe := by subst hz3; jd_jce g2
  iapply jd_err_rv (x := z3) (K := K) (pr := pr) g3.r0 g3.r3 (by rw [g3.r2]; exact hS)
    (by rw [g3.r2]; exact hK) hK1 hpr $$ HC [] [Hs] HW
  · rw [← hz3]; sl_simp; rw [g2.r9]; iexact Hpe
  · rw [g3.r2, g1.r2]; iexact Hs
  iintro %z4 %f4 %⟨hc4, hg4⟩ Hs HW
  have g4 : jd_E y z4 S pe := g3.clob hc4
  sl_ret hz3
  have kp4 : jd_Kp z z4 [1] := jd_Kp.trans kp2 (jd_Kp.trans (by jd_kp hz3) (jd_Kp.clob hc4))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z5 hz5
  have g5 : jd_E y z5 S pe := by subst hz5; jd_jce g4
  iapply jd_err_fputc (x := z5) (K := K) g5.r0 (by rw [g5.r2]; exact hS)
    (by rw [g5.r2]; exact hK) (by unfold rvW at hK1; omega) $$ Hc [] [Hs] HW
  · rw [← hz5]; sl_simp; rw [g4.r9]; iexact Hpe
  · rw [g5.r2, g3.r2]; iexact Hs
  iintro %z6 %hc6 Hs HW
  have g6 : jd_E y z6 S pe := g5.clob hc6
  sl_ret hz5
  have kp6 : jd_Kp z z6 [1] := jd_Kp.trans kp4 (jd_Kp.trans (by jd_kp hz5) (jd_Kp.clob hc6))
  have q6 : ∀ r ∈ [8, 18, 24], z6 r = z r := by
    intro r hr; simp at hr; exact kp6 r (by rcases hr with rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl <;> decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [q6 8 (by simp), q6 18 (by simp), h8, h18, jd_inc_bv (by omega), slt_ofNat64 (by omega) (by omega)]
  sl_regs z7 hz7
  simp only [decide_eq_true_eq]
  have p1 : jd_Kp z z7 [1, 8, 24] := jd_Kp.trans (kp6.mono (by simp)) (by jd_kp hz7)
  have p2 : z7 8 = BitVec.ofNat 64 (k + 1) := by
    rw [← hz7]; sl_simp; apply BitVec.eq_of_toNat_eq; simp
  have p3 : z7 24 = mem + BitVec.ofNat 64 (4 * (k + 1)) := by
    rw [← hz7]; sl_simp; rw [q6 24 (by simp), h24]; bv_omega
  iapply K $$ %_ %_ %⟨by subst hz7; jd_jce g6, p1, p2, p3, jd_fT hg2 hg4⟩ [Hs] [HW]
  · rw [g5.r2]; iexact Hs
  · iexact HW

set_option maxRecDepth 20000 in
/-- `+0x27c`: the code words `k`, …, `e - 1`. -/
theorem jd_inner {y : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {S pe mem : Addr} {C : List W} {K e : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : rvW ≤ K) (hpr : pr.r = true)
    (hC : C.length < 2 ^ 28) (he : e ≤ C.length) (hm : mem.toNat % 4 = 0) :
    ∀ (n k : Nat) (z f : Nat → BitVec 64), k + n + 1 = e → jd_E y z S pe → z 8 = BitVec.ofNat 64 k →
      z 24 = mem + BitVec.ofNat 64 (4 * k) → z 18 = BitVec.ofNat 64 e → z 27 = 0x40019000#64 →
      ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ codeRd mem C -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        (∀ z' f', ⌜jd_E y z' S pe ∧ jd_Kp z z' [1, 8, 24] ∧ z' 8 = BitVec.ofNat 64 e ∧ FAgS f f'⌝ -∗
          slots (S - BitVec.ofNat 64 (8 * K)) K -∗
          rtWorld -∗ WP (AExpr.run ⟨&compile_pass+0x290#64, z', f'⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&compile_pass+0x250#64, z, f⟩) {{ Φ }} := by
  intro n
  induction n with
  | zero =>
    intro k z f hk g h8 h24 h18 h27
    iintro #Hc #HC #Hpe #HCd Hs HW K
    iapply (jd_step hS hK hK1 hpr hC he hm (by omega) g h8 h24 h18 h27) $$ Hc HC Hpe HCd Hs HW
    iintro %z' %f' %⟨g', kp', e8, -, hf'⟩ Hs HW
    rw [if_neg (by omega)]
    iapply K $$ %_ %_ %⟨g', kp', by rw [e8, show k + 1 = e by omega], hf'⟩ Hs HW
  | succ n ih =>
    intro k z f hk g h8 h24 h18 h27
    iintro #Hc #HC #Hpe #HCd Hs HW K
    iapply (jd_step hS hK hK1 hpr hC he hm (by omega) g h8 h24 h18 h27) $$ Hc HC Hpe HCd Hs HW
    iintro %z' %f' %⟨g', kp', e8, e24, hf'⟩ Hs HW
    rw [if_pos (by omega)]
    have kq : ∀ r, r ∉ callerSaved → r ∉ [1, 8, 24] → z' r = z r := kp'
    iapply (ih (k + 1) z' f' (by omega) g' e8 e24 (by rw [kq 18 (by decide) (by decide), h18])
      (by rw [kq 27 (by decide) (by decide), h27])) $$ Hc HC Hpe HCd Hs HW
    iintro %z'' %f'' %⟨g'', kp'', e8', hf''⟩ Hs HW
    iapply K $$ %_ %_ %⟨g'', jd_Kp.trans kp' kp'', e8', jd_fT hf' hf''⟩ Hs HW

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x3d8`: the line's newline, `a5 = fn->len` and `s0 = s2`. -/
theorem jd_nl {y z f : Nat → BitVec 64} {Φ : Byte → IP} {fi : FnInfo} {S pe fp : Addr} {K : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 18 ≤ K) (g : jd_E y z S pe) (h21 : z 21 = fp) :
    ⊢ textCode -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt fp (.fn fi) -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ z', ⌜jd_E y z' S pe ∧ jd_Kp z z' [1, 8] ∧ z' 15 = BitVec.ofNat 64 fi.fc.len ∧ z' 8 = z 18⌝ -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run ⟨&compile_pass+0x3c0#64, z', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&compile_pass+0x3ac#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #Hpe #Ho Hs HW K
  have z0 : z 0 = 0 := g.r0
  ihave #Hfn := jd_objAt_fnRo $$ Ho
  ihave %hb := jd_fnRo_bnd $$ Hfn
  unfold fnRo
  icases Hfn with ⟨%hwf, -, -, -, -, #Hlen, -, -, -, -, -, -, -, -, -, -⟩
  ihave %hal := objAt_al $$ Ho
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : jd_E y z1 S pe := by subst hz1; jd_jce g
  iapply jd_err_fputc (x := z1) (K := K) g1.r0 (by rw [g1.r2]; exact hS) (by rw [g1.r2]; exact hK) hK1
    $$ Hc [] [Hs] HW
  · rw [← hz1]; sl_simp; rw [g.r9]; iexact Hpe
  · rw [g1.r2]; iexact Hs
  iintro %z2 %hc2 Hs HW
  have g2 : jd_E y z2 S pe := g1.clob hc2
  sl_ret hz1
  have kp2 : jd_Kp z z2 [1] := jd_Kp.trans (by jd_kp hz1) (jd_Kp.clob hc2)
  sl_step Hc with Hlen
  all_goals try (rw [kp2 21 (by decide) (by decide), h21])
  all_goals try bv_omega
  sl_step Hc
  sl_regs z3 hz3
  have e15 : z3 15 = BitVec.ofNat 64 fi.fc.len := by subst hz3; sl_simp; exact sext_ofNat (by omega)
  have e8 : z3 8 = z 18 := by subst hz3; sl_simp; exact kp2 18 (by decide) (by decide)
  have kp : jd_Kp z z3 [1, 8] := jd_Kp.trans (kp2.mono (by simp)) (by jd_kp hz3)
  iapply K $$ %z3 %⟨by subst hz3; jd_jce g2, kp, e15, e8⟩ [Hs] HW
  rw [← g1.r2]; iexact Hs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x2c0` for `pc < fn->len`: the line of the bytecode instruction at `pc`, up to `+0x3ec`. -/
theorem jd_line {y z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo} {S pe fp : Addr}
    {K pc nj : Nat} {w0 : BitVec 64}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diW nj ≤ K) (hpr : pr.r = true)
    (hpc : pc < fi.fc.len) (hd : 0 ≤ fi.fc.depthAt pc) (g : jd_E y z S pe) (h21 : z 21 = fp)
    (h19 : z 19 = BitVec.ofNat 64 pc) (h20 : z 20 = BitVec.ofNat 64 pc)
    (h15 : z 15 = BitVec.ofNat 64 fi.fc.len) (h23 : z 23 = 0x40018218#64) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt fp (.fn fi) -∗
      ptsN S (.own 1) rwPerm 8 w0 -∗ ptsN (S + 8#64) (.own 1) rwPerm 8 0x4001a950#64 -∗
      ptsN (S + 24#64) (.own 1) rwPerm 8 0x40019618#64 -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ z' f' w', ⌜jd_E y z' S pe ∧ jd_Kp z z' [1, 8, 24, 25, 26, 27] ∧
          z' 15 = BitVec.ofNat 64 fi.fc.len ∧ z' 8 = z 18 ∧ FAgS f f'⌝ -∗
        ptsN S (.own 1) rwPerm 8 w' -∗ ptsN (S + 8#64) (.own 1) rwPerm 8 0x4001a950#64 -∗
        ptsN (S + 24#64) (.own 1) rwPerm 8 0x40019618#64 -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run ⟨&compile_pass+0x3c0#64, z', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&compile_pass+0x294#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #H1 #Hpe #Ho H0 H8 H24 Hs HW HG HJ K
  have z0 : z 0 = 0 := g.r0
  ihave #Hfn := jd_objAt_fnRo $$ Ho
  ihave %hb := jd_fnRo_bnd $$ Hfn
  unfold fnRo
  icases Hfn with ⟨%hwf, -, -, -, #Hcp, -, -, -, -, -, -, #Hcode, -, -, -, -⟩
  ihave %hal := objAt_al $$ Ho
  ihave #HR := rtCtx_ro $$ HC
  have hdK : 218 ≤ K := by have := tsW_ge nj; unfold diW at hKd; omega
  sl_step Hc
  sl_cases hb0
  · exfalso; rw [h15, h20] at hb0
    have := congrArg BitVec.toNat hb0; simp at this; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : jd_E y z1 S pe := by subst hz1; jd_jce g
  ihave HB := roImg_bytes (pm := pr) 5664 _ jd_semi_img (by decide) $$ HR
  iapply jd_err_fwrite (x := z1) (K := K) (bs := sb "  ;") g1.r0 (by rw [g1.r2]; exact hS)
    (by rw [g1.r2]; exact hK) (by omega) (by rw [← hz1]; sl_simp; decide) hpr $$ Hc [] [Hs] HW [HB]
  · rw [← hz1]; sl_simp; rw [g.r9]; iexact Hpe
  · rw [g1.r2]; iexact Hs
  · rw [← hz1]; sl_simp
    rw [show (0x40019620#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 5664 by decide]; iexact HB
  iintro %z2 %hc2 Hs HW
  have g2 : jd_E y z2 S pe := g1.clob hc2
  sl_ret hz1
  have kp2 : jd_Kp z z2 [1] := jd_Kp.trans (by jd_kp hz1) (jd_Kp.clob hc2)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z3 hz3
  have g3 : jd_E y z3 S pe := by subst hz3; jd_jce g2
  iapply jd_err_di (x := z3) (K := K) (fi := fi) (pc := pc) (nj := nj) g3.r0 g3.r3 (by rw [g3.r2]; exact hS)
    (by rw [g3.r2]; exact hK) hKd hpr (by rw [← hz3]; sl_simp; rw [kp2 21 (by decide) (by decide), h21])
    (by rw [← hz3]; sl_simp; rw [kp2 20 (by decide) (by decide), h20]) hd $$ HC H1 [] Ho [Hs] HW HG HJ
  · rw [← hz3]; sl_simp; rw [g2.r9]; iexact Hpe
  · rw [g3.r2, ← g1.r2]; iexact Hs
  iintro %z4 %f4 %⟨hc4, hg4⟩ Hs HW HG HJ
  have g4 : jd_E y z4 S pe := g3.clob hc4
  have := g4.r0
  sl_ret hz3
  have kp4 : jd_Kp z z4 [1] := jd_Kp.trans kp2 (jd_Kp.trans (by jd_kp hz3) (jd_Kp.clob hc4))
  have q4 : ∀ r ∈ [8, 18, 19, 20, 21, 23], z4 r = z r := by
    intro r hr; simp at hr; exact kp4 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  ihave ⟨#Hb0, -⟩ := bytesQ_read _ pc fi.codeP (by unfold Sep.FnCode.len at hpc; omega) $$ Hcode
  sl_step Hc with Hcp
  all_goals try (rw [q4 21 (by simp), h21])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb0
  all_goals try (simp [q4 19 (by simp), h19])
  sl_step Hc
  sl_regs z5 hz5
  have g5 : jd_E y z5 S pe := by subst hz5; jd_jce g4
  have k5 : jd_Kp z z5 [1] := jd_Kp.trans kp4 (by jd_kp hz5)
  sl_cases hb1
  · iapply jd_nl (fi := fi) (f := f4) hS hK (by omega) g5 (by rw [k5 21 (by decide) (by decide), h21])
      $$ Hc Hpe Ho [Hs] HW
    · rw [← g3.r2]; iexact Hs
    iintro %z6 %⟨g6, kp6, e15, e8⟩ Hs HW
    iapply K $$ %z6 %f4 %w0 %⟨g6, jd_Kp.trans (k5.mono (by simp)) (kp6.mono (by simp)), e15,
      by rw [e8, k5 18 (by decide) (by decide)], hg4⟩ H0 H8 H24 Hs HW HG HJ
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H0
  all_goals try (rw [g5.r2])
  sl_step Hc
  sl_regs z6 hz6
  have g6 : jd_E y z6 S pe := by subst hz6; jd_jce g5
  have k6 : jd_Kp z z6 [1] := jd_Kp.trans k5 (by jd_kp hz6)
  sl_cases hb2
  · iapply jd_nl (fi := fi) (f := f4) hS hK (by omega) g6 (by rw [k6 21 (by decide) (by decide), h21])
      $$ Hc Hpe Ho [Hs] HW
    · rw [← g3.r2]; iexact Hs
    iintro %z7 %⟨g7, kp7, e15, e8⟩ Hs HW
    iapply K $$ %z7 %f4 %_ %⟨g7, jd_Kp.trans (k6.mono (by simp)) (kp7.mono (by simp)), e15,
      by rw [e8, k6 18 (by decide) (by decide)], hg4⟩ H0 H8 H24 Hs HW HG HJ
  iapply jd_fbk (pr := pr) (fi := fi) (f := f4) hS hK (by omega) hpr hpc g6
    (by rw [k6 21 (by decide) (by decide), h21]) (by rw [k6 19 (by decide) (by decide), h19])
    (by rw [k6 20 (by decide) (by decide), h20]) (by rw [k6 23 (by decide) (by decide), h23])
    $$ Hc HC Hpe Ho H0 H8 H24 [Hs] HW
  · rw [← g3.r2]; iexact Hs
  iintro %z7 %f7 %⟨g7, kp7, hg7⟩ H0 H8 H24 Hs HW
  iapply jd_nl (fi := fi) (f := f7) hS hK (by omega) g7 (by rw [kp7 21 (by decide) (by decide),
    k6 21 (by decide) (by decide), h21]) $$ Hc Hpe Ho Hs HW
  iintro %z8 %⟨g8, kp8, e15, e8⟩ Hs HW
  iapply K $$ %z8 %f7 %_ %⟨g8, jd_Kp.trans (k6.mono (by simp)) (jd_Kp.trans kp7 (kp8.mono (by simp))), e15,
    by rw [e8, kp7 18 (by decide) (by decide), k6 18 (by decide) (by decide)], jd_fT hg4 hg7⟩
    H0 H8 H24 Hs HW HG HJ

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x268` to `+0x2c0`: the generated code `C[k..e)` of a bytecode instruction (or of the end). -/
theorem jd_mid {y z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo} {S pe fp mem : Addr}
    {C : List W} {K k e : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : rvW ≤ K) (hpr : pr.r = true)
    (hC : C.length < 2 ^ 28) (hm : mem.toNat % 4 = 0) (hk : k ≤ C.length) (he : e ≤ C.length)
    (g : jd_E y z S pe) (h21 : z 21 = fp) (h8 : z 8 = BitVec.ofNat 64 k) (h18 : z 18 = BitVec.ofNat 64 e)
    (h15 : z 15 = BitVec.ofNat 64 fi.fc.len) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt fp (.fn fi) -∗
      codeRd mem C -∗ ptsN (S + 16#64) (.own 1) rwPerm 8 mem -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗
      rtWorld -∗
      (∀ z' f', ⌜jd_E y z' S pe ∧ jd_Kp z z' [1, 8, 24, 27] ∧ z' 15 = BitVec.ofNat 64 fi.fc.len ∧
          z' 8 = BitVec.ofNat 64 (max k e) ∧ FAgS f f'⌝ -∗
        ptsN (S + 16#64) (.own 1) rwPerm 8 mem -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run ⟨&compile_pass+0x294#64, z', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&compile_pass+0x23c#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #Hpe #Ho #HCd H16 Hs HW K
  have z0 : z 0 = 0 := g.r0
  ihave #Hfn := jd_objAt_fnRo $$ Ho
  ihave %hb := jd_fnRo_bnd $$ Hfn
  unfold fnRo
  icases Hfn with ⟨%hwf, -, -, -, -, #Hlen, -, -, -, -, -, -, -, -, -, -⟩
  ihave %hal := objAt_al $$ Ho
  sl_step Hc
  sl_cases hb0
  · rw [h8, h18, slt_ofNat64 (by omega) (by omega)] at hb0
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hb0
    iapply K $$ %z %f %⟨g, fun _ _ _ => rfl, h15, by rw [h8, Nat.max_eq_left hb0], jd_fR⟩ H16 Hs HW
  rw [h8, h18, slt_ofNat64 (by omega) (by omega)] at hb0
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hb0
  sl_step Hc with H16
  all_goals try (rw [g.r2])
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : jd_E y z1 S pe := by subst hz1; jd_jce g
  iapply (jd_inner (y := y) (Φ := Φ) (pr := pr) hS hK hK1 hpr hC he hm (e - k - 1) k z1 f (by omega) g1
    (by rw [← hz1]; sl_simp; rw [h8]) (by
      rw [← hz1]; sl_simp; rw [h8]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [← hz1]; sl_simp; rw [h18]) (by rw [← hz1]; sl_simp)) $$ Hc HC Hpe HCd Hs HW
  iintro %z2 %f2 %⟨g2, kp2, e8, hf2⟩ Hs HW
  have kp2' : jd_Kp z z2 [1, 8, 24, 27] := jd_Kp.trans (by jd_kp hz1) (kp2.mono (by simp))
  sl_step Hc with Hlen
  all_goals try (rw [kp2' 21 (by decide) (by decide), h21])
  all_goals try bv_omega
  sl_regs z3 hz3
  have k3 : jd_Kp z z3 [1, 8, 24, 27] := jd_Kp.trans kp2' (by jd_kp hz3)
  iapply K $$ %z3 %f2 %⟨by subst hz3; jd_jce g2, k3, by subst hz3; sl_simp; exact sext_ofNat (by omega),
    by subst hz3; sl_simp; rw [e8, Nat.max_eq_right (by omega)], hf2⟩ H16 Hs HW

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x3ec` for `pc < fn->len`: `pc++`, back to `+0x250`. -/
theorem jd_inc {y z f : Nat → BitVec 64} {Φ : Byte → IP} {S pe : Addr} {pc len : Nat}
    (hpc : pc < len) (hl : len ≤ 65535) (g : jd_E y z S pe)
    (h19 : z 19 = BitVec.ofNat 64 pc) (h15 : z 15 = BitVec.ofNat 64 len) :
    ⊢ textCode -∗
      (∀ z', ⌜jd_E y z' S pe ∧ jd_Kp z z' [19, 20] ∧ z' 15 = BitVec.ofNat 64 len ∧
          z' 19 = BitVec.ofNat 64 (pc + 1) ∧ z' 20 = BitVec.ofNat 64 (pc + 1)⌝ -∗
        WP (AExpr.run ⟨&compile_pass+0x224#64, z', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&compile_pass+0x3c0#64, z, f⟩) {{ Φ }} := by
  iintro #Hc K
  have z0 : z 0 = 0 := g.r0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [h15, h19, jd_inc_bv (by omega), slt_ofNat64 (by omega) (by omega), if_pos (by simp; omega)]
  sl_regs z1 hz1
  iapply K $$ %z1 %⟨by subst hz1; jd_jce g, by jd_kp hz1, by rw [← hz1]; sl_simp; rw [h15],
    by rw [← hz1]; sl_simp; apply BitVec.eq_of_toNat_eq; simp, by rw [← hz1]; sl_simp⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x250`: the rest of the listing from the bytecode position `pc`. -/
theorem jd_loop {y : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo} {S pe fp mem pmA : Addr}
    {C : List W} {P : List Int} {K nj : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diW nj ≤ K) (hpr : pr.r = true)
    (hC : C.length < 2 ^ 28) (hm : mem.toNat % 4 = 0) (hP : P.length = fi.fc.len)
    (hPv : ∀ (t : Nat) (v : Int), P[t]? = some v → 0 ≤ v → v ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) (hpm : pmA.toNat % 4 = 0) :
    ∀ (n pc k : Nat) (z f : Nat → BitVec 64) (w0 : BitVec 64), pc + n = fi.fc.len → k ≤ C.length →
      jd_E y z S pe → z 21 = fp → z 19 = BitVec.ofNat 64 pc → z 20 = BitVec.ofNat 64 pc →
      z 15 = BitVec.ofNat 64 fi.fc.len → z 8 = BitVec.ofNat 64 k → z 23 = 0x40018218#64 →
      ⊢ textCode -∗ □ rtCtx pr -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt fp (.fn fi) -∗
        codeRd mem C -∗ ptsN S (.own 1) rwPerm 8 w0 -∗ ptsN (S + 8#64) (.own 1) rwPerm 8 0x4001a950#64 -∗
        ptsN (S + 16#64) (.own 1) rwPerm 8 mem -∗ ptsN (S + 24#64) (.own 1) rwPerm 8 0x40019618#64 -∗
        ptsN (S + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗
        ptsN (S + 56#64) (.own 1) rwPerm 8 pmA -∗
        bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        (∀ z' f' w', ⌜jd_E y z' S pe ∧ jd_Kp z z' [1, 8, 18, 19, 20, 24, 25, 26, 27] ∧ FAgS f f'⌝ -∗
          ptsN S (.own 1) rwPerm 8 w' -∗ ptsN (S + 8#64) (.own 1) rwPerm 8 0x4001a950#64 -∗
          ptsN (S + 16#64) (.own 1) rwPerm 8 mem -∗ ptsN (S + 24#64) (.own 1) rwPerm 8 0x40019618#64 -∗
          ptsN (S + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗
          ptsN (S + 56#64) (.own 1) rwPerm 8 pmA -∗
          bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
          slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
          WP (AExpr.run ⟨&compile_pass+0x3cc#64, z', f'⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&compile_pass+0x224#64, z, f⟩) {{ Φ }} := by
  have hKr : rvW ≤ K := by have := tsW_ge nj; unfold diW at hKd; unfold rvW; omega
  intro n
  induction n with
  | zero =>
    intro pc k z f w0 hn hk g h21 h19 h20 h15 h8 h23
    iintro #Hc #HC #H1 #Hpe #Ho #HCd H0 H8 H16 H24 H48 H56 HPb Hs HW HG HJ K
    have z0 : z 0 = 0 := g.r0
    ihave #Hfn := jd_objAt_fnRo $$ Ho
    ihave %hb := jd_fnRo_bnd $$ Hfn
    sl_step Hc
    sl_cases hb0
    rotate_left
    · exfalso; rw [h20, h15, slt_ofNat64 (by omega) (by omega)] at hb0; simp at hb0; omega
    sl_step Hc with H48
    all_goals try (rw [g.r2])
    sl_step Hc
    sl_regs z1 hz1
    have g1 : jd_E y z1 S pe := by subst hz1; jd_jce g
    iapply jd_mid (fi := fi) (k := k) (e := C.length) hS hK hKr hpr hC hm hk (by omega) g1
      (by rw [← hz1]; sl_simp; rw [h21]) (by rw [← hz1]; sl_simp; rw [h8])
      (by rw [← hz1]; sl_simp; exact sext_ofNat (by omega)) (by rw [← hz1]; sl_simp; rw [h15])
      $$ Hc HC Hpe Ho HCd H16 Hs HW
    iintro %z2 %f2 %⟨g2, kp2, e15, -, hf2⟩ H16 Hs HW
    have e20 : z2 20 = BitVec.ofNat 64 fi.fc.len := by
      rw [kp2 20 (by decide) (by decide), ← hz1]; sl_simp; rw [h20, ← hn]; rfl
    have := g2.r0
    sl_step Hc
    sl_cases hb1
    · iapply K $$ %z2 %f2 %w0 %⟨g2, jd_Kp.trans (by jd_kp hz1) (kp2.mono (by simp)), hf2⟩
        H0 H8 H16 H24 H48 H56 HPb Hs HW HG HJ
    · exfalso; exact hb1 (by rw [e15, e20])
  | succ n ih =>
    intro pc k z f w0 hn hk g h21 h19 h20 h15 h8 h23
    iintro #Hc #HC #H1 #Hpe #Ho #HCd H0 H8 H16 H24 H48 H56 HPb Hs HW HG HJ K
    have z0 : z 0 = 0 := g.r0
    ihave #Hfn := jd_objAt_fnRo $$ Ho
    ihave %hb := jd_fnRo_bnd $$ Hfn
    have hkP : pc < P.length := by omega
    have hvk : -2 ^ 31 ≤ P[pc]?.getD (-1) ∧ P[pc]?.getD (-1) < 2 ^ 28 := by
      simp [hkP]; exact hP1 _ (List.getElem_mem hkP)
    sl_step Hc
    sl_cases hb0
    · exfalso; rw [h20, h15, slt_ofNat64 (by omega) (by omega)] at hb0; simp at hb0; omega
    ihave ⟨Hw, Hpb⟩ := jd_code_rd0 (P.map (BitVec.ofInt 32)) pmA pc (BitVec.ofInt 32 (P[pc]?.getD (-1)))
      (by simp [hkP]) $$ HPb
    sl_step Hc with H56
    all_goals try (rw [g.r2])
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hw
    all_goals try (simp [h19, jd_shl2 (show pc < 2 ^ 60 by omega)])
    all_goals try bv_omega
    rw [jd_sext_ofInt (by omega) (by omega)]
    ihave HPb := Hpb $$ Hw
    sl_step Hc
    sl_regs z1 hz1
    have g1 : jd_E y z1 S pe := by subst hz1; jd_jce g
    have k1 : jd_Kp z z1 [1, 8, 18, 19, 20, 24, 25, 26, 27] := by jd_kp hz1
    have q1 : ∀ r ∈ [8, 15, 19, 20, 21, 23], z1 r = z r := by
      intro r hr; simp at hr; rw [← hz1]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> sl_simp
    sl_cases hb1
    · iapply jd_inc (pc := pc) (len := fi.fc.len) (by omega) hb.2 g1 (by rw [q1 19 (by simp), h19])
        (by rw [q1 15 (by simp), h15]) $$ Hc
      iintro %z2 %⟨g2, kp2, e15, e19, e20⟩
      have k12 : jd_Kp z z2 [1, 8, 18, 19, 20, 24, 25, 26, 27] := jd_Kp.trans k1 (kp2.mono (by simp))
      iapply ih (pc + 1) k z2 f w0 (by omega) hk g2 (by rw [k12 21 (by decide) (by decide), h21])
        e19 e20 e15 (by rw [kp2 8 (by decide) (by decide), q1 8 (by simp), h8])
        (by rw [k12 23 (by decide) (by decide), h23])
        $$ Hc HC H1 Hpe Ho HCd H0 H8 H16 H24 H48 H56 HPb Hs HW HG HJ
      iintro %z3 %f3 %w3 %⟨g3, kp3, hf3⟩ H0 H8 H16 H24 H48 H56 HPb Hs HW HG HJ
      iapply K $$ %z3 %f3 %w3 %⟨g3, jd_Kp.trans k12 kp3, hf3⟩ H0 H8 H16 H24 H48 H56 HPb Hs HW HG HJ
    have hv0 : 0 ≤ P[pc]?.getD (-1) := by
      exact Int.not_lt.1 (fun h => hb1 ((jd_slt_ofInt0 hvk.1 (by omega)).2 h))
    obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le hv0
    have hPe := hPv pc (P[pc]?.getD (-1)) (by simp [hkP]) hv0
    rw [he] at hPe
    have h18 : z1 18 = BitVec.ofNat 64 e := by rw [← hz1]; sl_simp; rw [he]; simp
    iapply jd_mid (fi := fi) (k := k) (e := e) hS hK hKr hpr hC hm hk (by omega) g1
      (by rw [q1 21 (by simp), h21]) (by rw [q1 8 (by simp), h8]) h18 (by rw [q1 15 (by simp), h15])
      $$ Hc HC Hpe Ho HCd H16 Hs HW
    iintro %z2 %f2 %⟨g2, kp2, e15, -, hf2⟩ H16 Hs HW
    have k2 : jd_Kp z z2 [1, 8, 18, 19, 20, 24, 25, 26, 27] := jd_Kp.trans k1 (kp2.mono (by simp))
    iapply jd_line (pc := pc) (nj := nj) (w0 := w0) hS hK hKd hpr (by omega) (by rw [he] at *; exact hPe.2) g2
      (by rw [k2 21 (by decide) (by decide), h21]) (by rw [kp2 19 (by decide) (by decide), q1 19 (by simp), h19])
      (by rw [kp2 20 (by decide) (by decide), q1 20 (by simp), h20]) e15
      (by rw [k2 23 (by decide) (by decide), h23]) $$ Hc HC H1 Hpe Ho H0 H8 H24 Hs HW HG HJ
    iintro %z3 %f3 %w3 %⟨g3, kp3, e15', e8, hf3⟩ H0 H8 H24 Hs HW HG HJ
    have k3 : jd_Kp z z3 [1, 8, 18, 19, 20, 24, 25, 26, 27] := jd_Kp.trans k2 (kp3.mono (by simp))
    iapply jd_inc (pc := pc) (len := fi.fc.len) (by omega) hb.2 g3
      (by rw [kp3 19 (by decide) (by decide), kp2 19 (by decide) (by decide), q1 19 (by simp), h19]) e15' $$ Hc
    iintro %z4 %⟨g4, kp4, e15'', e19, e20⟩
    have k4 : jd_Kp z z4 [1, 8, 18, 19, 20, 24, 25, 26, 27] := jd_Kp.trans k3 (kp4.mono (by simp))
    iapply ih (pc + 1) e z4 f3 w3 (by omega) (by have := hPe.1; omega) g4 (by rw [k4 21 (by decide) (by decide), h21])
      e19 e20 e15'' (by rw [kp4 8 (by decide) (by decide), e8, kp2 18 (by decide) (by decide), h18])
      (by rw [k4 23 (by decide) (by decide), h23])
      $$ Hc HC H1 Hpe Ho HCd H0 H8 H16 H24 H48 H56 HPb Hs HW HG HJ
    iintro %z5 %f5 %w5 %⟨g5, kp5, hf5⟩ H0 H8 H16 H24 H48 H56 HPb Hs HW HG HJ
    iapply K $$ %z5 %f5 %w5 %⟨g5, jd_Kp.trans k4 kp5, jd_fT hf2 (jd_fT hf3 hf5)⟩
      H0 H8 H16 H24 H48 H56 HPb Hs HW HG HJ

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `+0x1a8`: the `opt.dump_jit` listing, to `+0x3f4`. -/
theorem jd_hdr {y z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo}
    {S fp r mem pmA : Addr} {C : List W} {P : List Int} {nj K : Nat} {g : BitVec 32}
    (hz : Clobbers y z jd_C) (z0 : z 0 = 0) (z2 : z 2 = S) (z3 : z 3 = gpAddr) (z22 : z 22 = r)
    (hr8 : r.toNat % 8 = 0) (hS : S.toNat % 16 = 0)
    (hK : 8 * K ≤ S.toNat) (hKd : diW nj ≤ K) (hpr : pr.r = true) (hC : C.length < 2 ^ 28)
    (hm : mem.toNat % 4 = 0) (hpm : pmA.toNat % 4 = 0) (hP : P.length = fi.fc.len)
    (hPv : ∀ (t : Nat) (v : Int), P[t]? = some v → 0 ≤ v → v ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ Φ 1 -∗ □ objAt fp (.fn fi) -∗
      □ ptsN r .discard rwPerm 8 mem -∗ codeRd mem C -∗
      slots S 4 -∗ ptsN (S + 32#64) (.own 1) rwPerm 8 fp -∗
      ptsN (S + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗ ptsN (S + 56#64) (.own 1) rwPerm 8 pmA -∗
      bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗ ptsN (S + 348#64) (.own 1) rwPerm 4 g -∗
      slots (S + 512#64) 6 -∗ slots (S + 568#64) 2 -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ y' f', ⌜Clobbers y y' jd_C ∧ y' 22 = r ∧ FAgS f f'⌝ -∗
        slots S 4 -∗ ptsN (S + 32#64) (.own 1) rwPerm 8 fp -∗
        ptsN (S + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗ ptsN (S + 56#64) (.own 1) rwPerm 8 pmA -∗
        bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗ ptsN (S + 348#64) (.own 1) rwPerm 4 g -∗
        slots (S + 512#64) 6 -∗ slots (S + 568#64) 2 -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run ⟨&compile_pass+0x3f4#64, y', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&compile_pass+0x1a8#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #H1 #Ho #Hr #HCd HS4 H32 H48 H56 HPb Hg HG6 HF4 Hs HW HG HJ K
  have hdK : 218 ≤ K := by have := tsW_ge nj; unfold diW at hKd; omega
  ihave ⟨⟨%w0, H0⟩, ⟨%w8, H8⟩, ⟨%w16, H16⟩, ⟨%w24, H24⟩⟩ := jd_open4 $$ HS4
  ihave ⟨G0, ⟨%v1, G1⟩, ⟨%v2, G2⟩, ⟨%v3, G3⟩, ⟨%v4, G4⟩, ⟨%v5, G5⟩⟩ := jd_open6 $$ HG6
  ihave ⟨⟨%u0, F0⟩, ⟨%u1, F1⟩⟩ := jd_open2 $$ HF4
  ihave %hal := objAt_al $$ Ho
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave ⟨%nm, %pn, %s, %⟨hpn, hnm, h0, hsl⟩, #Hn8, #Hs0⟩ := jd_objAt_name $$ Ho
  ihave #Hfn := jd_objAt_fnRo $$ Ho
  ihave %hb := jd_fnRo_bnd $$ Hfn
  unfold fnRo
  icases Hfn with ⟨%hwf, -, -, -, -, #Hlen, -, -, -, -, -, -, -, -, -, -⟩
  sl_step Hc with F0
  all_goals try (rw [z2])
  all_goals try bv_omega
  sl_step Hc with H32
  all_goals try (rw [z2])
  all_goals try bv_omega
  sl_step Hc with Hpe
  all_goals try (rw [z3]; rfl)
  sl_step Hc with Hg
  all_goals try (rw [z2])
  all_goals try bv_omega
  sl_step Hc with Hr
  all_goals try (rw [z22])
  all_goals try bv_omega
  sl_step Hc with H48
  all_goals try (rw [z2])
  all_goals try bv_omega
  sl_step Hc with Hn8
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H16
  all_goals try (rw [z2])
  all_goals try bv_omega
  sl_step Hc
  sl_regs z1 hz1
  have z10 : z1 0 = 0 := by rw [← hz1]; sl_simp; try exact z0
  have z12 : z1 2 = S := by rw [← hz1]; sl_simp; try exact z2
  ihave ⟨-, -, -, #HI⟩ := rtCtx_open $$ HC
  ihave HM := roImg_str (pm := pr) 5592 jd_hdF jd_hdF_img (by decide) $$ HI
  obtain ⟨mr, hmr, hV⟩ := jd_hdF_fmt nm (z1 13) (z1 14) (z1 15) (z1 16) (z1 17) pn s hnm hpn h0
  iapply jd_err_fprintf (x := z1) (pr := pr) (fs := jd_hdF) (ss := [⟨nm, .discard, pn, s⟩])
    z10 (by rw [z12]; exact hS) (by rw [z12]; exact hK) (by omega) hpr hpr (by decide +kernel) (by decide +kernel)
    (by rw [show regArgs z1 = [nm, z1 13, z1 14, z1 15, z1 16, z1 17] by
          rw [← hz1]; simp only [regArgs]; sl_simp]; exact hV)
    (by omega) $$ Hc HC [] [Hs] HW [HM] [Hs0]
  · rw [← hz1]; sl_simp; iexact Hpe
  · rw [z12]; iexact Hs
  · iapply jd_bytesQ_addr (by subst hz1; sl_simp; try rfl) $$ HM
  · simp only [strsAt]; iframe Hs0
  iintro %z2' %f2 %⟨hc2, hg2⟩ Hs HW
  sl_ret hz1
  have L2 : Clobbers y z1 (jd_L ++ callerSaved) := by
    have := hz.mono (rs' := jd_L ++ callerSaved) (by
      intro j hj; simp only [jd_C, jd_L, List.mem_append] at hj ⊢
      rcases hj with hj | hj
      · left; simp at hj ⊢; omega
      · right; exact hj)
    subst hz1; eclobu this
  have L3 : Clobbers y z2' (jd_L ++ callerSaved) :=
    L2.trans (hc2.mono fun _ hj => List.mem_append_right _ hj)
  have e : ∀ j, j ∉ callerSaved → z2' j = z1 j := fun j hj => hc2 j hj
  have e0 : z2' 0 = 0 := (e 0 (by decide)).trans z10
  have e2 : z2' 2 = S := (e 2 (by decide)).trans z12
  have e3 : z2' 3 = gpAddr := (e 3 (by decide)).trans (by rw [← hz1]; sl_simp; exact z3)
  have e9 : z2' 9 = pe := (e 9 (by decide)).trans (by rw [← hz1]; sl_simp)
  have e21 : z2' 21 = fp := (e 21 (by decide)).trans (by rw [← hz1]; sl_simp)
  have e22 : z2' 22 = r := (e 22 (by decide)).trans (by rw [← hz1]; sl_simp; exact z22)
  have eS : ∀ j ∈ [20, 23, 24, 25, 26, 27], z2' j = y j := by
    intro j hj
    rw [e j (by simp at hj; rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    rw [← hz1]; simp at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> (sl_simp; exact hz _ (by decide))
  sl_step Hc with Hlen
  all_goals try (rw [e21])
  all_goals try bv_omega
  sl_step Hc
  sl_cases hb0
  case pos =>
    exfalso
    rw [sext_ofNat (by omega)] at hb0
    rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, slt_ofNat64 (by omega) (by omega)] at hb0
    simp at hb0
  sl_step Hc with G4
  all_goals try (rw [e2])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with G2
  all_goals try (rw [e2])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with G5
  all_goals try (rw [e2])
  all_goals try bv_omega
  sl_step Hc with H8
  all_goals try (rw [e2])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with F1
  all_goals try (rw [e2])
  all_goals try bv_omega
  sl_step Hc with G3
  all_goals try (rw [e2])
  all_goals try bv_omega
  sl_step Hc with G1
  all_goals try (rw [e2])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H24
  all_goals try (rw [e2])
  all_goals try bv_omega
  sl_regs z3 hz3
  have L4 : Clobbers y z3 (jd_L ++ callerSaved) := by subst hz3; eclobu L3
  have gE : jd_E y z3 S pe :=
    ⟨by rw [← hz3]; sl_simp; try exact e0, by rw [← hz3]; sl_simp; try exact e2,
     by rw [← hz3]; sl_simp; try exact e3, by rw [← hz3]; sl_simp; try exact e9,
     fun j h1 h2 => L4 j (by simp only [List.mem_append, not_or]; exact ⟨h2, h1⟩)⟩
  icases Hpe with #Hpe
  iapply jd_loop (y := y) (fp := fp) (mem := mem) (pmA := pmA) (pe := pe) hS hK hKd hpr hC hm hP hPv hP1 hpm
    fi.fc.len 0 0 z3 f2 w0 (by omega) (by omega) gE (by rw [← hz3]; sl_simp; exact e21)
    (by rw [← hz3]; sl_simp; try rfl) (by rw [← hz3]; sl_simp; try rfl)
    (by rw [← hz3]; sl_simp; exact sext_ofNat (by omega)) (by rw [← hz3]; sl_simp; try rfl)
    (by rw [← hz3]; sl_simp; try rfl) $$ Hc HC H1 Hpe Ho HCd H0 H8 H16 H24 H48 H56 HPb [Hs] HW HG HJ
  · rw [z12]; iexact Hs
  iintro %z' %f' %w' %⟨gE', kp, hg⟩ H0 H8 H16 H24 H48 H56 HPb Hs HW HG HJ
  have k2 := gE'.r2
  sl_step Hc with F1
  all_goals try (rw [k2])
  all_goals try bv_omega
  sl_step Hc with F0
  all_goals try (rw [k2])
  all_goals try bv_omega
  sl_step Hc with G5
  all_goals try (rw [k2])
  all_goals try bv_omega
  sl_step Hc with G4
  all_goals try (rw [k2])
  all_goals try bv_omega
  sl_step Hc with G3
  all_goals try (rw [k2])
  all_goals try bv_omega
  sl_step Hc with G2
  all_goals try (rw [k2])
  all_goals try bv_omega
  sl_step Hc with G1
  all_goals try (rw [k2])
  all_goals try bv_omega
  sl_step Hc
  sl_regs y4 hy4
  have C4 : Clobbers z' y4 [20, 21, 23, 24, 25, 26, 27] := by subst hy4; eclobu (fun _ _ => rfl)
  have hcl : Clobbers y y4 jd_C := by
    intro j hj
    by_cases hm : j ∈ [20, 21, 23, 24, 25, 26, 27]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rw [← hy4]
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> sl_simp <;>
        first | exact hz _ (by decide) | exact eS _ (by decide)
    · rw [C4 j hm]
      refine gE'.ro j (fun h => hj (List.mem_append_right _ h)) ?_
      intro h
      simp only [jd_L, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact hj (by decide) | exact hm (by decide)
  have h22 : y4 22 = r := by
    rw [C4 22 (by decide), kp 22 (by decide) (by decide), ← hz3]; sl_simp; exact e22
  iapply K $$ %y4 %f' %⟨hcl, h22, fun q a b c => (hg q a b c).trans (hg2 q a b c)⟩ [H0 H8 H16 H24] H32 H48 H56 HPb Hg [G0 G1 G2 G3 G4 G5]
    [F0 F1] Hs HW HG HJ
  · iapply jd_close4
    isplitl [H0]; · iexists _; iexact H0
    isplitl [H8]; · iexists _; iexact H8
    isplitl [H16]; · iexists _; iexact H16
    iexists _; iexact H24
  · iapply jd_close6
    isplitl [G0]; · iexact G0
    isplitl [G1]; · iexists _; iexact G1
    isplitl [G2]; · iexists _; iexact G2
    isplitl [G3]; · iexists _; iexact G3
    isplitl [G4]; · iexists _; iexact G4
    iexists _; iexact G5
  · iapply jd_close2
    isplitl [F0]; · iexists _; iexact F0
    iexists _; iexact F1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
spec_holds jc_dbg := by
  iintro #Hc #HC #H1 #Ho #O12 #O13 #Hjc HS4 H32 H48 H56 HPb Hg HG6 HF4 Hs HW HG HJ K
  have hdK : 218 ≤ K := by have := tsW_ge nj; unfold diW at hKd; omega
  sl_step Hc with O12
  all_goals try (rw [y8])
  sl_step Hc
  sl_step Hc
  sl_cases hb
  case pos =>
    sl_step Hc
    sl_cases hb2
    case neg =>
      sl_step Hc
      sl_step Hc
      iapply K $$ %_ %f %⟨jd_JdK (by eclobu (fun _ _ => rfl)), by sl_simp; rw [← y10]; first | exact (Classical.not_not.1 hb2).symm | exact Classical.not_not.1 hb2, jd_fR⟩ HS4 H32 H48 H56 HPb Hg HG6 HF4 Hs HW HG HJ
    sl_step Hc with O13
    all_goals try (rw [y8])
    sl_step Hc
    sl_cases hb3
    case pos =>
      iapply K $$ %_ %f %⟨jd_JdK (by eclobu (fun _ _ => rfl)), by sl_simp; exact y10, jd_fR⟩ HS4 H32 H48 H56 HPb Hg HG6 HF4 Hs HW HG HJ
    unfold jcRes
    icases Hjc with (%hr0 | ⟨%mem, %⟨hr8, hm4⟩, #Hr, #HCd⟩)
    · exfalso; exact hb2 (y10.trans hr0)
    sl_regs z hz
    iapply jd_hdr (y := y) (z := z) (by subst hz; eclobu (fun _ _ => rfl)) (by rw [← hz]; sl_simp; try exact y0)
      (by rw [← hz]; sl_simp; try exact y2) (by rw [← hz]; sl_simp; try exact y3)
      (by rw [← hz]; sl_simp; try exact y10)
      hr8 hS hK hKd hpr hC hm4 hpm hP hPv hP1 $$ Hc HC H1 Ho Hr HCd HS4 H32 H48 H56 HPb Hg HG6 HF4 Hs HW HG HJ
    iintro %y' %f' %⟨a, b, c⟩
    ispecialize K $$ %y' %f' %⟨jd_JdK a, b, c⟩
    iexact K
  ihave %hal := objAt_al $$ Ho
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave ⟨%nm, %pn, %s, %⟨hpn, hnm, h0, hsl⟩, #Hn8, #Hs0⟩ := jd_objAt_name $$ Ho
  ihave #Hfn := jd_objAt_fnRo $$ Ho
  ihave %hbd := jd_fnRo_bnd $$ Hfn
  unfold fnRo
  icases Hfn with ⟨%hwf, -, -, -, -, #Hlen, -, -, -, -, -, -, -, -, -, -⟩
  ihave ⟨-, -, -, #HI⟩ := rtCtx_open $$ HC
  sl_step Hc with Hpe
  all_goals try (rw [y3]; rfl)
  sl_step Hc with Hn8
  all_goals try (rw [y9])
  all_goals try bv_omega
  sl_step Hc
  sl_cases hb2
  case pos =>
    sl_step Hc with Hpe
    all_goals try (rw [y3]; rfl)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have z0 : z 0 = 0 := by rw [← hz]; sl_simp; try exact y0
    have z2 : z 2 = S := by rw [← hz]; sl_simp; try exact y2
    ihave HM := roImg_str (pm := pr) 5560 jd_failF jd_failF_img (by decide) $$ HI
    iapply jd_err_fprintf (x := z) (pr := pr) (fs := jd_failF) (ss := [⟨nm, .discard, pn, s⟩])
      z0 (by rw [z2]; exact hS) (by rw [z2]; exact hK) (by omega) hpr hpr (by decide +kernel) (by decide +kernel)
      (by subst hz; simp only [updX, regArgs]; simp; exact jd_failF_fmt nm _ pn s hnm hpn h0)
      (by simp [jd_failA, sb]; omega) $$ Hc HC [] [Hs] HW [HM] [Hs0]
    · rw [← hz]; sl_simp; iexact Hpe
    · rw [z2]; iexact Hs
    · iapply jd_bytesQ_addr (by subst hz; sl_simp; try rfl) $$ HM
    · simp only [strsAt]; iframe Hs0
    iintro %z' %f' %⟨hc, hg⟩ Hs HW
    sl_ret hz
    sl_step Hc
    sl_step Hc
    have hC' : Clobbers y z jd_C := by subst hz; eclobu (fun _ _ => rfl)
    have hC'' := hC'.trans (jd_csm hc)
    iapply K $$ %_ %f' %⟨jd_JdK (by eclobu hC''), by sl_simp; rw [← y10, hb2]; exact (hC'' 0 (by decide)).trans y0, hg⟩ HS4 H32 H48 H56 HPb Hg HG6
      HF4 [Hs] HW HG HJ
    · rw [z2]; iexact Hs
  sl_step Hc with Hg
  all_goals try (rw [y2])
  all_goals try bv_omega
  sl_step Hc with H48
  all_goals try (rw [y2])
  all_goals try bv_omega
  sl_step Hc with Hlen
  all_goals try (rw [y9])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have z0 : z 0 = 0 := by rw [← hz]; sl_simp; try exact y0
  have z2 : z 2 = S := by rw [← hz]; sl_simp; try exact y2
  ihave HM := roImg_str (pm := pr) 5488 jd_trF jd_trF_img (by decide) $$ HI
  obtain ⟨mr, hmr, hV⟩ := jd_trF_fmt nm (z 13) (z 14) (z 15) (z 16) (z 17) pn s hnm hpn h0
  iapply jd_err_fprintf (x := z) (pr := pr) (fs := jd_trF) (ss := [⟨nm, .discard, pn, s⟩])
    z0 (by rw [z2]; exact hS) (by rw [z2]; exact hK) (by omega) hpr hpr (by decide +kernel) (by decide +kernel)
    (by rw [show regArgs z = [nm, z 13, z 14, z 15, z 16, z 17] by
          rw [← hz]; simp only [regArgs]; sl_simp]; exact hV)
    (by omega) $$ Hc HC [] [Hs] HW [HM] [Hs0]
  · rw [← hz]; sl_simp; iexact Hpe
  · rw [z2]; iexact Hs
  · iapply jd_bytesQ_addr (by subst hz; sl_simp; try rfl) $$ HM
  · simp only [strsAt]; iframe Hs0
  iintro %z' %f' %⟨hc, hg⟩ Hs HW
  sl_ret hz
  have hC' : Clobbers y z jd_C := by subst hz; eclobu (fun _ _ => rfl)
  have hC'' := hC'.trans (jd_csm hc)
  have k8 : z' 8 = &opt#64 := (hc 8 (by decide)).trans (by rw [← hz]; sl_simp; try exact y8)
  have k22 : z' 22 = r := (hc 22 (by decide)).trans (by rw [← hz]; sl_simp; try exact y10)
  sl_step Hc with O13
  all_goals try (rw [k8])
  sl_step Hc
  sl_cases hb3
  case pos =>
    iapply K $$ %_ %f' %⟨jd_JdK (by eclobu hC''), by sl_simp; exact k22, hg⟩ HS4 H32 H48 H56 HPb Hg HG6
      HF4 [Hs] HW HG HJ
    · rw [z2]; iexact Hs
  unfold jcRes
  icases Hjc with (%hr0 | ⟨%mem, %⟨hr8, hm4⟩, #Hr, #HCd⟩)
  · exfalso; exact hb2 (y10.trans hr0)
  sl_regs w hw
  have w0 : w 0 = 0 := by rw [← hw]; sl_simp; rw [hc 0 (by decide), z0]
  have w2 : w 2 = S := by rw [← hw]; sl_simp; rw [hc 2 (by decide), z2]
  have w3 : w 3 = gpAddr := by rw [← hw]; sl_simp; rw [hc 3 (by decide), ← hz]; sl_simp; try exact y3
  iapply jd_hdr (y := y) (z := w) (by subst hw; eclobu hC'') w0 w2 w3 (by rw [← hw]; sl_simp; try exact k22)
    hr8 hS hK hKd hpr hC hm4 hpm hP hPv hP1 $$ Hc HC H1 Ho Hr HCd HS4 H32 H48 H56 HPb Hg HG6 HF4 [Hs] HW HG HJ
  · first | iexact Hs | (rw [← z2]; iexact Hs)
  iintro %y' %f'' %⟨a, b, c⟩
  ispecialize K $$ %y' %f'' %⟨jd_JdK a, b, fun q h1 h2 h3 => (c q h1 h2 h3).trans (hg q h1 h2 h3)⟩
  iexact K

end dump
end SafeJIT.Jit
