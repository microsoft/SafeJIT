/-
The interpreter's `--trace-jit` output: the format strings of `handle_deopt` and of the OSR
entry in `vm_call_body`, and `fprintf(stderr, …)` from the runtime's world with a hole in the
heap (`wX`).
-/
import SafeJIT.X86.Sep.InterpFrame
import SafeJIT.X86.Sep.Intf.Disasm
import SafeJIT.Sep.Model.CompErr
import SafeJIT.Sep.Model.Perror

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option maxRecDepth 100000

/-! ## Format strings -/

/-- `")\n"` -/
def vtHdA : List Byte := sb ")\n"
/-- `" at pc %d (%s)\n"` -/
def vtHdE : List Byte := sb " at pc " ++ 37 :: 100 :: sb " (" ++ 37 :: 115 :: vtHdA
/-- `" in %s at pc %d (%s)\n"` -/
def vtHdG : List Byte := sb " in " ++ 37 :: 115 :: vtHdE
/-- The format string at `0x4187c8`: `"[jit] deopt #%u in %s at pc %d (%s)\n"`. -/
def vtHdF : List Byte := sb "[jit] deopt #" ++ 37 :: 117 :: vtHdG
/-- The format string at `0x418331`: `"[jit] giving up on %s\n"`. -/
def vtGuF : List Byte := sb "[jit] giving up on " ++ 37 :: 115 :: sb "\n"
/-- `" at pc %d\n"` -/
def vtOsA : List Byte := sb " at pc " ++ 37 :: 100 :: sb "\n"
/-- The format string at `0x41837e`: `"[jit] OSR into %s at pc %d\n"`. -/
def vtOsF : List Byte := sb "[jit] OSR into " ++ 37 :: 115 :: vtOsA

theorem vt_hdF_ro : RoHas 0x4187c8#64 (vtHdF ++ [0]) := by decide +kernel
theorem vt_guF_ro : RoHas 0x418331#64 (vtGuF ++ [0]) := by decide +kernel
theorem vt_osF_ro : RoHas 0x41837e#64 (vtOsF ++ [0]) := by decide +kernel

theorem vt_fs_ok : (0 ∉ vtHdF ∧ vtHdF.length < 2 ^ 64) ∧ (0 ∉ vtGuF ∧ vtGuF.length < 2 ^ 64) ∧
    (0 ∉ vtOsF ∧ vtOsF.length < 2 ^ 64) := by decide +kernel

theorem vt_dInt {t r : List Byte} {c : Byte} {v : BitVec 64} {args : List (BitVec 64)} {ss : List StrR}
    {m : Nat} (h : parseDir t = ⟨false, 0, none, 0, c, r⟩) (hc : c = 100 ∨ c = 117) (hr : FmtS r args ss m) :
    FmtS (37 :: t) (v :: args) ss (26 + m) := by
  rcases hc with hc | hc <;> subst hc <;>
  · refine (show ss = [] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
    · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, intMax]
    simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

theorem vt_hdF_fmt (u a k b : BitVec 64) (s t : StrR) (ha : a ≠ 0) (hsa : s.a = a)
    (hsp : s.p.r = true) (hs0 : 0 ∉ s.bs) (hb : b ≠ 0) (htb : t.a = b) (htp : t.p.r = true) (ht0 : 0 ∉ t.bs) :
    FmtS vtHdF [u, a, k, b] [s, t]
      (13 + (26 + (4 + (s.bs.length + (7 + (26 + (2 + (t.bs.length + (2 + 0))))))))) := by
  unfold vtHdF
  refine FmtS.lits (sb "[jit] deopt #") (by decide +kernel) <| vt_dInt (r := vtHdG) rfl (.inr rfl) ?_
  unfold vtHdG
  refine FmtS.lits (sb " in ") (by decide +kernel) <| FmtS.dS (r := vtHdE) rfl ha hsa hsp hs0 ?_
  unfold vtHdE
  refine FmtS.lits (sb " at pc ") (by decide +kernel) <|
    vt_dInt (r := sb " (" ++ 37 :: 115 :: vtHdA) rfl (.inl rfl) ?_
  refine FmtS.lits (sb " (") (by decide +kernel) <| FmtS.dS (r := vtHdA) rfl hb htb htp ht0 ?_
  exact FmtS.lits vtHdA (by decide +kernel) (FmtS.nil _)

theorem vt_guF_fmt (a : BitVec 64) (s : StrR) (ha : a ≠ 0) (hsa : s.a = a)
    (hsp : s.p.r = true) (hs0 : 0 ∉ s.bs) :
    FmtS vtGuF [a] [s] (19 + (s.bs.length + (1 + 0))) := by
  unfold vtGuF
  refine FmtS.lits (sb "[jit] giving up on ") (by decide +kernel) <| FmtS.dS (r := sb "\n") rfl ha hsa hsp hs0 ?_
  exact FmtS.lits (sb "\n") (by decide +kernel) (FmtS.nil _)

theorem vt_osF_fmt (a k : BitVec 64) (s : StrR) (ha : a ≠ 0) (hsa : s.a = a)
    (hsp : s.p.r = true) (hs0 : 0 ∉ s.bs) :
    FmtS vtOsF [a, k] [s] (15 + (s.bs.length + (7 + (26 + (1 + 0))))) := by
  unfold vtOsF
  refine FmtS.lits (sb "[jit] OSR into ") (by decide +kernel) <| FmtS.dS (r := vtOsA) rfl ha hsa hsp hs0 ?_
  unfold vtOsA
  refine FmtS.lits (sb " at pc ") (by decide +kernel) <| vt_dInt (r := sb "\n") rfl (.inl rfl) ?_
  exact FmtS.lits (sb "\n") (by decide +kernel) (FmtS.nil _)

theorem vt_vaLits {R O : List (BitVec 64)} {t : List Byte} {c : VaCur} {args : List (BitVec 64)} :
    ∀ l : List Byte, 37 ∉ l → VaF R O t c args → VaF R O (l ++ t) c args
  | [], _, h => h
  | _ :: l, hl, h => VaF.lit _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (vt_vaLits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

theorem vt_vaD {t r : List Byte} {cv : Byte} {R : List (BitVec 64)} {c : VaCur} {v : BitVec 64}
    {args : List (BitVec 64)} (h : parseDir t = ⟨false, 0, none, 0, cv, r⟩)
    (hcv : cv = 115 ∨ cv = 100 ∨ cv = 117)
    (hc : c.gp < 48) (hv : R.getD (c.gp / 8) 0 = v) (hr : VaF R [] r ⟨c.gp + 8, c.fp, c.k⟩ args)
    (hk : c.k = 0) : VaF R [] (37 :: t) c (v :: args) := by
  rw [List.getD_eq_getElem?_getD] at hv
  refine VaF.dir _ _ ⟨c.gp + 8, c.fp, c.k⟩ _ ?_ ?_ (by simp [hk]) ?_
  · rcases hcv with rfl | rfl | rfl <;>
      simp [h, vaTake, vaNext, dirCls, Dir.hasArg, Dir.isInt, Dir.nargs, hc] <;> exact hv
  · rcases hcv with rfl | rfl | rfl <;> simp [h, Dir.hasArg, Dir.isInt, Dir.nargs]
  · rcases hcv with rfl | rfl | rfl <;> simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

theorem vt_hdF_va {R : List (BitVec 64)} {u a k b : BitVec 64} (h2 : R.getD 2 0 = u)
    (h3 : R.getD 3 0 = a) (h4 : R.getD 4 0 = k) (h5 : R.getD 5 0 = b) :
    VaF R [] vtHdF ⟨16, 48, 0⟩ [u, a, k, b] := by
  unfold vtHdF
  refine vt_vaLits (sb "[jit] deopt #") (by decide +kernel) ?_
  refine vt_vaD (r := vtHdG) rfl (.inr (.inr rfl)) (by decide) h2 ?_ rfl
  unfold vtHdG
  refine vt_vaLits (sb " in ") (by decide +kernel) ?_
  refine vt_vaD (r := vtHdE) rfl (.inl rfl) (by decide) h3 ?_ rfl
  unfold vtHdE
  refine vt_vaLits (sb " at pc ") (by decide +kernel) ?_
  refine vt_vaD (r := sb " (" ++ 37 :: 115 :: vtHdA) rfl (.inr (.inl rfl)) (by decide) h4 ?_ rfl
  refine vt_vaLits (sb " (") (by decide +kernel) ?_
  refine vt_vaD (r := vtHdA) rfl (.inl rfl) (by decide) h5 ?_ rfl
  simpa using vt_vaLits (t := []) (c := ⟨48, 48, 0⟩) (args := []) (R := R) (O := []) vtHdA
    (by decide +kernel) (VaF.nil _ _)

theorem vt_guF_va {R : List (BitVec 64)} {a : BitVec 64} (h2 : R.getD 2 0 = a) :
    VaF R [] vtGuF ⟨16, 48, 0⟩ [a] := by
  unfold vtGuF
  refine vt_vaLits (sb "[jit] giving up on ") (by decide +kernel) ?_
  refine vt_vaD (r := sb "\n") rfl (.inl rfl) (by decide) h2 ?_ rfl
  simpa using vt_vaLits (t := []) (c := ⟨24, 48, 0⟩) (args := []) (R := R) (O := []) (sb "\n")
    (by decide +kernel) (VaF.nil _ _)

theorem vt_osF_va {R : List (BitVec 64)} {a k : BitVec 64} (h2 : R.getD 2 0 = a) (h3 : R.getD 3 0 = k) :
    VaF R [] vtOsF ⟨16, 48, 0⟩ [a, k] := by
  unfold vtOsF
  refine vt_vaLits (sb "[jit] OSR into ") (by decide +kernel) ?_
  refine vt_vaD (r := vtOsA) rfl (.inl rfl) (by decide) h2 ?_ rfl
  unfold vtOsA
  refine vt_vaLits (sb " at pc ") (by decide +kernel) ?_
  refine vt_vaD (r := sb "\n") rfl (.inr (.inl rfl)) (by decide) h3 ?_ rfl
  simpa using vt_vaLits (t := []) (c := ⟨32, 48, 0⟩) (args := []) (R := R) (O := []) (sb "\n")
    (by decide +kernel) (VaF.nil _ _)

theorem vb_sx32_ofNat {w : Nat} (hw : w < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 w) = BitVec.ofNat 64 w := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega

theorem vb_opn_addr (b : BitVec 8) :
    BitVec.setWidth 64 b <<< 3#2 + 4333568#64 = 4333568#64 + BitVec.ofNat 64 (8 * b.toNat) := by
  have key : ∀ b : BitVec 8, BitVec.setWidth 64 b <<< 3#2 + 4333568#64 =
      4333568#64 + BitVec.setWidth 64 b * 8#64 := by intro b; bv_decide
  rw [key]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := b.isLt
  omega

theorem vt_opPtrs_nz : ∀ i < 45, opPtrs.getD i 0 ≠ 0 := by decide +kernel

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

theorem vt_fmtRo {pm : Perm} : roImg pm ⊢ fmtRo pm := by
  iintro #H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl
  · iexists sb "0123456789ABCDEF", sb "0123456789abcdef"
    isplitr; · ipureintro; decide +kernel
    isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl
  · isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  iapply roImg_bytes (by decide +kernel) $$ H

section
variable [HG : HeapGS]

/-! ## The world with a hole in the heap -/

/-- The world with the hole `H` in the heap: `H` closes it. -/
def wX (H : IP) : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ (H -∗ heapInv) ∗
  bnAt &x#64 ∗ anyBytes &edig#64 780 ∗ sdWorld)

theorem wX_close {H : IP} : ⊢ wX H -∗ H -∗ rtWorld := by
  unfold wX rtWorld
  iintro ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ Hh
  ihave HH := HH $$ Hh
  iexists os; iframe

theorem wX_mono {H H' : IP} : ⊢ wX H -∗ (H' -∗ H) -∗ wX H' := by
  unfold wX
  iintro ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ Hw
  iexists os; iframe
  iintro Hh; iapply HH; iapply Hw $$ Hh

theorem rtWorld_fnX {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ fnBody p fi ∗ wX (fnBody p fi) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  iframe Hb
  unfold wX
  iexists os; iframe
  iintro Hb
  iapply Hcl; iframe

/-- `stderr` (whose pointer is `pe`) out of the world with a hole, with `printf`'s scratch, and
the wand putting them back after `fprintf`. -/
theorem wX_err {pe : Addr} {H : IP} : ⊢ ptsN &stderr#64 .discard rwPerm 8 pe -∗ wX H -∗
    ∃ os fe ue ae qe, osIs os ∗ fileAt pe fe ue ae qe ∗ ⌜OutFd os fe ∧ pe ≠ 0⌝ ∗ bnAt &x#64 ∗
      anyBytes &edig#64 780 ∗
      (∀ os', ⌜SameFds os os'⌝ -∗ osIs os' -∗ (∃ fd u af q, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af q) -∗
        bnAt &x#64 -∗ anyBytes &edig#64 780 -∗ wX H) := by
  unfold wX
  iintro #Hp ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  icases HS with ⟨%po, %pe', %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  ihave %e := (ptsN_agree (p := rwPerm) (dq1 := .discard) (dq2 := .discard) 8 &stderr#64 pe pe') $$ [$Hp $Hpe]
  subst e
  iexists os, fe, ue, ae, qe
  iframe Hos HFe Hbn Hd
  isplitr; · ipureintro; exact ⟨he, hpe⟩
  iintro %os' %hs Hos ⟨%fd, %u, %af, %q, %hfd, HFe⟩ Hbn Hd
  iexists os'; iframe
  iexists po, pe, fo, uo, ao, fd, u, af, qo, q; iframe; iframe Hp
  ipureintro; exact ⟨ho.of_same hs, hfd.of_same hs, hpo, hpe⟩

theorem wX_errP {H : IP} : wX H ⊢ ∃ pe : Addr, ptsN &stderr#64 .discard rwPerm 8 pe ∗ wX H := by
  unfold wX
  iintro ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  icases HS with ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %hs⟩
  iexists pe; iframe Hpe
  iexists os; iframe
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, qe; iframe; iframe Hpe; ipureintro; exact hs

theorem vt_strs2 {a b : Addr} {pa pb : Perm} {sa sb' : List Byte} :
    bytesQ a .discard pa (sa ++ [0]) ∗ cstrQ b .discard pb sb' ⊢
      strsAt [⟨a, .discard, pa, sa⟩, ⟨b, .discard, pb, sb'⟩] := by
  unfold cstrQ; iintro ⟨Ha, -, Hb⟩
  simp only [strsAt]; iframe Ha Hb

theorem vt_strs1 {a : Addr} {pa : Perm} {sa : List Byte} :
    bytesQ a .discard pa (sa ++ [0]) ⊢ strsAt [⟨a, .discard, pa, sa⟩] := by
  iintro Ha; simp only [strsAt]; iframe Ha

/-- The name of a live function: a C string. -/
theorem vt_objAt_name {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ∃ (nm : Addr) (pn : Perm) (s : List Byte), ⌜pn.r = true ∧ nm ≠ 0 ∧ 0 ∉ s ∧ s.length < 2 ^ 32⌝ ∗
      ptsN (p + 8#64) .discard rwPerm 8 nm ∗ bytesQ nm .discard pn (s ++ [0]) := by
  unfold objAt objRo objRest nameAt cstrQ
  iintro ⟨-, -, -, ⟨%nm, %pn, %s, %⟨h1, h2, h3⟩, Hn, %h0, Hs⟩, -⟩
  iexists nm, pn, s; iframe Hn Hs; ipureintro; exact ⟨h1, h2, h0, h3⟩

/-- The code pointer of a live function. -/
theorem vt_objAt_cp {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ptsN (p + 32#64) .discard rwPerm 8 fi.codeP := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, H32, -⟩, -⟩
  iexact H32

variable [SafeJIT.Holds fprintf_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `fprintf(stderr, fs, …)` (`stderr` is `pe`) from the world with a hole `H`. -/
theorem vt_fprintf {E : CoPset} {Φ : Byte → IP} {f : Regs} {ra : Addr} {pm : Perm} {H : IP}
    {pe fa : Addr} {fs : List Byte} {args : List (BitVec 64)} {ss : List StrR} {mr : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &fprintf#64) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 1576 ≤ (f .GPR)[4]!.toNat) (h7 : (f .GPR)[7]! = pe) (h6 : (f .GPR)[6]! = fa)
    (hro : RoHas fa (fs ++ [0])) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64) (hmr : mr < 2 ^ 64)
    (hva : ∀ R, RsaOk f 2 R → VaF R [] fs ⟨16, 48, 0⟩ args) (hV : FmtS fs args ss mr) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ slots ((f .GPR)[4]! - 1568) 196 -∗
      strsAt ss -∗ wX H -∗ bytesQ (f .GPR)[4]! (.own 1) rwPerm (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra (.own 1) rwPerm (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 1568) 196 ∗ strsAt ss ∗ wX H)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hpe Hs Hss HW Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #HI := (@rtCtx_ro G pm) $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HF := vt_fmtRo $$ HI
  ihave HM := roImg_bytes hro $$ HI
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨he, hpe0⟩, Hbn, Hd, Hcl⟩ := wX_err $$ Hpe HW
  have M := fprintf_spec (E := E) (Φ := Φ) (os := os) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (m := 2 ^ 64 - 1) (dqf := .discard) (pf := pm) (fs := fs) (dqo := .own 1) (po := rwPerm)
    (O := []) (args := args) (ss := ss) (pm := pm) (ra := ra) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl hal hpm rfl h0 (by omega) hfs hpm hva ⟨mr, hV, by omega⟩
    (by rw [h7]; exact hpe0) he hsl
  rw [h7, h6] at M
  iapply M $$ Ht HF Hs Hos HFe HM [] Hss Hbn Hd Hra
  · simp only [argsAt]; iempintro
  iintro %f' %hx ⟨%os', %hs', Hs, Hos, HFe, -, -, Hss, Hbn, Hd⟩ Hra
  iapply K $$ %f' %hx [Hs Hss Hos HFe Hbn Hd Hcl] Hra
  simp only []
  iframe Hs Hss
  iapply Hcl $$ %os' %hs' Hos HFe Hbn Hd

end

end SafeJIT.X86.Sep
