import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.XJcDbg
import SafeJITX86.Jit.Intf.XGen
import SafeJITX86.Sep.Intf.Disasm
import SafeJITX86.Sep.Intf.Stdio
import SafeJITX86.Sep.Intf.Vfprintf
import SafeJITX86.Sep.Perror
import SafeJITX86.Sep.HeapStr
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Bridges
import SafeJIT.Sep.Model.CompErr
import SafeJIT.Sep.Model.Perror
import SafeJIT.Sep.Model.BinopE

set_option linter.unusedSectionVars false

/-! # `jit_compile`'s debugging output: the library calls, the format strings and the
failure trace (`xjc_ftr`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Formats -/

theorem xjd_FmtS_dI {t r : List Byte} {wl : Nat} {c : Byte} {v : BitVec 64} {args : List (BitVec 64)}
    {ss : List StrR} {m : Nat} (h : parseDir t = ⟨false, wl, none, 0, c, r⟩) (hc : c = 100 ∨ c = 120)
    (hw : wl ≤ 26) (hr : FmtS r args ss m) : FmtS (37 :: t) (v :: args) ss (26 + m) := by
  refine (show ss = [] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · rcases hc with rfl | rfl <;>
    simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, intMax] <;> omega
  rcases hc with rfl | rfl <;> simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

/-- A directive with one integer-class argument (`%d`, `%x`, `%s`), from the register save area. -/
theorem xjd_vaD {t r : List Byte} {R : List (BitVec 64)} {c : VaCur} {v : BitVec 64} {wl : Nat} {cv : Byte}
    {args : List (BitVec 64)} (h : parseDir t = ⟨false, wl, none, 0, cv, r⟩)
    (hcv : cv = 100 ∨ cv = 115 ∨ cv = 120)
    (hc : c.gp < 48) (hv : R.getD (c.gp / 8) 0 = v) (hr : VaF R [] r ⟨c.gp + 8, c.fp, c.k⟩ args)
    (hk : c.k = 0) : VaF R [] (37 :: t) c (v :: args) := by
  rw [List.getD_eq_getElem?_getD] at hv
  refine VaF.dir _ _ ⟨c.gp + 8, c.fp, c.k⟩ _ ?_ ?_ (by simp [hk]) ?_
  · rcases hcv with rfl | rfl | rfl <;>
      simp [h, vaTake, vaNext, dirCls, Dir.hasArg, Dir.isInt, Dir.nargs, hc] <;> exact hv
  · rcases hcv with rfl | rfl | rfl <;> simp [h, Dir.hasArg, Dir.isInt, Dir.nargs]
  · rcases hcv with rfl | rfl | rfl <;> simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

theorem xjd_vaEnd {R : List (BitVec 64)} {c : VaCur} {args : List (BitVec 64)} (l : List Byte)
    (hl : 37 ∉ l) : VaF R [] l c args := by
  simpa using VaF.lits (t := []) l hl (VaF.nil c args)

/-! ## `.rodata` -/

/-- `"[jit] failed to compile "` -/
def xjdFtA : List Byte := sb "[jit] failed to compile "
/-- `0x419844`: `"[jit] failed to compile %s\n"`. -/
def xjdFt : List Byte := xjdFtA ++ 37 :: 115 :: [10]

theorem xjd_ro_ft : RoHas 0x419844#64 (xjdFt ++ [0]) := by decide +kernel

theorem xjd_ft_fmt (a : Addr) (pf : Perm) (s : List Byte) (ha : a ≠ 0) (h0 : 0 ∉ s) (hpf : pf.r = true) :
    FmtS xjdFt [a] [⟨a, .discard, pf, s⟩] (xjdFtA.length + (s.length + (1 + 0))) := by
  unfold xjdFt
  exact FmtS.lits xjdFtA (by decide +kernel) <| FmtS.dS (r := [10]) rfl ha rfl hpf h0 <|
    FmtS.lit _ _ _ _ _ (by decide) (FmtS.nil _)

theorem xjd_ft_va {R : List (BitVec 64)} {a : BitVec 64} (h2 : R.getD 2 0 = a) :
    VaF R [] xjdFt ⟨16, 48, 0⟩ [a] := by
  unfold xjdFt
  exact VaF.lits xjdFtA (by decide +kernel) <|
    xjd_vaD (r := [10]) rfl (by decide) (by decide) h2 (xjd_vaEnd _ (by decide)) rfl

variable [G : EngineGS]

/-- `0x40f338` … `0x40f354`: the `trace_jit` line of a failed compilation. -/
def xjdFtCode : List Byte := [0x49, 0x8b, 0x56, 0x08, 0x48, 0x8b, 0x3d, 0x3d, 0x2e, 0x01, 0x00, 0xbe, 0x44, 0x98, 0x41, 0x00,
   0x31, 0xc0, 0xe8, 0x21, 0xb2, 0xff, 0xff, 0xe9, 0xdf, 0xf9, 0xff, 0xff]

/-- `0x40ed26`: the `trace_jit` test. -/
def xjdFtTest : List Byte := [0x80, 0x3d, 0x4f, 0x34, 0x01, 0x00, 0x00, 0x0f, 0x85, 0x05, 0x06, 0x00, 0x00]

theorem xjd_ft_code : textCode ⊢ codeAt 0x40f338#64 xjdFtCode := textCode_code (by decide +kernel)
theorem xjd_ftt_code : textCode ⊢ codeAt 0x40ed26#64 xjdFtTest := textCode_code (by decide +kernel)

/-- A byte of `opt` (`trace_jit` at `+12`, `dump_jit` at `+13`). -/
theorem xjd_ro {E : Addr} {ob : List Byte} (k : Nat) (hk : k < 16) :
    vmRo E ob ⊢ ptsN (&opt#64 + BitVec.ofNat 64 k) .discard rwPerm 1 (ob.getD k 0) := by
  iintro #H
  ihave Hb := (show vmRo E ob ⊢ (&opt#64 + BitVec.ofNat 64 k) ↦ₘ{.discard} ⟨rwPerm, ob.getD k 0⟩ by
    unfold vmRo; iintro ⟨%h', -, Hb, -⟩
    ihave ⟨Hb, -⟩ := bytesQ_read _ k _ (by omega) $$ Hb
    iexact Hb) $$ H
  iapply cell_ptsN1 $$ Hb

theorem xjd_slot {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (bytesOf 8 w) ⊢ slots a 1 := by
  iintro H
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem xjd_unslot {a : Addr} : slots a 1 ⊢ ∃ w : BitVec 64, bytesAt a rwPerm (bytesOf 8 w) := by
  iintro H
  ihave ⟨⟨%w, H⟩, -⟩ := slots_succ.1 $$ H
  iexists w
  iapply (show ptsN a (.own 1) rwPerm 8 w ⊢ bytesAt a rwPerm (bytesOf 8 w) by rw [ptsN_eq_bytes]) $$ H

/-- The word below `S` out of a stack chunk of `K` words below `S`. -/
theorem xjd_stk_ra {S : Addr} {K : Nat} (hK1 : 1 ≤ K) (hK : 8 * K ≤ S.toNat) :
    slots (S - BitVec.ofNat 64 (8 * K)) K ⊣⊢ slots (S - BitVec.ofNat 64 (8 * K)) (K - 1) ∗ slots (S - 8#64) 1 :=
  slots_split_top 1 hK1 (by bv_omega)

variable [HG : HeapGS]

theorem xjd_objAt_name {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ∃ (nm : Addr) (pn : Perm) (s : List Byte), ⌜pn.r = true ∧ nm ≠ 0 ∧ 0 ∉ s ∧ s.length < 2 ^ 32⌝ ∗
      ptsN (p + 8#64) .discard rwPerm 8 nm ∗ bytesQ nm .discard pn (s ++ [0]) := by
  unfold objAt objRo objRest nameAt cstrQ
  iintro ⟨-, -, -, ⟨%nm, %pn, %s, %⟨h1, h2, h3⟩, Hn, %h0, Hs⟩, -⟩
  iexists nm, pn, s; iframe Hn Hs; ipureintro; exact ⟨h1, h2, h0, h3⟩

/-- `stderr` out of the world, with a closer that forgets the stream's state. -/
theorem xjd_rtWorld_err {pe : Addr} : ⊢ ptsN &stderr#64 .discard rwPerm 8 pe -∗ rtWorld -∗
    ∃ os fe ue ae qe, osIs os ∗ fileAt pe fe ue ae qe ∗ ⌜OutFd os fe ∧ pe ≠ 0⌝ ∗ bnAt &x#64 ∗
      anyBytes &edig#64 780 ∗
      (∀ os' fd u af q, ⌜SameFds os os' ∧ OutFd os fd⌝ -∗ osIs os' -∗ fileAt pe fd u af q -∗ bnAt &x#64 -∗
        anyBytes &edig#64 780 -∗ rtWorld) := by
  iintro #Hp HW
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  icases HS with ⟨%po, %pe', %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  ihave %e := (ptsN_agree (p := rwPerm) (dq1 := .discard) (dq2 := .discard) 8 &stderr#64 pe pe') $$ [$Hp $Hpe]
  subst e
  iexists os, fe, ue, ae, qe
  iframe Hos HFe Hbn Hd
  isplitr; · ipureintro; exact ⟨he, hpe⟩
  iintro %os' %fd %u %af %q %⟨hs, hfd⟩ Hos HFe Hbn Hd
  iexists os'; iframe
  iexists po, pe, fo, uo, ao, fd, u, af, qo, q; iframe; iframe Hp
  ipureintro; exact ⟨ho.of_same hs, hfd.of_same hs, hpo, hpe⟩

/-! ## Library calls on `stderr`

At a call site `rsp = S` (16-aligned) with `K` words of stack below `S`; the callee is entered
with the return address in the word below `S`. -/

/-- The callee's chunk out of the stack below the return address. -/
theorem xjd_split {S b : Addr} {K : Nat} (j : Nat) (hj : j + 1 ≤ K) (hK : 8 * K ≤ S.toNat)
    (hb : b = S - 8#64 - BitVec.ofNat 64 (8 * j)) :
    slots (S - BitVec.ofNat 64 (8 * K)) (K - 1) ⊣⊢
      slots (S - BitVec.ofNat 64 (8 * K)) (K - 1 - j) ∗ slots b j :=
  slots_split_top j (by omega) (by subst hb; bv_omega)

theorem xjd_merge {S b ra : Addr} {K : Nat} (j : Nat) (hj : j + 1 ≤ K) (hK : 8 * K ≤ S.toNat)
    (hb : b = S - 8#64 - BitVec.ofNat 64 (8 * j)) :
    slots (S - BitVec.ofNat 64 (8 * K)) (K - 1 - j) ∗ slots b j ∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) ⊢
      slots (S - BitVec.ofNat 64 (8 * K)) K := by
  iintro ⟨Hlo, Hhi, Hr⟩
  iapply (xjd_stk_ra (by omega) hK).2
  isplitl [Hlo Hhi]
  · iapply (xjd_split j hj hK hb).2; iframe
  · iapply xjd_slot $$ Hr

section calls
variable [SafeJIT.Holds fprintf_spec.Stmt]

set_option maxRecDepth 200000 in
/-- `fprintf(stderr, fs, …)`, entered with the return address `ra` at `S - 8`. -/
theorem xjd_fprintf {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra pe : Addr} {K : Nat} {pm : Perm}
    {fs : List Byte} {dqf : DFrac} {pf : Perm} {args : List (BitVec 64)} {ss : List StrR} {mr : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &fprintf#64) (h4 : (f .GPR)[4]! = S - 8#64) (hal : S.toNat % 16 = 0)
    (hK : 8 * K ≤ S.toNat) (hK1 : 197 ≤ K) (h7 : (f .GPR)[7]! = pe) (hpf : pf.r = true) (h0 : 0 ∉ fs)
    (hfs : fs.length < 2 ^ 64) (hva : ∀ R, RsaOk f 2 R → VaF R [] fs ⟨16, 48, 0⟩ args)
    (hV : FmtS fs args ss mr) (hmr : mr < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
      slots (S - BitVec.ofNat 64 (8 * K)) (K - 1) -∗ rtWorld -∗ bytesQ (f .GPR)[6]! dqf pf (fs ++ [0]) -∗
      strsAt ss -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) -∗
      (∀ f', ⌜XRet (f .GPR) (S - 8#64) ra f'⌝ -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        bytesQ (f .GPR)[6]! dqf pf (fs ++ [0]) -∗ strsAt ss -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hpe Hs HW HB HSs Hr K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HF := (rtCtx_ro.trans roImg_fmt) $$ HC
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨ho, hpe⟩, Hbn, Hd, Hcl⟩ := xjd_rtWorld_err $$ Hpe HW
  ihave ⟨Hlo, Hhi⟩ := (xjd_split (b := S - 8#64 - 1568) 196 (by omega) hK (by bv_omega)).1 $$ Hs
  have M := fprintf_spec (E := E) (Φ := Φ) (os := os) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (m := mr) (dqf := dqf) (pf := pf) (fs := fs) (dqo := .own 1) (po := rwPerm)
    (O := []) (args := args) (ss := ss) (pm := pm) (ra := ra) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl (by rw [h4]; bv_omega) hpf rfl h0 hmr hfs hpm hva ⟨mr, hV, Nat.le_refl _⟩
    (by rw [h7]; exact hpe) ho (by rw [h4]; bv_omega)
  rw [h4, h7] at M
  ihave Hr : bytesQ (S - 8#64) (.own 1) rwPerm (qword ra) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  iapply M $$ Ht HF Hhi Hos HFe HB [] HSs Hbn Hd Hr
  · simp only [argsAt]; iempintro
  iintro %f' %hx ⟨%os1, %hs1, Hhi, Hos, ⟨%fd1, %u1, %af1, %pos1, %hout1, HFe⟩, HB, -, HSs, Hbn, Hd⟩ Hr
  iapply K $$ %f' [] [Hlo Hhi Hr] [Hos HFe Hbn Hd Hcl] HB HSs
  · ipureintro; exact hx
  · iapply xjd_merge (ra := ra) (b := S - 8#64 - 1568) 196 (by omega) hK (by bv_omega)
    iframe Hlo Hhi; rw [bytesOf_qword]; iexact Hr
  · iapply Hcl $$ %os1 %fd1 %u1 %af1 %pos1 %⟨hs1, hout1⟩ Hos HFe Hbn Hd

end calls

section calls
variable [SafeJIT.Holds fputc_spec.Stmt]

set_option maxRecDepth 200000 in
/-- `fputc(c, stderr)`, entered with the return address `ra` at `S - 8`. -/
theorem xjd_fputc {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra pe : Addr} {K : Nat} {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = &fputc#64) (h4 : (f .GPR)[4]! = S - 8#64)
    (hK : 8 * K ≤ S.toNat) (hK1 : 17 ≤ K) (h6 : (f .GPR)[6]! = pe) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
      slots (S - BitVec.ofNat 64 (8 * K)) (K - 1) -∗ rtWorld -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) -∗
      (∀ f', ⌜XRet (f .GPR) (S - 8#64) ra f'⌝ -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hpe Hs HW Hr K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨ho, hpe⟩, Hbn, Hd, Hcl⟩ := xjd_rtWorld_err $$ Hpe HW
  ihave ⟨Hlo, Hhi⟩ := (xjd_split (b := S - 8#64 - 128) 16 (by omega) hK (by bv_omega)).1 $$ Hs
  have M := fputc_spec (E := E) (Φ := Φ) (os := os) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (ra := ra) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl ho
  rw [h4, h6] at M
  ihave Hr : bytesQ (S - 8#64) (.own 1) rwPerm (qword ra) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  iapply M $$ Ht Hhi Hos HFe Hr
  iintro %f' %hx ⟨%os1, %pos1, %hs1, Hhi, Hos, HFe⟩ Hr
  iapply K $$ %f' [] [Hlo Hhi Hr] [Hos HFe Hbn Hd Hcl]
  · ipureintro; exact hx
  · iapply xjd_merge (ra := ra) (b := S - 8#64 - 128) 16 (by omega) hK (by bv_omega)
    iframe Hlo Hhi; rw [bytesOf_qword]; iexact Hr
  · iapply Hcl $$ %os1 %fe %ue %ae %pos1 %⟨hs1, ho⟩ Hos HFe Hbn Hd

end calls

section calls
variable [SafeJIT.Holds fwrite_spec.Stmt]

set_option maxRecDepth 200000 in
/-- `fwrite(bs, 1, n, stderr)`, entered with the return address `ra` at `S - 8`. -/
theorem xjd_fwrite {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra pe : Addr} {K : Nat} {pm : Perm}
    {dq : DFrac} {pb : Perm} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &fwrite#64) (h4 : (f .GPR)[4]! = S - 8#64)
    (hK : 8 * K ≤ S.toNat) (hK1 : 15 ≤ K) (h1 : (f .GPR)[1]! = pe)
    (hlen : bs.length = (f .GPR)[6]!.toNat * (f .GPR)[2]!.toNat) (hpb : pb.r = true) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
      slots (S - BitVec.ofNat 64 (8 * K)) (K - 1) -∗ rtWorld -∗ bytesQ (f .GPR)[7]! dq pb bs -∗
      bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) -∗
      (∀ f', ⌜XRet (f .GPR) (S - 8#64) ra f'⌝ -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        bytesQ (f .GPR)[7]! dq pb bs -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hpe Hs HW HB Hr K
  ihave #Ht := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨ho, hpe⟩, Hbn, Hd, Hcl⟩ := xjd_rtWorld_err $$ Hpe HW
  ihave ⟨Hlo, Hhi⟩ := (xjd_split (b := S - 8#64 - 112) 14 (by omega) hK (by bv_omega)).1 $$ Hs
  have M := fwrite_spec (E := E) (Φ := Φ) (os := os) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (dq := dq) (p := pb) (bs := bs) (ra := ra) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl ho hlen hpb
  rw [h4, h1] at M
  ihave Hr : bytesQ (S - 8#64) (.own 1) rwPerm (qword ra) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  iapply M $$ Ht Hhi Hos HFe HB Hr
  iintro %f' %hx ⟨%os1, %pos1, %hs1, Hhi, Hos, HFe, HB⟩ Hr
  iapply K $$ %f' [] [Hlo Hhi Hr] [Hos HFe Hbn Hd Hcl] HB
  · ipureintro; exact hx
  · iapply xjd_merge (ra := ra) (b := S - 8#64 - 112) 14 (by omega) hK (by bv_omega)
    iframe Hlo Hhi; rw [bytesOf_qword]; iexact Hr
  · iapply Hcl $$ %os1 %fe %ue %ae %pos1 %⟨hs1, ho⟩ Hos HFe Hbn Hd

end calls

section calls
variable [SafeJIT.Holds disasm_insn_spec.Stmt]

set_option maxRecDepth 200000 in
/-- `disasm_insn(stderr, p, pc)`, entered with the return address `ra` at `S - 8`. -/
theorem xjd_disasm {E : CoPset} {Φ : Byte → IP} {f : Regs} {S ra pe p : Addr} {K nj pc : Nat} {pm : Perm}
    {fi : FnInfo}
    (hcfg : Cfg f) (hrip : f .RIP = &disasm_insn#64) (h4 : (f .GPR)[4]! = S - 8#64) (hal : S.toNat % 16 = 0)
    (hK : 8 * K ≤ S.toNat) (hK1 : diWx nj + 1 ≤ K) (h7 : (f .GPR)[7]! = pe) (h6 : (f .GPR)[6]! = p)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc) (hpcl : pc < fi.fc.len) (hd : 0 ≤ fi.fc.depthAt pc) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt p (.fn fi) -∗
      slots (S - BitVec.ofNat 64 (8 * K)) (K - 1) -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) -∗
      (∀ f', ⌜XRet (f .GPR) (S - 8#64) ra f'⌝ -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        globalsInv -∗ joinSt nj -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hpe #Ho Hs HW Hg Hj Hr K
  ihave ⟨Hlo, Hhi⟩ := (xjd_split (b := S - 8#64 - BitVec.ofNat 64 (8 * diWx nj)) (diWx nj) hK1 hK rfl).1 $$ Hs
  have M := disasm_insn_spec (E := E) (Φ := Φ) (pm := pm) (nj := nj) (p := p) (fi := fi) (pc := pc)
    (ra := ra) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (by rw [h4]; bv_omega) (by rw [h4]; bv_omega)
    h6 h2 hpcl hd
  rw [h4, h7] at M
  ihave Hr : bytesQ (S - 8#64) (.own 1) rwPerm (qword ra) $$ [Hr]
  · rw [← bytesOf_qword]; iexact Hr
  iapply M $$ HC HΦ Hpe Ho Hhi HW Hg Hj Hr
  iintro %f' %hx ⟨-, Hhi, HW, Hg, Hj⟩ Hr
  iapply K $$ %f' [] [Hlo Hhi Hr] HW Hg Hj
  · ipureintro; exact hx
  · iapply xjd_merge (ra := ra) (b := S - 8#64 - BitVec.ofNat 64 (8 * diWx nj)) (diWx nj) hK1 hK rfl
    iframe Hlo Hhi; rw [bytesOf_qword]; iexact Hr

end calls

end SafeJIT.X86.Sep
