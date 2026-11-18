import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntD10
import SafeJITX86.Jit.XStart

/-! # The entry of `jit_compile`, part D: composition (`xje_cd`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

/-- The prologue's bytes as the segments emit them. -/
abbrev xjd7Pro : List Byte :=
  (Jit.savedRegs.map Jit.xjPushB).flatten ++ Jit.emitB 0 1 0x83 5 false 4 0 ++
    [8] ++ Jit.emitB 0 1 0x89 7 false 5 0 ++ Jit.emitB 0 1 0x8b 3 true 7 8 ++
    Jit.liB 14 (0xfff9000000000000#64).toInt ++ Jit.liB 15 (0xfffa000000000000#64).toInt ++
    Jit.liB 13 0x413a20 ++ Jit.liB 12 0x42a320 ++ Jit.emitB 0 0 0xff 4 false 6 0

/-- … then the deopt exit. -/
abbrev xjd7Deo : List Byte :=
  xjd7Pro ++ Jit.emitB 0 0 0x89 0 true 5 16 ++ Jit.emitB 0 0 0x89 1 true 5 20 ++ Jit.liB 0 1

theorem xjd7_pro (fi : FnInfo) (fb : List Byte) : xjd7Pro = Jit.xjProB (xjcIn fi fb) := by
  unfold Jit.xjProB; dsimp only [xjcIn]; decide +kernel

theorem xjd7_deo : xjd7Deo.length = xjd7Pro.length + Jit.xjDeoptB.length := by decide +kernel

theorem xjd7_buf' (fi : FnInfo) (fb : List Byte) :
    Jit.xjProB (xjcIn fi fb) ++ Jit.xjDeoptB ++ Jit.xjEpiB =
      xjd7Deo ++ Jit.emitB 0 1 0x83 0 false 4 0 ++ [8] ++ xjd7Pops ++ [0xc3] := by
  rw [← xjd7_pro fi fb]; decide +kernel

theorem xjd7_stq (fi : FnInfo) (fb : List Byte) :
    Jit.xjStart (xjcIn fi fb) = { xjePushed (xjcIn fi fb) with
      buf := xjd7Deo ++ Jit.emitB 0 1 0x83 0 false 4 0 ++ [8] ++ xjd7Pops ++ [0xc3],
      deoptExit := xjd7Pro.length, epilogue := xjd7Deo.length } := by
  rw [Jit.xjStart_eq, xjd7_buf' fi fb, xjd7_deo, xjd7_pro fi fb]
  unfold xjePushed; rw [Jit.jexec_forgetAll]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

omit HG in
theorem xjd7_fnwf {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜fi.fc.CodeWF⌝ := by
  unfold fnRo; iintro ⟨%h, -⟩; ipureintro; exact h.1

omit HG in
theorem xjd7_fnlen {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.len) := by
  unfold fnRo; iintro ⟨-, -, -, -, -, H, -⟩; iexact H

variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

spec_holds xje_cd := by
  iintro #HR #HΦ #Hfn Hs H12 Hos Hst K
  ihave %hwf := xjd7_fnwf $$ Hfn
  obtain ⟨hd0, hL, -⟩ := hwf
  have hlen : 0 < fi.fc.len := Jit.xj_depthAt_nonneg (m := fi.fc) (pc := 0) (by omega)
  ihave #Hl := xjd7_fnlen $$ Hfn
  unfold xjSt xjPcMap xjDE
  icases Hst with ⟨%hfx, HB, ⟨Hpm, Hmb⟩, Hfix, ⟨Hde, Hep⟩, Hg, Hty, Hfl⟩
  have hpb : (xjePushed (xjcIn fi fb)).buf = (Jit.savedRegs.map Jit.xjPushB).flatten := rfl
  rw [hpb]
  ihave ⟨Hq, H12⟩ := (slots_split (b := S + 8#64) 1 11 (by bv_omega)).1 $$ H12
  ihave ⟨H8, H12⟩ := (slots_split (b := S + 16#64) 1 10 (by bv_omega)).1 $$ H12
  ihave ⟨H16, H12⟩ := (slots_split (b := S + 24#64) 1 9 (by bv_omega)).1 $$ H12
  iapply xjd7_sa (E := E) (Φ := Φ) ⟨hcfg, hrip, h4, h14⟩ hS hsl (by decide +kernel) $$ HR HΦ Hs Hos HB
  iintro %f1 %hf1 Hs Hos HB
  iapply xjd7_sb (E := E) (Φ := Φ) hf1 hS hsl (by decide +kernel) $$ HR HΦ Hs Hos HB
  iintro %f2 %hf2 Hs Hos HB
  iapply xjd7_sc (E := E) (Φ := Φ) hf2 hS hsl (by decide +kernel) $$ HR HΦ Hs Hos HB
  iintro %f3 %hf3 Hs Hos HB
  iapply xjd7_sd (E := E) (Φ := Φ) hf3 hS hsl (by decide +kernel) $$ HR HΦ Hs Hos HB
  iintro %f4 %hf4 Hs Hos HB
  iapply xjd7_sh (E := E) (Φ := Φ) hf4 hS hsl (by decide +kernel) $$ HR HΦ Hs Hos HB
  iintro %f5 %hf5 Hs Hos HB
  iapply xjd7_si (E := E) (Φ := Φ) hf5 hS hsl (by decide +kernel) $$ HR HΦ Hs Hos HB Hde
  iintro %f6 %hf6 Hs Hos HB Hde
  iapply xjd7_sj (E := E) (Φ := Φ) hf6 hS hsl (by decide +kernel) $$ HR HΦ Hs Hos HB
  iintro %f7 %hf7 Hs Hos HB
  iapply xjd7_sk (E := E) (Φ := Φ) hf7 hS hsl (by decide +kernel) $$ HR HΦ Hs Hos HB
  iintro %f8 %hf8 Hs Hos HB
  iapply xjd7_sl (E := E) (Φ := Φ) hf8 hS hsl (by decide +kernel) $$ HR HΦ Hs Hos HB Hep
  iintro %f9 %hf9 Hs Hos HB Hep
  obtain ⟨c9, r9, s9, p9⟩ := hf9
  iapply xjd7_sm (E := E) (Φ := Φ) c9 r9 s9 p9 hsl (by decide +kernel) $$ HR HΦ Hs Hos H16 HB
  iintro %f10 %b10 %cap10 %⟨hI10, hc1, hc2⟩ Hs Hos H16 Hpb Hlen Hcap Bc
  iapply xjd7_sn (E := E) (Φ := Φ) (n := fi.fc.len) hI10 hsl (by decide +kernel) hc1 hc2 (by decide +kernel) hlen
    (by omega) $$ HR HΦ Hl Hs Hos Hq H16 Hpm Hpb Hlen Hcap Bc
  iintro %g %hg Hs Hos Hpc H16 Hpm HB
  iapply K $$ %g %hg Hs Hpc [H8 H16 H12] Hos [HB Hpm Hmb Hfix Hde Hep Hg Hty Hfl]
  · iapply (slots_cat (b := S + 16#64) 1 10 (by bv_omega)) $$ H8
    iapply (slots_cat (b := S + 24#64) 1 9 (by bv_omega)) $$ H16 H12
  · rw [xjd7_stq fi fb]
    dsimp only
    isplitr
    · ipureintro; exact hfx
    iframe HB; iframe Hpm; iframe Hmb; iframe Hfix; iframe Hde; iframe Hep; iframe Hg; iframe Hty; iexact Hfl

end SafeJIT.X86.Sep
