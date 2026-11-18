import SafeJITX86.Jit.XJcIterOpUnDblU6
import SafeJITX86.Jit.XJcIterOpUnDblL
import SafeJITX86.Jit.XJcIterOpUn

/-! # `xji_case`, unary operators `NEG` … `DEC` with double feedback (`0x40d110`): `xjo14UnDbl` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xjo15_dbl_eq (op k : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.xbUnDblPre op (k : Int) >>= fun _ => Jit.storeStack Jit.RAX (k : Int) Jit.AT_DOUBLE) i s).2 =
      xjo15UnRes op k i (Jit.jexec (Jit.loadDouble 0 (k : Int)) i s).2 := by
  unfold xjo15UnRes
  by_cases h : op = 27
  · subst h
    simp [Jit.xbUnDblPre, Jit.xbUnDblOp, Jit.jexec_bind, Jit.MOVQ_RX, Jit.BTC, Jit.RAX, Jit.XMM0,
      Jit.AT_DOUBLE, Sep.Op.NEG]
  · simp [Jit.xbUnDblPre, Jit.xbUnDblOp, Jit.jexec_bind, Jit.MOVQ_RX, Jit.CVTSI2SD32, Jit.ADDSD, Jit.SUBSD,
      Jit.RAX, Jit.XMM0, Jit.XMM1, Jit.T0, Jit.R11, Jit.AT_DOUBLE, Sep.Op.NEG, Sep.Op.INC, Jit.Op.INC, h]
    split <;> rfl

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.canon_nan_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_load_double_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- **`NEG` … `DEC` with double feedback** (`0x40d110`). -/
theorem xjo14_un_dbl : xjo14UnDbl := by
  unfold xjo14UnDbl xjo14UnBr
  intro E Φ fr g os pm S p pmp fi fb n pc op d hS hsl hfb hn hop hb hd hfk hbuf hP hcfg hrip h4 h14 h13 h3
    h12 h5 h11 h1 h8 h6 h10 h15 h0
  have htl := (Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)).1
  have hg0 := (Jit.xjPreInsn_facts pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2).2.2.2.1
  have hbl := Jit.xjo5_len_le pc op d (xjcIn fi fb) n
  rw [Jit.xjo14_genInsn_un pc op d _ _ hb hfk] at hbl
  simp only at hbl
  have hs1 : opSize op = 1 := by
    simp only [opSize, opArgBytes]; rw [if_neg (by omega), if_neg (by omega)]
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  simp only [show (xjcIn fi fb).fc = fi.fc from rfl] at htl
  have hst : Jit.strategy (xjcIn fi fb) pc = Jit.S_DOUBLE := hP
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -, -, -, -, -⟩ := xjo5_fnro $$ Hfn
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, -, hpop, hdm, -, -, -, -, -, -, -, -⟩ := hi
  simp only [Int.toNat_natCast, FnCode.effect, hop] at hpop hdm
  simp only [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE, Op.JMP, Op.CALL, Op.NEW_ARRAY, Op.GET_ELEM,
    Op.SET_ELEM] at hpop
  have hd1 : 1 ≤ d := by
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)] at hpop
    simpa using hpop
  have hlen := hwf.2.1
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  have hk : d - 1 < s.stype.length := by rw [htl]; omega
  have hdk : ((d : Int) - 1) = ((d - 1 : Nat) : Int) := by omega
  by_cases h30 : op = 30
  · rw [Jit.jexec_genUnop_tonum hst h30] at hbuf hbl ⊢
    rw [hdk, Int.toNat_natCast]
    have T := xjo15_tP (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
      (S := S) (p := p) (pc := pc) (op := op) (k := d - 1) (fi := fi) (s := s) hS hsl hcfg hrip h4 h14 h13 h3
      (by rw [hs1]; exact h12) h5 h10 h1 h8 h30 (by omega) hk (by omega) hg0 (by omega)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  · rw [Jit.jexec_genUnop_dbl hst h30] at hbuf hbl ⊢
    rw [hdk, xjo15_dbl_eq]
    have T := xjo15_L (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
      (S := S) (p := p) (pc := pc) (op := op) (k := d - 1) (fi := fi) (s := s) hS hsl hcfg hrip h4 h14 h13 h3
      (by rw [hs1]; exact h12) h5 h10 (by omega) h30 hk (by omega) (by omega)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
