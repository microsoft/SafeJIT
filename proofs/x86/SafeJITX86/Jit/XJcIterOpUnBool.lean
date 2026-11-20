import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpUnBoolF
import SafeJITX86.Jit.XJcIterOpUn

/-! # `xji_case`, unary operators with bool feedback (`S_BOOL`, `0x410dc1`): `xjo14_un_bool` -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_bool_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo14_un_bool : xjo14UnBool := by
  unfold xjo14UnBool xjo14UnBr
  intro E Φ fr g os pm S p pmp fi fb n pc op d hS hsl hfb hn hop hb hd hfk hbuf hP hcfg hrip h4 h14 h13
    h3 h12 h5 h11 h1 h8 h6 h10 h15 h0
  have htl := (Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)).1
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  have hs1 : opSize op = 1 := by
    simp only [opSize, opArgBytes]; rw [if_neg (by omega), if_neg (by omega)]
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
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  rw [Jit.xjo7u_model pc op d _ s hd1 hP] at hbuf ⊢
  simp only [show (xjcIn fi fb).fc = fi.fc from rfl] at hbuf ⊢
  try dsimp only at hbuf ⊢
  have hl1 := (Jit.xap_guardBool 0 ((d - 1 : Nat) : Int) (xjcIn fi fb)
    (Jit.jexec (Jit.emit 0 1 0x8b 0 true 3 (((fi.fc.nlocals + (d - 1)) * 8 : Nat) : Int)) (xjcIn fi fb) s).2).len
  simp only [Jit.jexec_emit, List.length_append] at hbuf hl1
  have hk : d - 1 < s.stype.length := by rw [htl]; show d - 1 < fi.fc.maxStack; omega
  have hkn : fi.fc.nlocals + (d - 1) < 2 ^ 20 := by omega
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo14_fr8_open 257 (by decide) $$ Hfr
  rw [show S - BitVec.ofNat 64 (8 * 257) = S - 2056#64 from rfl]
  rw [Jit.jexec_emit 0 1 0x83 6 false 0 0]
  iapply xjo7u_A (E := E) (Φ := Φ) (f := g) (V := g .GPR) (pm := pm) (S := S) (p := p) (pmp := pmp) (os := os)
    (nl := fi.fc.nlocals) (k := d - 1) (i := xjcIn fi fb) (s := s)
    ⟨hcfg, hrip, h4, fun _ _ => rfl⟩ h8 h5 hS hsl hk hkn (by omega) $$ HR HΦ Hnl Hs Hp H8 Hos Hst
  unfold xjo7uK
  iintro %f' %⟨⟨hcfg', hrip', h4', hV'⟩, h0'⟩ Hs Hp H8 Hos Hst
  ihave Hfr := Kfr $$ Hp H8 Hs
  ihave Hfr := xjo14_fr8_close $$ Hfr
  iapply K $$ %f' %⟨hcfg', h4', (hV' 14 (by decide)).trans h14, (hV' 13 (by decide)).trans h13,
    (hV' 3 (by decide)).trans h3, by rw [hV' 12 (by decide), h12, hs1], .inr (.inl ⟨hrip', h0'⟩)⟩
    Hpc Hfr Hos Hfb
  iexact Hst

end SafeJIT.X86.Sep
