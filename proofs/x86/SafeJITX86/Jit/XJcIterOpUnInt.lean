import SafeJITX86.Jit.XJcIterOpUnIH

/-! # `xji_case`, unary operators with int feedback (`S_INT`, `0x410ca2`)

`load_stack(j, RAX, k)`, `guard_int(j, RAX, k)`, then the per-operator paths `BNOT` (`0x41127a`),
`TONUM`/`INC`/`DEC` (`0x411230`), `NEG` (`0x411113`) and `NOT` (`0x410d05`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xjo14_uq_pre (op k t : Nat) (i : JIn) (s : JS) :
    (jexec (xbUnIntPre op (k : Int) >>= fun _ => storeStack RAX (k : Int) t) i s).2 =
      (jexec (xbUnIntOp op >>= fun _ => storeStack RAX (k : Int) t) i
        (jexec (guardInt 0 (k : Int)) i
          (jexec (emit 0 1 0x8b 0 true 3 (((i.fc.nlocals : Int) + (k : Int)) * 8)) i s).2).2).2 := by
  simp only [xbUnIntPre, bind_assoc, jexec_bind, loadStack, stackOff, LOAD, jexec_read, jexec_pure]
  rfl

theorem xjo14_uq_not (k : Nat) (i : JIn) (s : JS) :
    (jexec (xbUnIntOp 28 >>= fun _ => storeStack RAX (k : Int) (if 28 = Op.NOT then AT_BOOL else AT_INT)) i s).2 =
      (jexec (setBool 4 >>= fun _ => storeStack RAX (k : Int) AT_BOOL) i
        (jexec (emit 0 0 0x85 0 false 0 0) i s).2).2 := by
  simp only [xbUnIntOp, Op.NOT, if_true, bind_assoc, jexec_bind]; rfl

theorem xjo14_uq_bnot (k : Nat) (i : JIn) (s : JS) :
    (jexec (xbUnIntOp 29 >>= fun _ => storeStack RAX (k : Int) (if 29 = Op.NOT then AT_BOOL else AT_INT)) i s).2 =
      (jexec (boxInt RAX >>= fun _ => storeStack RAX (k : Int) AT_INT) i
        (jexec (emit 0 0 0xf7 2 false 0 0) i s).2).2 := by
  simp only [xbUnIntOp, xbUnIntCore, bind_assoc, jexec_bind]; rfl

theorem xjo14_uq_neg (k : Nat) (i : JIn) (s : JS) :
    (jexec (xbUnIntOp 27 >>= fun _ => storeStack RAX (k : Int) (if 27 = Op.NOT then AT_BOOL else AT_INT)) i s).2 =
      (jexec (deoptIf (some 0) >>= fun _ => boxInt RAX >>= fun _ => storeStack RAX (k : Int) AT_INT) i
        (jexec (emit 0 0 0xf7 3 false 0 0) i
          (jexec (deoptIf (some 4)) i (jexec (emit 0 0 0x85 0 false 0 0) i s).2).2).2).2 := by
  simp only [xbUnIntOp, xbUnIntCore, bind_assoc, jexec_bind]; rfl

theorem xjo14_uq_id (op k : Nat) (hop : op = 30 ∨ op = 31 ∨ op = 32) (i : JIn) (s : JS) :
    (jexec (xbUnIntOp op >>= fun _ => storeStack RAX (k : Int) (if op = Op.NOT then AT_BOOL else AT_INT)) i s).2 =
      (jexec (xbUnIntCore op >>= fun _ => boxInt RAX >>= fun _ => storeStack RAX (k : Int) AT_INT) i s).2 := by
  rcases hop with rfl | rfl | rfl <;> simp only [xbUnIntOp, bind_assoc, jexec_bind] <;> rfl

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjo14UqCode : List Byte :=
  [0x41, 0x8b, 0x40, 0x14, 0x44, 0x89, 0x54, 0x24, 0x10, 0x45, 0x31, 0xc0, 0x31, 0xf6, 0x41, 0xb9,
   0x01, 0x00, 0x00, 0x00, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x44, 0x01,
   0xd8, 0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0xed, 0xb0, 0xff,
   0xff, 0x8b, 0x54, 0x24, 0x18, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0x31, 0xf6, 0xe8, 0x6d, 0xbd, 0xff,
   0xff, 0x5f, 0x41, 0x58, 0x41, 0x80, 0xff, 0x1d, 0x0f, 0x84, 0x8a, 0x05, 0x00, 0x00, 0x44, 0x8b,
   0x54, 0x24, 0x10, 0x0f, 0x87, 0x35, 0x05, 0x00, 0x00, 0x41, 0x80, 0xff, 0x1b, 0x0f, 0x84, 0x0e,
   0x04, 0x00, 0x00]

theorem xjo14_uq_code : textCode ⊢ codeAt 0x410ca2#64 xjo14UqCode := textCode_code (by decide +kernel)

/-- Opening `xjo14Fr8`: `j.fn`, the spill at `S + 8`, `m` slots below `S` and the slot at `S + 16`. -/
theorem xjo14_uq_open {S : Addr} {f : Regs} {p : Addr} {v : BitVec 32} (m : Nat) (hm : m ≤ 257) :
    xjo14Fr8 S f p v ⊢ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) ∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 v) ∗
      slots (S - BitVec.ofNat 64 (8 * m)) m ∗ slots (S + 16#64) 1 ∗
      (bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 v) -∗
        slots (S - BitVec.ofNat 64 (8 * m)) m -∗ slots (S + 16#64) 1 -∗ xjo14Fr8 S f p v) := by
  have e := slots_split_top (a := S - 2056#64) (b := S - BitVec.ofNat 64 (8 * m)) (k := 257) m hm
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega)
  have e3 := slots_split (a := S + 16#64) (b := S + 24#64) 1 9 (by bv_omega)
  unfold xjo14Fr8 xjcFr1
  iintro ⟨H8, Hy, H16, Hs, Hp, Hr⟩
  ihave ⟨Hs1, Hs2⟩ := e.1 $$ Hs
  ihave ⟨H16a, H16b⟩ := e3.1 $$ H16
  rw [ptsN_eq_bytes]
  iframe Hs2 Hp H8 H16a
  iintro Hp H8 Hs2 H16a
  iframe H8 Hy
  isplitl [H16a H16b]
  · iapply e3.2; iframe
  isplitl [Hs1 Hs2]
  · iapply e.2; iframe
  iframe

theorem xjo14_uq_relay {S : Addr} {wa wb wc : BitVec 64} :
    slots (S - 376#64) 44 ∗ bytesAt (S - 24#64) rwPerm (bytesOf 8 wa) ∗
      bytesAt (S - 16#64) rwPerm (bytesOf 8 wb) ∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 wc) ⊢
      slots (S - 376#64) 47 := by
  iintro ⟨H44, Ha, Hb, Hc⟩
  ihave Ha := xjo5_uncell $$ Ha
  ihave Hb := xjo5_uncell $$ Hb
  ihave Hc := xjo5_uncell $$ Hc
  rw [show S - 16#64 = S - 24#64 + 8#64 by bv_omega, show S - 8#64 = S - 24#64 + 16#64 by bv_omega]
  ihave H3 := xjo5_slots3 (a := S - 24#64) $$ [Ha Hb Hc]
  · iframe
  iapply (slots_split (a := S - 376#64) (b := S - 24#64) 44 3 (by bv_omega)).2
  iframe

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.box_int_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.aluI8_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.set_bool_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_int_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- **`NEG` … `DEC` with `S_INT`** (`0x410ca2`). -/
theorem xjo14_un_int : xjo14UnInt := by
  unfold xjo14UnInt xjo14UnBr
  intro E Φ fr g os pm S p pmp fi fb n pc op d hS hsl hfb hn hop hb hd hfk hbuf hP hcfg hrip h4 h14 h13
    h3 h12 h5 h11 h1 h8 h6 h10 h15 h0
  have htl := (Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n))
  rw [Jit.jexec_genUnop_int hP] at hbuf ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  have hs1 : opSize op = 1 := by
    simp only [opSize, opArgBytes]; rw [if_neg (by omega), if_neg (by omega)]
  have h12' : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op) := by rw [hs1]; exact h12
  clear h12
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
  have hdk : ((d : Int) - 1) = ((d - 1 : Nat) : Int) := by omega
  rw [hdk, Jit.xjo14_uq_pre] at hbuf ⊢
  simp only [show (xjcIn fi fb).fc = fi.fc from rfl] at hbuf ⊢
  have hl2 := Nat.lt_of_le_of_lt ((Jit.XAp.bind (Jit.xap_xbUnIntOp op) fun _ => Jit.xap_storeStack _ _ _)
    (xjcIn fi fb) _).len hbuf
  have hl1 := (Jit.xap_guardInt 0 ((d - 1 : Nat) : Int) (xjcIn fi fb)
    (Jit.jexec (Jit.emit 0 1 0x8b 0 true 3 (((fi.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8))
      (xjcIn fi fb) s).2).len
  have hl0 := (Jit.xap_emit 0 1 0x8b 0 true 3 (((fi.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8)
    (xjcIn fi fb) s).len
  have htl1 := Jit.xji_TL_jexec (Jit.XJiTL.emit_spec 0 1 0x8b 0 true 3
    (((fi.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8)) (xjcIn fi fb) s htl
  have htl2 := Jit.xji_TL_jexec (Jit.XJiTL.guardInt_spec 0 ((d - 1 : Nat) : Int)) (xjcIn fi fb) _ htl1
  have hkS2 : d - 1 < (Jit.jexec (Jit.guardInt 0 ((d - 1 : Nat) : Int)) (xjcIn fi fb)
      (Jit.jexec (Jit.emit 0 1 0x8b 0 true 3 (((fi.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8))
        (xjcIn fi fb) s).2).2.stype.length := by
    rw [htl2.1]; show d - 1 < fi.fc.maxStack; omega
  have hkS1 : d - 1 < (Jit.jexec (Jit.emit 0 1 0x8b 0 true 3 (((fi.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8))
        (xjcIn fi fb) s).2.stype.length := by
    rw [htl1.1]; show d - 1 < fi.fc.maxStack; omega
  clear htl htl1 htl2 hbuf
  generalize hs1e : (Jit.jexec (Jit.emit 0 1 0x8b 0 true 3 (((fi.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8))
        (xjcIn fi fb) s).2 = s1 at *
  ihave #Hc := (rtCtx_text.trans xjo14_uq_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, H8, Hs, H16, Kfr⟩ := xjo14_uq_open 47 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 47) = 376#64 from rfl]
  ihave ⟨%x16, %y16, Hx16, Hy16⟩ := xji_sl4 $$ H16
  have L := xjo5_lay (S := S) 47 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [h8]
  all_goals try pside
  have g10 : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h10]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hx16 writes (bytesOf 4 (BitVec.ofNat 32 op))
  all_goals try rw [h4]
  all_goals try rw [g10]
  all_goals try xji_side
  have t0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 fi.fc.nlocals := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have t11 : (f .GPR)[11]!.setWidth 32 = BitVec.ofNat 32 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h11]
    apply BitVec.eq_of_toNat_eq; simp
  have hs4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have e0 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.nlocals := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact t0
  have g11 : gpr32 f 11 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact t11
  xstep Hc
  have g0' : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g0, g11]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g0']
    exact xjo14_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hs4]
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x410cd3#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G1[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) := by
    rw [show ((fi.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8 = (((fi.fc.nlocals + (d - 1)) * 8 : Nat) : Int) by
      omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)) (rm := 3)
    (disp := ((fi.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  rw [hs1e]
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G1[i]! := fun i hi => (hk3 i hi).trans (hk1 i hi)
  have h4' : (f3 .GPR)[4]! = S - 16#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h43 M
  xjo14_clear_stale
  have U := xjo5_unlay (S := S) 47 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 47 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  ihave Hs44 := (slots_split (a := S - 376#64) (b := S - 248#64) 16 28 (by bv_omega)).2 $$ [Hs0 Hs28]
  · iframe
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with H8 (v := BitVec.ofNat 32 (d - 1))
  all_goals try (rw [h4', show S - 16#64 + 24#64 = S + 8#64 by bv_omega])
  all_goals try pside
  xstep Hc
  xstep Hc
  have e3 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']; bv_omega
  generalize hG4 : f .GPR = G4 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x410ce3#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra3)
  all_goals try (rw [hs8])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (d - 1) := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G1[i]! := by
    intro i hi
    have := hk3' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e3, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xh_guard_int_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (pmp := pmp) (i := xjcIn fi fb) (s := s1) (r := 0) (k := d - 1)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by decide) hkS1 (by omega)
  rw [h4c, show S - 24#64 - 352 = S - 376#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs44 Hos Hst Ha
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs44, Hos, Hst⟩ Ha
  subst hra3
  generalize hs2e : (Jit.jexec (Jit.guardInt 0 ((d - 1 : Nat) : Int)) (xjcIn fi fb) s1).2 = s2 at *
  ihave Ha := xji_slot $$ Ha
  ihave ⟨%wa, Ha⟩ := xjo5_cell $$ Ha
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G1[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S - 16#64 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c hs8 e3 hcfg hrip h42 M hk3'
  xjo14_clear_stale
  generalize hG5 : f2 .GPR = G5 at *
  xstep Hc with Hb (v := wb)
  all_goals try (rw [h4'])
  all_goals try pside
  xstep Hc with Hcc (v := wc)
  all_goals try (rw [h4'])
  all_goals try (rw [show S - 16#64 + 8 = S - 8#64 by bv_omega])
  all_goals try pside
  xstep Hc
  xstep Hc
  have v : ∀ i ∈ calleeSaved, G5[i]! = G0[i]! := by
    intro i hi; rw [hk2' i hi, e0]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have v15 : G5[15]! = BitVec.ofNat 64 op := (v 15 (by simp [calleeSaved])).trans h15
  rw [v15] at hrip hzf hcf
  have r4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  have rcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi; rw [← v i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have r14 : (f .GPR)[14]! = p := (rcs 14 (by simp [calleeSaved])).trans h14
  have r13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := (rcs 13 (by simp [calleeSaved])).trans h13
  have r3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := (rcs 3 (by simp [calleeSaved])).trans h3
  have r12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op) := (rcs 12 (by simp [calleeSaved])).trans h12'
  have r5 : (f .GPR)[5]! = BitVec.ofNat 64 (d - 1) := (rcs 5 (by simp [calleeSaved])).trans h5
  have r15 : (f .GPR)[15]! = BitVec.ofNat 64 op := (rcs 15 (by simp [calleeSaved])).trans h15
  have hkn : fi.fc.nlocals + (d - 1) < 2 ^ 20 := by omega
  ihave Hs := xjo14_uq_relay $$ [Hs44 Ha Hb Hcc]
  · iframe
  by_cases h29 : op = 29
  · subst h29
    rw [if_pos (by decide)] at hrip
    ihave H16 := xji_sl4c (a := S + 16#64) $$ [Hx16 Hy16]
    · iframe Hx16; iexact Hy16
    ihave Hfr := Kfr $$ Hp H8 Hs H16
    rw [Jit.xjo14_uq_bnot]
    have T := xjo14_ui_bn (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
      (op := 29) (S := S) (p := p) (pc := pc) (k := d - 1) (fi := fi) (s := s2) hS hsl hcfg hrip r4 r14 r13 r3
      r12 r5 hkS2 hkn (by omega)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  rw [if_neg (by rcases (show op = 27 ∨ op = 28 ∨ op = 30 ∨ op = 31 ∨ op = 32 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> decide)] at hrip
  have eG := hgpr
  generalize hG6 : f .GPR = G6 at *
  xstep Hc with Hx16 (v := BitVec.ofNat 32 op)
  all_goals try (rw [r4])
  all_goals try pside
  ihave H16 := xji_sl4c (a := S + 16#64) $$ [Hx16 Hy16]
  · iframe Hx16; iexact Hy16
  ihave Hfr := Kfr $$ Hp H8 Hs H16
  xstep Hc
  have s10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have sk : ∀ i, i ≠ 10 → (f .GPR)[i]! = G6[i]! := by
    intro i hi; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  by_cases h30 : 30 ≤ op
  · have hop3 : op = 30 ∨ op = 31 ∨ op = 32 := by omega
    rw [if_pos (by rcases hop3 with rfl | rfl | rfl <;> decide)] at hrip
    rw [Jit.xjo14_uq_id op (d - 1) hop3]
    have T := xjo14_ui_id (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
      (op := op) (S := S) (p := p) (pc := pc) (k := d - 1) (fi := fi) (s := s2) hS hsl hcfg hrip
      (by rw [sk 4 (by decide)]; exact r4) (by rw [sk 14 (by decide)]; exact r14)
      (by rw [sk 13 (by decide)]; exact r13) (by rw [sk 3 (by decide)]; exact r3)
      (by rw [sk 12 (by decide)]; exact r12) (by rw [sk 5 (by decide)]; exact r5)
      (by rw [sk 15 (by decide), r15]; apply BitVec.eq_of_toNat_eq; simp) s10 hop3 hkS2 hkn (by omega)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  have hop2 : op = 27 ∨ op = 28 := by omega
  rw [if_neg (by rcases hop2 with rfl | rfl <;> decide)] at hrip
  have q15 : (f .GPR)[15]! = BitVec.ofNat 64 op := by rw [sk 15 (by decide)]; exact r15
  generalize hG7 : f .GPR = G7 at *
  xstep Hc
  xstep Hc
  rw [q15] at hrip
  have tk : ∀ i : Nat, (f .GPR)[i]! = G7[i]! := by intro i; rw [hgpr]
  rcases hop2 with rfl | rfl
  · rw [if_pos (by decide)] at hrip
    rw [Jit.xjo14_uq_neg]
    have T := xjo14_ui_ng1 (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
      (op := 27) (S := S) (p := p) (pc := pc) (k := d - 1) (fi := fi) (s := s2) hS hsl hcfg hrip
      (by rw [tk, sk 4 (by decide)]; exact r4) (by rw [tk, sk 14 (by decide)]; exact r14)
      (by rw [tk, sk 13 (by decide)]; exact r13) (by rw [tk, sk 3 (by decide)]; exact r3)
      (by rw [tk, sk 12 (by decide)]; exact r12) (by rw [tk, sk 5 (by decide)]; exact r5)
      hkS2 hkn (by omega)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  · rw [if_neg (by decide)] at hrip
    rw [Jit.xjo14_uq_not]
    have T := xjo14_ui_nt (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb)
      (op := 28) (S := S) (p := p) (pc := pc) (k := d - 1) (fi := fi) (s := s2) hS hsl hcfg hrip
      (by rw [tk, sk 4 (by decide)]; exact r4) (by rw [tk, sk 14 (by decide)]; exact r14)
      (by rw [tk, sk 13 (by decide)]; exact r13) (by rw [tk, sk 3 (by decide)]; exact r3)
      (by rw [tk, sk 12 (by decide)]; exact r12) (by rw [tk, sk 5 (by decide)]; exact r5)
      hkS2 hkn (by omega)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
