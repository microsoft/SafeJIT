import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Strat
import SafeJIT.X86.Jit.XG.Strat
import SafeJIT.X86.Jit.XG.Call
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Jit.Intf.XGenOps
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `gen_obj_op` (`src/x86_64/jit.c`): proof of `gen_obj_op_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_obj_op`, `0x40ff00`–`0x40ff53`. -/
def xgooCode : List Byte :=
  [0x48, 0x8b, 0x0f, 0x48, 0x63, 0xc6, 0x48, 0x8b, 0x49, 0x20, 0x0f, 0xb6, 0x04, 0x01, 0x83, 0xf8,
   0x2a, 0x74, 0x15, 0x83, 0xf8, 0x2b, 0x74, 0x08, 0xe9, 0xe3, 0xfc, 0xff, 0xff, 0x0f, 0x1f, 0x00,
   0xe9, 0x7b, 0xfa, 0xff, 0xff, 0x0f, 0x1f, 0x00, 0x48, 0x83, 0xec, 0x18, 0xbe, 0x08, 0x00, 0x00,
   0x00, 0x89, 0x54, 0x24, 0x0c, 0x48, 0x89, 0x3c, 0x24, 0xe8, 0x72, 0xcd, 0xff, 0xff, 0x8b, 0x54,
   0x24, 0x0c, 0x48, 0x8b, 0x3c, 0x24, 0x31, 0xc9, 0x31, 0xf6, 0x48, 0x83, 0xc4, 0x18, 0xe9, 0x2d,
   0xd7, 0xff, 0xff]

variable [G : EngineGS]

theorem xgooCode_code : textCode ⊢ codeAt 0x40ff00#64 xgooCode := textCode_code (by decide +kernel)

/-- Byte `i` of a read-only range, as a one-byte word. -/
theorem xq6_code_byte {a : Addr} {p : Perm} {bs : List Byte} {i : Nat} (h : i < bs.length) :
    bytesQ a .discard p bs ⊢
      bytesQ (a + BitVec.ofNat 64 i) .discard p (bytesOf 1 (bs.getD i 0 : BitVec (8 * 1))) := by
  iintro H
  ihave ⟨-, H, -⟩ := (bytesQ_get bs i a h).1 $$ H
  have e : (bytesOf 1 (bs.getD i 0 : BitVec (8 * 1))) = [bs.getD i 0] := by
    simp only [bytesOf, List.cons.injEq, and_true]
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, bytesQ_cons, bytesQ_nil]
  isplitl [H]
  · iexact H
  · iempintro

/-- The upper half of a stack slot, to be written with a 4-byte store. -/
theorem xq6_slot_hi {a : Addr} :
    (∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w) ⊢
      ∃ (lo : List Byte) (x : BitVec (8 * 4)), ⌜lo.length = 4⌝ ∗ bytesQ a (.own 1) rwPerm lo ∗
        bytesQ (a + 4#64) (.own 1) rwPerm (bytesOf 4 x) := by
  iintro ⟨%w, H⟩
  rw [ptsN_eq_bytes]
  ihave ⟨A, B⟩ := (bytesQ_split (bytesOf 8 w) 4 a).1 $$ H
  obtain ⟨x, hx⟩ := bytesOf_surj (n := 4) (bs := (bytesOf 8 w).drop 4) (by simp)
  iexists (bytesOf 8 w).take 4, x
  isplitr
  · ipureintro; simp
  iframe A
  rw [hx, bytesOf_length, show min 4 8 = 4 from rfl]
  iexact B

theorem xq6_slot_join {a : Addr} {lo : List Byte} {x : BitVec (8 * 4)} (h : lo.length = 4) :
    bytesQ a (.own 1) rwPerm lo ∗ bytesQ (a + 4#64) (.own 1) rwPerm (bytesOf 4 x) ⊢
      ∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w := by
  iintro ⟨A, B⟩
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 8) (bs := lo ++ bytesOf 4 x) (by simp [h])
  iexists w
  rw [ptsN_eq_bytes, hw]
  iapply (bytesQ_append _ _ _).2
  rw [h]
  iframe A
  iexact B


theorem xq6_cmp42 : ∀ b : BitVec 8, (BitVec.ofBool (BitVec.setWidth 32 b - 42#32 == 0) = 1#1 ↔ b.toNat = 42) := by
  decide +kernel

theorem xq6_cmp43 : ∀ b : BitVec 8, (BitVec.ofBool (BitVec.setWidth 32 b - 43#32 == 0) = 1#1 ↔ b.toNat = 43) := by
  decide +kernel

variable [SafeJIT.Holds call_helper_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]
  [SafeJIT.Holds gen_get_prop_spec.Stmt] [SafeJIT.Holds gen_set_prop_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_obj_op_spec := by
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40ff00#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hlen := e.hlen
  have hpc1 : pc < e.fi.fc.len := by unfold Sep.opSize at hpc; omega
  unfold XGSpec XGSpecR
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  rw [hsp]
  ihave #Hc := (gP_text.trans xgooCode_code) $$ HP
  -- mov (%rdi),%rcx
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [h7])
  all_goals try pside
  ihave HW := HWc $$ Hfn
  -- movslq %esi,%rax
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6, cs_sext_ofNat (by omega)] at hgpr
  -- mov 0x20(%rcx),%rcx
  ihave #Hcp := (gP_fn.trans xq6_fnRo_codeP) $$ HP
  ihave #Hcpb := (show ptsN (e.fp + 32#64) .discard rwPerm 8 e.fi.codeP ⊢
      bytesQ (e.fp + 32#64) .discard rwPerm (bytesOf 8 e.fi.codeP) by rw [ptsN_eq_bytes]) $$ Hcp
  xstep Hc with Hcpb (v := e.fi.codeP)
  all_goals try (xreg)
  all_goals try pside
  -- movzbl (%rcx,%rax,1),%eax
  ihave #Hcode := (gP_fn.trans xq6_fnRo_code) $$ HP
  ihave #Hb := xq6_code_byte (i := pc) (by exact hpc1) $$ Hcode
  xstep Hc with Hb (v := (e.fi.fc.code.getD pc 0 : BitVec (8 * 1)))
  all_goals try (xreg)
  all_goals try pside
  generalize hb : e.fi.fc.code.getD pc 0 = b at *
  have hbyte : e.i.fc.byte pc = b.toNat := by rw [e.hfc]; show (e.fi.fc.code.getD pc 0).toNat = _; rw [hb]
  -- cmp $0x2a,%eax; je
  have e0 : gpr32 f 0 = BitVec.setWidth 32 b := by
    unfold gpr32; xreg; apply BitVec.eq_of_toNat_eq; simp
  have hbyte' : e.fi.fc.byte pc = b.toNat := by rw [← e.hfc]; exact hbyte
  rw [hbyte'] at hpc hop hd
  have hm : Jit.jexec (Jit.genObjOp pc d) e.i s = Jit.jexec (if b.toNat = 42 then
      (Jit.callHelper 8 >>= fun _ => Jit.storeStack 0 d 0)
      else if b.toNat = 43 then Jit.genGetProp pc d else Jit.genSetProp pc d) e.i s := by
    unfold Jit.genObjOp; rw [← hbyte]; rfl
  rw [hm]
  xstep Hc
  xstep Hc
  rw [e0] at hrip
  split at hrip
  · rename_i hz
    have h42 := (xq6_cmp42 b).1 hz
    rw [if_pos h42]
    simp only [Jit.jexec_bind]
    have hd' : 0 ≤ d ∧ d < e.fi.fc.maxStack := by
      rw [if_pos (show b.toNat = Op.NEW_OBJECT from h42)] at hd; exact hd
    rw [hsp] at hal
    ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
    ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
    ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨S2, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ Hf
    ihave ⟨%lo, %x, %hlo, L2, Q2⟩ := xq6_slot_hi $$ S2
    rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show n - 3 = n - 4 + 1 by omega]
    ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
    -- sub $0x18,%rsp; mov $8,%esi
    xstep Hc
    rw [hsp] at hgpr
    xstep Hc
    -- mov %edx,0xc(%rsp)
    have e2 : gpr32 f 2 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h2
    rw [show (sp - 24 + 8 + 4#64 : BitVec 64) = sp - 24#64 + 12#64 by bv_omega]
    xstep Hc with Q2 writes (bytesOf 4 (BitVec.ofInt 32 d))
    all_goals try (rw [e2])
    all_goals try xgside4
    -- mov %rdi,(%rsp)
    rw [ptsN_eq_bytes 8 (sp - 24) w1]
    xstep Hc with P1 writes (bytesOf 8 Gr[7]!)
    all_goals try (rw [hsp])
    all_goals try mside
    -- call call_helper
    rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ff3e#64 := ⟨_, rfl⟩
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [hsp])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; first | rfl | (rw [hsp])
    have hce : XGC e f &call_helper#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
    ihave HS := call_helper_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s)
      hce (by omega) (show (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 8 by xreg; rfl) (by decide) (by omega)
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f6 %⟨⟨hcfg6, hrip6, h46, hk6⟩, -⟩ HW
    have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by xq6_cs
    replace hfk : ∀ i ∈ calleeSaved, (f6 .GPR)[i]! = Gr[i]! := fun i hi => by rw [hk6 i hi, hfk i hi]
    clear hgpr hcfg hrip hce hk6 h4d
    subst hra1
    have hl4 := Jit.xgrow_callHelper 8 e.i s
    generalize hs4 : (Jit.jexec (Jit.callHelper 8) e.i s).2 = s4 at *
    replace h46 : (f6 .GPR)[4]! = sp - 24 := by rw [h46]; bv_omega
    generalize hG6 : f6 .GPR = G6 at *
    -- mov 0xc(%rsp),%edx; mov (%rsp),%rdi; xor %ecx,%ecx; xor %esi,%esi; add $0x18,%rsp
    xstep Hc with Q2 (v := BitVec.ofInt 32 d)
    all_goals try (rw [h46])
    all_goals try xgside4
    xstep Hc with P1 (v := Gr[7]!)
    all_goals try (rw [h46])
    all_goals try mside
    xstep Hc
    xstep Hc
    xstep Hc
    -- jmp store_stack
    xstep Hc
    have a4 : (f6 .GPR)[4]! = sp := by xreg; rw [h46]; bv_omega
    have a7 : (f6 .GPR)[7]! = e.j := by xreg; exact h7
    have a2 : (f6 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d := by
      xreg; generalize BitVec.ofInt 32 d = x; bv_omega
    have a1 : (f6 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 := by
      xreg; first | rfl | bv_omega | bv_decide
    have a6 : (f6 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
      xreg; first | rfl | bv_omega | bv_decide
    have hcs : ∀ i ∈ calleeSaved, (f6 .GPR)[i]! = Gr[i]! := by
      intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        exact hfk _ (by decide)
    have hsp4 : (f6 .GPR)[4]! = Gr[4]! := by rw [a4, hsp]
    have hcs' : XGC e f6 &store_stack#64 := ⟨hcfg, hrip, by rw [a4]; exact hal, a7⟩
    ihave P1 := ptsN_of_bytes $$ P1
    rw [show (sp - 24#64 + 12#64 : BitVec 64) = sp - 24 + 8 + 4#64 by bv_omega]
    ihave S2 := xq6_slot_join (a := sp - 24 + 8) (x := BitVec.ofInt 32 d) hlo $$ [L2 Q2]
    · isplitl [L2]
      · iexact L2
      · iexact Q2
    try rw [show n - 4 + 1 = n - 3 by omega]
    ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s4) 3 (by omega) (by omega) $$ [HW P1 S2 P3]
    · rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl]
      iframe HW
      iapply slots_succ.2
      isplitl [P1]
      · iexists _; iexact P1
      iapply slots_succ.2
      isplitl [S2]
      · iexact S2
      iapply slots_succ.2
      isplitl [P3]
      · iexists _; iexact P3
      iapply slots_zero
    have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s4) (G0 := Gr)
      (m := Jit.storeStack 0 d 0) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
      (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack 0 d 0) e.i s4).2))
      hsp4 hcs hpm
    rw [hsp] at T
    ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f6) (s := s4) (rs := 0)
      (k := d) (t := 0) hcs' (by omega) a6 a2 a1
      (by decide) hd'.1 hd'.2 (by decide) (by omega)
    iapply T $$ HS HP HW Hr Hk
    iintro %f' %_ HW
    isplitr
    · ipureintro; trivial
    iexact HW
  rename_i hz
  have h42 : ¬ b.toNat = 42 := fun h => hz ((xq6_cmp42 b).2 h)
  rw [if_neg h42]
  have e0' : gpr32 f 0 = BitVec.setWidth 32 b := by
    unfold gpr32; xreg; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  rw [e0'] at hrip
  split at hrip
  · rename_i hz
    have h43 := (xq6_cmp43 b).1 hz
    rw [if_pos h43]
    xstep Hc
    have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by xq6_cs
    have hsp4 : (f .GPR)[4]! = Gr[4]! := by xreg
    have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (G0 := Gr)
      (m := Jit.genGetProp pc d) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
      (R := fun f' => iprop(⌜noRes (Jit.jexec (Jit.genGetProp pc d) e.i s).1 f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.genGetProp pc d) e.i s).2))
      hsp4 hcs hpm
    rw [hsp] at T
    have hd' : 1 ≤ d ∧ d ≤ e.fi.fc.maxStack := by
      rw [if_neg (show ¬ b.toNat = Op.NEW_OBJECT from h42),
        if_pos (show b.toNat = Op.GET_PROP from h43)] at hd; exact hd
    ihave HS := gen_get_prop_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s) (pc := pc) (d := d)
      ⟨hcfg, hrip, by rw [hsp4]; exact hal, by xreg; exact h7⟩ hn (by xreg; exact h6) (by xreg; exact h2)
      (by rw [h43] at hpc; exact hpc) hd'.1 hd'.2 (by omega)
    iapply T $$ HS HP HW Hr Hk
    iintro %f' %_ HW
    isplitr
    · ipureintro; trivial
    iexact HW
  rename_i hz
  have h43 : ¬ b.toNat = 43 := fun h => hz ((xq6_cmp43 b).2 h)
  rw [if_neg h43]
  xstep Hc
  have h44 : b.toNat = 44 := by
    have := hop; simp only [Op.NEW_OBJECT, Op.SET_PROP] at this; omega
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by xq6_cs
  have hsp4 : (f .GPR)[4]! = Gr[4]! := by xreg
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (G0 := Gr)
    (m := Jit.genSetProp pc d) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes (Jit.jexec (Jit.genSetProp pc d) e.i s).1 f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.genSetProp pc d) e.i s).2))
    hsp4 hcs hpm
  rw [hsp] at T
  have hd' : 2 ≤ d ∧ d ≤ e.fi.fc.maxStack := by
    rw [if_neg (show ¬ b.toNat = Op.NEW_OBJECT from h42),
      if_neg (show ¬ b.toNat = Op.GET_PROP from h43)] at hd; exact hd
  ihave HS := gen_set_prop_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s) (pc := pc) (d := d)
    ⟨hcfg, hrip, by rw [hsp4]; exact hal, by xreg; exact h7⟩ hn (by xreg; exact h6) (by xreg; exact h2)
    (by rw [h44] at hpc; exact hpc) hd'.1 hd'.2 (by omega)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW
