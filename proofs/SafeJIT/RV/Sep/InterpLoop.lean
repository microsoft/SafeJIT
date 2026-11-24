/-
The interpreter's dispatch at `40004834` and its loop.
-/
import SafeJIT.RV.Sep.Intf.InterpLoop
import SafeJIT.RV.Sep.Intf.InterpJmp
import SafeJIT.RV.Sep.Intf.InterpArr
import SafeJIT.RV.Sep.Intf.InterpElem
import SafeJIT.RV.Sep.Intf.InterpProp

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.op_bin.Stmt]
variable [Holds SafeJIT.Sep.op_call.Stmt]
variable [Holds SafeJIT.Sep.op_const.Stmt]
variable [Holds SafeJIT.Sep.op_dup.Stmt]
variable [Holds SafeJIT.Sep.op_dup2.Stmt]
variable [Holds SafeJIT.Sep.op_get_global.Stmt]
variable [Holds SafeJIT.Sep.op_get_local.Stmt]
variable [Holds SafeJIT.Sep.op_getelem.Stmt]
variable [Holds SafeJIT.Sep.op_getlen.Stmt]
variable [Holds SafeJIT.Sep.op_jif.Stmt]
variable [Holds SafeJIT.Sep.op_jmp.Stmt]
variable [Holds SafeJIT.Sep.op_newarr.Stmt]
variable [Holds SafeJIT.Sep.op_pop.Stmt]
variable [Holds SafeJIT.Sep.op_prop.Stmt]
variable [Holds SafeJIT.Sep.op_return.Stmt]
variable [Holds SafeJIT.Sep.op_set_global.Stmt]
variable [Holds SafeJIT.Sep.op_set_local.Stmt]
variable [Holds SafeJIT.Sep.op_setelem.Stmt]
variable [Holds SafeJIT.Sep.op_unop.Stmt]
variable [HG : HeapGS]

/-- `vm_call`'s dispatch table at `4000fac8`, indexed by opcode. -/
def dispTbl : Nat → BitVec 32
  | 0 => &vm_call_body+0x454#32 | 1 => &vm_call_body+0x43c#32 | 2 => &vm_call_body+0x444#32 | 3 => &vm_call_body+0x50c#32
  | 4 => &vm_call_body+0x4e4#32 | 5 => &vm_call_body+0x41c#32 | 6 => &vm_call_body+0x4b4#32 | 7 => &vm_call_body+0x524#32
  | 27 | 28 | 29 | 30 | 31 | 32 => &vm_call_body+0x2b8#32
  | 33 => &vm_call_body+0x580#32 | 34 | 35 => &vm_call_body+0x330#32 | 36 => &vm_call_body+0x554#32 | 37 => &vm_call_body+0x6d4#32
  | 38 => &vm_call_body+0x6a0#32 | 39 => &vm_call_body+0x65c#32 | 40 => &vm_call_body+0x60c#32 | 41 => &vm_call_body+0x480#32
  | _ => &vm_call_body+0x200#32

omit G HG in
theorem dispTbl_img : (postText.drop 7044).take (tblB dispTbl 42).length = tblB dispTbl 42 := by
  decide +kernel

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

omit G HG in
theorem disp_byte {b : Byte} (h : b.toNat < 42) :
    (y25 : BitVec 64) → y25 = 41#64 → ¬ (y25 < BitVec.setWidth 64 b) := by
  intro y25 e; subst e; rw [BitVec.lt_def]; simp; omega

omit G HG in
theorem disp_byte' {b : Byte} (h : 42 ≤ b.toNat) :
    (y25 : BitVec 64) → y25 = 41#64 → y25 < BitVec.setWidth 64 b := by
  intro y25 e; subst e; rw [BitVec.lt_def]; simp; omega

omit G HG in
theorem disp_sext (b : Byte) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b)) = BitVec.setWidth 64 b := by
  bv_decide

omit G HG in
theorem disp_ofNat (b : Byte) : BitVec.setWidth 64 b = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq; simp
omit G HG in
theorem disp_shl (n : Nat) (h : n < 256) (C : BitVec 64) :
    C + BitVec.ofNat 64 n <<< 2#6 = C + BitVec.ofNat 64 (4 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem disp_ds {y : Nat → BitVec 64} {pc sl : Nat} (hrs : RS x y fi p a pc sl) (v : BitVec 64) :
    DS x (updX (updX (updX (updX y 13 (fi.codeP + BitVec.ofNat 64 pc)) 15
      (BitVec.setWidth 64 (fi.fc.code.getD pc 0))) 8 (BitVec.setWidth 64 (fi.fc.code.getD pc 0))) 14 v)
      fi p a pc sl := by
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hrs
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    (try simp (config := {decide := true}) only [updX, ite_false, ite_true]) <;>
    (try assumption)
  · lclob h4
  · rw [disp_ofNat]; rfl

omit G HG in
theorem disp_ds3 {y : Nat → BitVec 64} {pc sl : Nat} (hrs : RS x y fi p a pc sl) :
    DS x (updX (updX (updX y 13 (fi.codeP + BitVec.ofNat 64 pc)) 15
      (BitVec.setWidth 64 (fi.fc.code.getD pc 0))) 8 (BitVec.setWidth 64 (fi.fc.code.getD pc 0)))
      fi p a pc sl := by
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hrs
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    (try simp (config := {decide := true}) only [updX, ite_false, ite_true]) <;>
    (try assumption)
  · lclob h4
  · rw [disp_ofNat]; rfl

/-- Jump to an opcode handler through the dispatch table. -/
theorem run_disp {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (h15 : y 15 = BitVec.ofNat 64 (fi.fc.byte pc)) (hop : fi.fc.byte pc < 42) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨BitVec.signExtend 64 (dispTbl (fi.fc.byte pc)) &&& 18446744073709551614#64, y, g⟩)
        {{ Φ }} := by
  iintro #HR IH Hs
  generalize hk : fi.fc.byte pc = k at hop h15 ⊢
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show BitVec.signExtend 64 (dispTbl 0) &&& 18446744073709551614#64 = &vm_call_body+0x454#64 by decide]
    iapply op_const hfx hds hg (by rw [hk]; rfl) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 1) &&& 18446744073709551614#64 = &vm_call_body+0x43c#64 by decide]
    iapply op_pop hfx hds hg (by rw [hk]; rfl) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 2) &&& 18446744073709551614#64 = &vm_call_body+0x444#64 by decide]
    iapply op_dup hfx hds hg (by rw [hk]; rfl) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 3) &&& 18446744073709551614#64 = &vm_call_body+0x50c#64 by decide]
    iapply op_dup2 hfx hds hg (by rw [hk]; rfl) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 4) &&& 18446744073709551614#64 = &vm_call_body+0x4e4#64 by decide]
    iapply op_get_local hfx hds hg (by rw [hk]; rfl) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 5) &&& 18446744073709551614#64 = &vm_call_body+0x41c#64 by decide]
    iapply op_set_local hfx hds hg (by rw [hk]; rfl) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 6) &&& 18446744073709551614#64 = &vm_call_body+0x4b4#64 by decide]
    iapply op_get_global hfx hds hg (by rw [hk]; rfl) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 7) &&& 18446744073709551614#64 = &vm_call_body+0x524#64 by decide]
    iapply op_set_global hfx hds hg (by rw [hk]; rfl) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 8) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 9) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 10) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 11) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 12) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 13) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 14) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 15) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 16) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 17) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 18) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 19) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 20) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 21) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 22) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 23) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 24) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 25) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 26) &&& 18446744073709551614#64 = &vm_call_body+0x200#64 by decide]
    iapply op_bin hfx hxf hds hg (by omega) (by rw [h15, hk]) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 27) &&& 18446744073709551614#64 = &vm_call_body+0x2b8#64 by decide]
    iapply op_unop hfx hxf hds hg (by omega) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 28) &&& 18446744073709551614#64 = &vm_call_body+0x2b8#64 by decide]
    iapply op_unop hfx hxf hds hg (by omega) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 29) &&& 18446744073709551614#64 = &vm_call_body+0x2b8#64 by decide]
    iapply op_unop hfx hxf hds hg (by omega) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 30) &&& 18446744073709551614#64 = &vm_call_body+0x2b8#64 by decide]
    iapply op_unop hfx hxf hds hg (by omega) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 31) &&& 18446744073709551614#64 = &vm_call_body+0x2b8#64 by decide]
    iapply op_unop hfx hxf hds hg (by omega) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 32) &&& 18446744073709551614#64 = &vm_call_body+0x2b8#64 by decide]
    iapply op_unop hfx hxf hds hg (by omega) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 33) &&& 18446744073709551614#64 = &vm_call_body+0x580#64 by decide]
    iapply op_jmp hfx hxf hds hg (by rw [hk]; rfl) hx0 hx3 hxa $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 34) &&& 18446744073709551614#64 = &vm_call_body+0x330#64 by decide]
    iapply op_jif hfx hxf hds hg (by omega) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 35) &&& 18446744073709551614#64 = &vm_call_body+0x330#64 by decide]
    iapply op_jif hfx hxf hds hg (by omega) $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 36) &&& 18446744073709551614#64 = &vm_call_body+0x554#64 by decide]
    iapply op_call hfx hxf hds hg hk hxa $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 37) &&& 18446744073709551614#64 = &vm_call_body+0x6d4#64 by decide]
    iclear IH; iapply op_return hfx hxf hds hg (by rw [hk]; rfl) hx0 hx3 hxa $$ HR Hs
  · rw [show BitVec.signExtend 64 (dispTbl 38) &&& 18446744073709551614#64 = &vm_call_body+0x6a0#64 by decide]
    iapply op_newarr hfx hxf hds hg hk $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 39) &&& 18446744073709551614#64 = &vm_call_body+0x65c#64 by decide]
    iapply op_getelem hfx hxf hds hg hk $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 40) &&& 18446744073709551614#64 = &vm_call_body+0x60c#64 by decide]
    iapply op_setelem hfx hxf hds hg hk $$ HR IH Hs
  · rw [show BitVec.signExtend 64 (dispTbl 41) &&& 18446744073709551614#64 = &vm_call_body+0x480#64 by decide]
    iapply op_getlen hfx hxf hds hg hk $$ HR IH Hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- One step of the interpreter loop: dispatch on the opcode at `pc`. -/
theorem run_step {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hrs : RS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x1e0#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hs⟩
  ihave Hs := rsRes_intro hs $$ Hs
  have hd := hs.2.1
  have hpc := depth_pc hd
  have hop45 : fi.fc.byte pc < 45 := (wf_at hfx.wf hd).1
  ihave ⟨#HC, -, -, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, -, -, HI⟩ := rtCtx_open $$ HC
  ihave #Hb := code_cell (i := pc) hpc $$ Ho
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := id hrs
  by_cases hop : fi.fc.byte pc < 42
  rotate_left
  · -- the property instructions, outside the table
    sl_step Hc
    sl_step Hc with Hb
    try any_goals (rw [h26, h22]; try bv_omega)
    sl_step Hc
    sl_step Hc
    rw [if_pos (disp_byte' (b := fi.fc.code.getD pc 0) (by unfold FnCode.byte at hop; omega) _ h25)]
    simp only [disp_sext]
    iapply op_prop hfx hxf (disp_ds3 hrs) hg (by omega) hop45 $$ HR IH Hs
  ihave HT := roImg_bytes (pm := pm) 7044 _ dispTbl_img (by decide) $$ HI
  ihave ⟨Ht, -⟩ := tbl_rd dispTbl 42 _ hop (&_etext#64 + BitVec.ofNat 64 7044)
    (&op_operand_bytes+0xb4#64 + BitVec.ofNat 64 (4 * fi.fc.byte pc)) (by bv_omega) $$ HT
  sl_step Hc
  sl_step Hc with Hb
  try any_goals (rw [h26, h22]; try bv_omega)
  sl_step Hc
  sl_step Hc
  have hb := disp_byte (b := fi.fc.code.getD pc 0) hop _ h25
  rw [if_neg hb]; simp only [disp_sext]
  sl_step Hc
  sl_step Hc
  sl_step Hc with Ht
  try any_goals (rw [h24, disp_ofNat]; try bv_omega)
  sl_step Hc
  iapply run_disp hfx hxf (disp_ds hrs _) hg hx0 hx3 hxa
    (by simp (config := {decide := true}) only [updX, ite_false, ite_true]; rw [disp_ofNat]; rfl) hop $$ HR IH Hs
  exact disp_shl _ (fi.fc.code.getD pc 0).isLt _

spec_holds run_loop := by
  iintro #HR
  iloeb as IH
  iapply runLoop_intro
  iintro %HG1 #T
  ihave #HR1 := rcx_epoch (HG := HG) (HG1 := HG1) $$ T HR
  ihave IH1 := runLoop_epochL (HG := HG) (HG1 := HG1) $$ T IH
  unfold runLoopAt
  iintro %y %g %pc %ls %st %n %⟨hrs, hg⟩ Hs
  iapply run_step (HG := HG1) (n := n) hfx hxf hrs hg hx0 hx3 hxa $$ HR1 IH1 Hs

end run

end SafeJIT.Sep
