import SafeJITX86.Jit.XJcIterOpUnIA
import SafeJITX86.Jit.Xh14Lemmas

/-! # `xji_case`, unary operators with int feedback: helper calls on the compiler state

`box_int`, `set_bool`, `ALUI`, `emit` and `branch_fwd` called with the return address at `s - 8`
on top of a block of slots, lifted from the code buffer (`xjBuf`) to `xjSt`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 1000000 in
theorem xjo14_ui_box [SafeJIT.Holds SafeJIT.X86.Sep.box_int_spec.Stmt]
    {V : Vector (BitVec 64) 16} {f : Regs} {os : OS} {pm : Perm} {a s ra : Addr} {n : Nat}
    {j pmp : Addr} {i : Jit.JIn} {st : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = &box_int#64) (h4 : (f .GPR)[4]! = s - 8) (hV : xpK V f)
    (hs : s - 8 = a + BitVec.ofNat 64 (8 * n)) (hn : 22 ≤ n) (hn2 : n < 64)
    (hal : s.toNat % 16 = 0) (hsl : 192 ≤ s.toNat) (h7 : (f .GPR)[7]! = j)
    (hl : st.buf.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots a n -∗ bytesAt (s - 8) rwPerm (bytesOf 8 ra) -∗
      xjOs os -∗ xjSt j pmp st -∗
      (∀ f', ⌜xpPost V s (fun r => r = ra) f'⌝ -∗
        slots a (n + 1) -∗ xjOs os -∗ xjSt j pmp (Jit.jexec (Jit.boxInt Jit.RAX) i st).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 22 := ⟨n - 22, by omega⟩
  iintro #HR #HΦ Hs Hra HW HS K
  ihave ⟨HB, HS⟩ := xjo5_st_buf $$ HS
  ihave ⟨Hs, Hf⟩ := (slots_split (b := s - 8 - 176) m 22 (by bv_omega)).1 $$ Hs
  ihave Hra : bytesAt (s - 8) rwPerm (qword ra) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  have M := box_int_spec (os := os) (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (j := j) (bs := st.buf) hcfg hrip rfl (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) h7 hl
  rw [h4] at M
  iapply M $$ HR HΦ Hf HW HB Hra
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hf, HW, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hs := slots_cat m 22 (by bv_omega) $$ Hs Hf
  ihave Hs := slots_cat (m + 22) 1 (by bv_omega) $$ Hs Hra
  have hp : xpPost V s (fun r => r = ra) f2 :=
    ⟨hcfg2, hrip2, by rw [h42]; bv_omega, fun i hi => (hk2 i hi).trans (hV i hi)⟩
  ihave HS := HS $$ %_ HB
  iapply K $$ %f2 %hp Hs HW
  rw [Jit.jexec_boxInt]
  iexact HS

set_option maxHeartbeats 1000000 in
theorem xjo14_ui_sb [SafeJIT.Holds SafeJIT.X86.Sep.set_bool_spec.Stmt]
    {V : Vector (BitVec 64) 16} {f : Regs} {os : OS} {pm : Perm} {a s ra : Addr} {n : Nat}
    {j pmp : Addr} {i : Jit.JIn} {st : Jit.JS} {cc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &set_bool#64) (h4 : (f .GPR)[4]! = s - 8) (hV : xpK V f)
    (hs : s - 8 = a + BitVec.ofNat 64 (8 * n)) (hn : 36 ≤ n) (hn2 : n < 64)
    (hal : s.toNat % 16 = 0) (hsl : 304 ≤ s.toNat) (h7 : (f .GPR)[7]! = j)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 cc) (hcc : cc < 16)
    (hl : st.buf.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots a n -∗ bytesAt (s - 8) rwPerm (bytesOf 8 ra) -∗
      xjOs os -∗ xjSt j pmp st -∗
      (∀ f', ⌜xpPost V s (fun r => r = ra) f'⌝ -∗
        slots a (n + 1) -∗ xjOs os -∗ xjSt j pmp (Jit.jexec (Jit.setBool cc) i st).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 36 := ⟨n - 36, by omega⟩
  iintro #HR #HΦ Hs Hra HW HS K
  ihave ⟨HB, HS⟩ := xjo5_st_buf $$ HS
  ihave ⟨Hs, Hf⟩ := (slots_split (b := s - 8 - 288) m 36 (by bv_omega)).1 $$ Hs
  ihave Hra : bytesAt (s - 8) rwPerm (qword ra) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  have M := set_bool_spec (os := os) (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (j := j) (bs := st.buf) (cc := cc) hcfg hrip rfl (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) h7 h6 hcc hl
  rw [h4] at M
  iapply M $$ HR HΦ Hf HW HB Hra
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hf, HW, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hs := slots_cat m 36 (by bv_omega) $$ Hs Hf
  ihave Hs := slots_cat (m + 36) 1 (by bv_omega) $$ Hs Hra
  have hp : xpPost V s (fun r => r = ra) f2 :=
    ⟨hcfg2, hrip2, by rw [h42]; bv_omega, fun i hi => (hk2 i hi).trans (hV i hi)⟩
  ihave HS := HS $$ %_ HB
  iapply K $$ %f2 %hp Hs HW
  rw [Jit.jexec_setBool]
  iexact HS

set_option maxHeartbeats 1000000 in
theorem xjo14_ui_alu [SafeJIT.Holds SafeJIT.X86.Sep.aluI8_os_spec.Stmt]
    {V : Vector (BitVec 64) 16} {f : Regs} {os : OS} {pm : Perm} {a s ra : Addr} {n : Nat}
    {j pmp : Addr} {i : Jit.JIn} {st : Jit.JS} {op w d : Nat} {imm : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &ALUI#64) (h4 : (f .GPR)[4]! = s - 8) (hV : xpK V f)
    (hs : s - 8 = a + BitVec.ofNat 64 (8 * n)) (hn : 34 ≤ n) (hn2 : n < 64)
    (hal : s.toNat % 16 = 0) (hsl : 288 ≤ s.toNat) (h7 : (f .GPR)[7]! = j)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 d)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofInt 32 imm)
    (hop : op < 16) (hw : w < 2) (hd : d < 16) (hi1 : -128 ≤ imm) (hi2 : imm < 128)
    (hl : st.buf.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots a n -∗ bytesAt (s - 8) rwPerm (bytesOf 8 ra) -∗
      xjOs os -∗ xjSt j pmp st -∗
      (∀ f', ⌜xpPost V s (fun r => r = ra) f'⌝ -∗
        slots a (n + 1) -∗ xjOs os -∗ xjSt j pmp (Jit.jexec (Jit.ALUI op w d imm) i st).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 34 := ⟨n - 34, by omega⟩
  iintro #HR #HΦ Hs Hra HW HS K
  ihave ⟨HB, HS⟩ := xjo5_st_buf $$ HS
  ihave ⟨Hs, Hf⟩ := (slots_split (b := s - 8 - 272) m 34 (by bv_omega)).1 $$ Hs
  ihave Hra : bytesAt (s - 8) rwPerm (qword ra) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  unfold xjOs
  icases HW with ⟨W1, W2, W3, W4⟩
  have M := aluI8_os_spec (os := os) (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (j := j) (bs := st.buf) hcfg hrip rfl (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) h7 h6 h2 h1 h8
    hop hw hd hi1 hi2 hl
  rw [h4] at M
  iapply M $$ HR HΦ Hf W1 W2 W3 W4 HB Hra
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hf, W1, W2, W3, W4, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hs := slots_cat m 34 (by bv_omega) $$ Hs Hf
  ihave Hs := slots_cat (m + 34) 1 (by bv_omega) $$ Hs Hra
  have hp : xpPost V s (fun r => r = ra) f2 :=
    ⟨hcfg2, hrip2, by rw [h42]; bv_omega, fun i hi => (hk2 i hi).trans (hV i hi)⟩
  ihave HS := HS $$ %_ HB
  iapply K $$ %f2 %hp Hs [W1 W2 W3 W4]
  · iframe
  rw [Jit.xjexec_ALUI8 _ _ _ _ ⟨hi1, hi2⟩]
  have e : Jit.xjAluI8B op w d imm = aluI8B op w d imm := rfl
  rw [e]
  iexact HS

set_option maxHeartbeats 1000000 in
theorem xjo14_ui_em [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
    {V : Vector (BitVec 64) 16} {f : Regs} {os : OS} {pm : Perm} {a s ra : Addr} {n : Nat}
    {wa wd : BitVec 64} {j pmp : Addr} {i : Jit.JIn} {st : Jit.JS} {pfx w opc reg rm : Nat} {mem : Bool}
    {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &emit#64) (h4 : (f .GPR)[4]! = s - 8) (hV : xpK V f)
    (hs : s - 8 = a + BitVec.ofNat 64 (8 * n)) (hn : 28 ≤ n) (hn2 : n < 64)
    (hal : s.toNat % 16 = 0) (hsl : 240 ≤ s.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : wa.setWidth 32 = BitVec.ofNat 32 rm) (hvd : wd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : st.buf.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots a n -∗ bytesAt (s - 8) rwPerm (bytesOf 8 ra) -∗
      bytesAt s rwPerm (bytesOf 8 wa) -∗ bytesAt (s + 8) rwPerm (bytesOf 8 wd) -∗ xjOs os -∗
      xjSt j pmp st -∗
      (∀ f', ⌜xpPost V s (fun r => r = ra) f'⌝ -∗ slots a (n + 1) -∗ bytesAt s rwPerm (bytesOf 8 wa) -∗
        bytesAt (s + 8) rwPerm (bytesOf 8 wd) -∗ xjOs os -∗
        xjSt j pmp (Jit.jexec (Jit.emit pfx w opc reg mem rm disp) i st).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hra Pa Pd HW HS K
  ihave ⟨HB, HS⟩ := xjo5_st_buf $$ HS
  iapply x14_emit (E := E) (Φ := Φ) (os := os) (pm := pm) hcfg hrip h4 hV hs hn hn2 hal hsl h7 h6 h2 h1 h8 h9
    hva hvd hpfx hw hopc hreg hrm hd1 hd2 hl $$ HR HΦ Hs Hra Pa Pd HW HB
  iintro %f2 %hp Hs Pa Pd HW HB
  ihave HS := HS $$ %_ HB
  iapply K $$ %f2 %hp Hs Pa Pd HW
  rw [Jit.jexec_emit]
  iexact HS

end SafeJIT.X86.Sep
