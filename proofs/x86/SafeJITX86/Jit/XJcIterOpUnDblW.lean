import SafeJITX86.Jit.XJcIterOpUnDblM

/-! # `xji_case`, unary operators with double feedback: helper calls on the compiler state

`load_double`, `canon_nan`, `LI`, `emit`, `tag_of` and `branch_fwd` called with the return address
at `s - 8` on top of a block of slots. -/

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
theorem xjo15_ld [SafeJIT.Holds SafeJIT.X86.Sep.xh_load_double_spec.Stmt]
    {V : Vector (BitVec 64) 16} {f : Regs} {os : OS} {pm : Perm} {a s ra : Addr} {n : Nat}
    {j p pmp : Addr} {fi : FnInfo} {i : Jit.JIn} {st : Jit.JS} {x k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &load_double#64) (h4 : (f .GPR)[4]! = s - 8) (hV : xpK V f)
    (hs : s - 8 = a + BitVec.ofNat 64 (8 * n)) (hn : 42 ≤ n) (hn2 : n < 64)
    (hal : s.toNat % 16 = 0) (hsl : 352 ≤ s.toNat) (h7 : (f .GPR)[7]! = j)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 x)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 k) (hfc : i.fc = fi.fc)
    (hx : x < 16) (hk : k < st.stype.length) (hnl : fi.fc.nlocals + k < 2 ^ 20)
    (hl : st.buf.length + 1024 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ slots a n -∗ bytesAt (s - 8) rwPerm (bytesOf 8 ra) -∗
      bytesAt j rwPerm (bytesOf 8 p) -∗ xjOs os -∗ xjSt j pmp st -∗
      (∀ f', ⌜xpPost V s (fun r => r = ra) f'⌝ -∗
        slots a (n + 1) -∗ bytesAt j rwPerm (bytesOf 8 p) -∗ xjOs os -∗
        xjSt j pmp (Jit.jexec (Jit.loadDouble x (k : Int)) i st).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 42 := ⟨n - 42, by omega⟩
  iintro #HR #HΦ #Hfn Hs Hra Hp HW HS K
  ihave ⟨Hs, Hf⟩ := (slots_split (b := s - 8 - 336) m 42 (by bv_omega)).1 $$ Hs
  ihave Hra : bytesAt (s - 8) rwPerm (qword ra) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  ihave Hp := ptsN_of_bytes $$ Hp
  have M := xh_load_double_spec (os := os) (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (j := j) (p := p) (pmp := pmp) (dq := .own 1) (fi := fi) (i := i) (s := st) (x := x) (k := k)
    hcfg hrip rfl (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) h7 h6 h2 hfc hx hk hnl hl
  rw [h4] at M
  iapply M $$ HR HΦ Hfn Hf Hp HW HS Hra
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hf, Hp, HW, HS⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hs := slots_cat m 42 (by bv_omega) $$ Hs Hf
  ihave Hs := slots_cat (m + 42) 1 (by bv_omega) $$ Hs Hra
  have hp : xpPost V s (fun r => r = ra) f2 :=
    ⟨hcfg2, hrip2, by rw [h42]; bv_omega, fun i hi => (hk2 i hi).trans (hV i hi)⟩
  ihave Hp := x14_bytes $$ Hp
  iapply K $$ %f2 %hp Hs Hp HW HS

set_option maxHeartbeats 1000000 in
theorem xjo15_cn [SafeJIT.Holds SafeJIT.X86.Sep.canon_nan_spec.Stmt]
    {V : Vector (BitVec 64) 16} {f : Regs} {os : OS} {pm : Perm} {a s ra : Addr} {n : Nat}
    {j pmp : Addr} {i : Jit.JIn} {st : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = &canon_nan#64) (h4 : (f .GPR)[4]! = s - 8) (hV : xpK V f)
    (hs : s - 8 = a + BitVec.ofNat 64 (8 * n)) (hn : 42 ≤ n) (hn2 : n < 64)
    (hal : s.toNat % 16 = 0) (hsl : 352 ≤ s.toNat) (h7 : (f .GPR)[7]! = j)
    (hl : st.buf.length + 64 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots a n -∗ bytesAt (s - 8) rwPerm (bytesOf 8 ra) -∗
      xjOs os -∗ xjSt j pmp st -∗
      (∀ f', ⌜xpPost V s (fun r => r = ra) f'⌝ -∗
        slots a (n + 1) -∗ xjOs os -∗ xjSt j pmp (Jit.jexec (Jit.canonNan Jit.RAX) i st).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 42 := ⟨n - 42, by omega⟩
  iintro #HR #HΦ Hs Hra HW HS K
  ihave ⟨HB, HS⟩ := xjo5_st_buf $$ HS
  ihave ⟨Hs, Hf⟩ := (slots_split (b := s - 8 - 336) m 42 (by bv_omega)).1 $$ Hs
  ihave Hra : bytesAt (s - 8) rwPerm (qword ra) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  have M := canon_nan_spec (os := os) (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (j := j) (bs := st.buf) hcfg hrip rfl (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) h7 hl
  rw [h4] at M
  iapply M $$ HR HΦ Hf HW HB Hra
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hf, HW, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hs := slots_cat m 42 (by bv_omega) $$ Hs Hf
  ihave Hs := slots_cat (m + 42) 1 (by bv_omega) $$ Hs Hra
  have hp : xpPost V s (fun r => r = ra) f2 :=
    ⟨hcfg2, hrip2, by rw [h42]; bv_omega, fun i hi => (hk2 i hi).trans (hV i hi)⟩
  ihave HS := HS $$ %_ HB
  iapply K $$ %f2 %hp Hs HW
  rw [Jit.xjo15_canonNan]
  iexact HS

set_option maxHeartbeats 1000000 in
theorem xjo15_li [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]
    {V : Vector (BitVec 64) 16} {f : Regs} {os : OS} {pm : Perm} {a s ra : Addr} {n : Nat}
    {j pmp : Addr} {i : Jit.JIn} {st : Jit.JS} {d : Nat} {v : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &LI#64) (h4 : (f .GPR)[4]! = s - 8) (hV : xpK V f)
    (hs : s - 8 = a + BitVec.ofNat 64 (8 * n)) (hn : 38 ≤ n) (hn2 : n < 64)
    (hal : s.toNat % 16 = 0) (hsl : 320 ≤ s.toNat) (h7 : (f .GPR)[7]! = j)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 d) (h2 : (f .GPR)[2]! = BitVec.ofInt 64 v)
    (hd : d < 16) (hv1 : -2 ^ 63 ≤ v) (hv2 : v < 2 ^ 63) (hl : st.buf.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots a n -∗ bytesAt (s - 8) rwPerm (bytesOf 8 ra) -∗
      xjOs os -∗ xjSt j pmp st -∗
      (∀ f', ⌜xpPost V s (fun r => r = ra) f'⌝ -∗
        slots a (n + 1) -∗ xjOs os -∗ xjSt j pmp (Jit.jexec (Jit.LI d v) i st).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 38 := ⟨n - 38, by omega⟩
  iintro #HR #HΦ Hs Hra HW HS K
  ihave ⟨HB, HS⟩ := xjo5_st_buf $$ HS
  ihave ⟨Hs, Hf⟩ := (slots_split (b := s - 8 - 304) m 38 (by bv_omega)).1 $$ Hs
  ihave Hra : bytesAt (s - 8) rwPerm (qword ra) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  have M := li_spec (os := os) (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (j := j) (bs := st.buf) (d := d) (v := v) hcfg hrip rfl (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) h7 h6 h2
    hd hv1 hv2 hl
  rw [h4] at M
  iapply M $$ HR HΦ Hf HW HB Hra
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hf, HW, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hs := slots_cat m 38 (by bv_omega) $$ Hs Hf
  ihave Hs := slots_cat (m + 38) 1 (by bv_omega) $$ Hs Hra
  have hp : xpPost V s (fun r => r = ra) f2 :=
    ⟨hcfg2, hrip2, by rw [h42]; bv_omega, fun i hi => (hk2 i hi).trans (hV i hi)⟩
  ihave HS := HS $$ %_ HB
  iapply K $$ %f2 %hp Hs HW
  rw [Jit.jexec_LI]
  iexact HS

set_option maxHeartbeats 1000000 in
theorem xjo15_tag [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt]
    {V : Vector (BitVec 64) 16} {f : Regs} {os : OS} {pm : Perm} {a s ra : Addr} {n : Nat}
    {j pmp : Addr} {i : Jit.JIn} {st : Jit.JS} {r : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &tag_of#64) (h4 : (f .GPR)[4]! = s - 8) (hV : xpK V f)
    (hs : s - 8 = a + BitVec.ofNat 64 (8 * n)) (hn : 34 ≤ n) (hn2 : n < 64)
    (hal : s.toNat % 16 = 0) (hsl : 288 ≤ s.toNat) (h7 : (f .GPR)[7]! = j)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r) (hr : r < 16) (hl : st.buf.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots a n -∗ bytesAt (s - 8) rwPerm (bytesOf 8 ra) -∗
      xjOs os -∗ xjSt j pmp st -∗
      (∀ f', ⌜xpPost V s (fun r => r = ra) f'⌝ -∗
        slots a (n + 1) -∗ xjOs os -∗ xjSt j pmp (Jit.jexec (Jit.tagOf r) i st).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hra HW HS K
  ihave ⟨HB, HS⟩ := xjo5_st_buf $$ HS
  iapply x14_tag (E := E) (Φ := Φ) (os := os) (pm := pm) hcfg hrip h4 hV hs hn hn2 hal hsl h7 h6 hr hl
    $$ HR HΦ Hs Hra HW HB
  iintro %f2 %hp Hs HW HB
  ihave HS := HS $$ %_ HB
  iapply K $$ %f2 %hp Hs HW
  rw [Jit.jexec_tagOf]
  iexact HS

set_option maxHeartbeats 1000000 in
theorem xjo15_em [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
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
