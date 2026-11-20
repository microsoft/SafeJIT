import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntC
import SafeJITX86.Jit.Intf.Helpers
import SafeJITX86.Jit.Intf.XJcEnt

/-! # The entry of `jit_compile`, part D (`0x40e895` → `0x40eb50`): the calls

The wrappers of the calls the second half of the entry makes (`emit`, `LI`, `xrealloc`), each
entered right after its `call` (the return address stored), with the frame below `S` handed back
as `slots (S - 2056) 257` on return. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

variable [G : EngineGS]

/-- The registers between the steps of part D: configuration, `rip`, `rsp = sp`, `r14 = fn`. -/
def xjd7I (p : Addr) (rip sp : BitVec 64) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = rip ∧ (f .GPR)[4]! = sp ∧ (f .GPR)[14]! = p

theorem xjd7_ret {Gr : Vector (BitVec 64) 16} {sp sp' ra p : Addr} {f' : Regs} (h : XRet Gr sp ra f')
    (h14 : Gr[14]! = p) (hs : sp + 8#64 = sp') : xjd7I p ra sp' f' :=
  ⟨h.1, h.2.1, by rw [h.2.2.1]; exact hs, by rw [h.2.2.2 14 (by decide), h14]⟩

variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS] in
theorem xjd7_cl {j b : Addr} {cap : Nat} {bs : List Byte} (h1 : cap ≤ max 4096 (2 * bs.length))
    (h2 : bs.length < 2 ^ 29) :
    ⊢ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗ xjBuf j bs := by
  iintro Hpb Hlen Hcap Bc
  unfold xjBuf
  iexists b, cap
  iframe
  ipureintro; exact ⟨h1, h2⟩

variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

section emit
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `emit` entered from a `call` with `rsp = S - 8 * (n + 1)` (`n` words pushed below `S`, the two
stacked arguments the top two). -/
theorem xjd7_em {f : Regs} {pm : Perm} {S j ra : Addr} {os : OS} {bs : List Byte} {n : Nat}
    {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int} {va vd : BitVec 64}
    (hn : n = 2 ∨ n = 4) (hcfg : Cfg f) (hrip : f .RIP = &emit#64)
    (h4 : (f .GPR)[4]! = S - BitVec.ofNat 64 (8 * (n + 1)))
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) (256 - n) -∗
      bytesAt (S - BitVec.ofNat 64 (8 * (n + 1))) rwPerm (bytesOf 8 ra) -∗
      bytesAt (S - BitVec.ofNat 64 (8 * n)) rwPerm (bytesOf 8 va) -∗
      bytesAt (S - BitVec.ofNat 64 (8 * n) + 8#64) rwPerm (bytesOf 8 vd) -∗
      slots (S - BitVec.ofNat 64 (8 * n) + 16#64) (n - 2) -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜XRet (f .GPR) (S - BitVec.ofNat 64 (8 * (n + 1))) ra f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjBuf j (bs ++ Jit.emitB pfx w opc reg mem rm disp) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs H0 Pa Pd Hr Hos HB K
  ihave Hs := slots_mvk rfl (k' := 256 - n - 28 + 28) (by rcases hn with rfl | rfl <;> omega) $$ Hs
  ihave ⟨Hs, Hm⟩ := (slots_split (a := S - 2056#64) (b := S - BitVec.ofNat 64 (8 * (n + 1 + 28))) (256 - n - 28) 28
    (by rcases hn with rfl | rfl <;> bv_omega)).1 $$ Hs
  rw [bytesOf_qword ra]
  have M := xp_emit_os (os := os) (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (dqa := .own 1) (pa := rwPerm) (va := va) (vd := vd) (j := j) (bs := bs) (pfx := pfx) (w := w)
    (opc := opc) (reg := reg) (rm := rm) (mem := mem) (disp := disp) hcfg hrip rfl rfl
    (by rw [h4]; rcases hn with rfl | rfl <;> bv_omega) (by rw [h4]; rcases hn with rfl | rfl <;> bv_omega)
    h7 h6 h2 h1 h8 h9 hva hvd hpfx hw hopc hreg hrm hd1 hd2 hl
  rw [h4, show S - BitVec.ofNat 64 (8 * (n + 1)) - 224 = S - BitVec.ofNat 64 (8 * (n + 1 + 28)) by
      rcases hn with rfl | rfl <;> bv_omega,
    show S - BitVec.ofNat 64 (8 * (n + 1)) + 8#64 = S - BitVec.ofNat 64 (8 * n) by
      rcases hn with rfl | rfl <;> bv_omega,
    show S - BitVec.ofNat 64 (8 * (n + 1)) + 16#64 = S - BitVec.ofNat 64 (8 * n) + 8#64 by
      rcases hn with rfl | rfl <;> bv_omega] at M
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Pd := ptsN_of_bytes $$ Pd
  iapply M $$ HR HΦ Hm Hos HB H0 Pa Pd
  iintro %f2 %hr ⟨Hm, Hos, HB, Pa, Pd⟩ H0
  ihave H0 := xeb_slot $$ H0
  ihave Pa := slots_of_ptsN $$ Pa
  ihave Pd := slots_of_ptsN $$ Pd
  ihave Hs := slots_cat (a := S - 2056#64) (256 - n - 28) 28 (by rcases hn with rfl | rfl <;> bv_omega) $$ Hs Hm
  ihave Hs := slots_cat (a := S - 2056#64) (256 - n - 28 + 28) 1 (by rcases hn with rfl | rfl <;> bv_omega) $$ Hs H0
  ihave Hs := slots_cat (a := S - 2056#64) (256 - n - 28 + 28 + 1) 1 (by rcases hn with rfl | rfl <;> bv_omega) $$ Hs Pa
  ihave Hs := slots_cat (a := S - 2056#64) (256 - n - 28 + 28 + 1 + 1) 1 (by rcases hn with rfl | rfl <;> bv_omega) $$ Hs Pd
  ihave Hs := slots_cat (a := S - 2056#64) (256 - n - 28 + 28 + 1 + 1 + 1) (n - 2) (by rcases hn with rfl | rfl <;> bv_omega) $$ Hs Hr
  ihave Hs := slots_mvk rfl (by rcases hn with rfl | rfl <;> omega) (k' := 257) $$ Hs
  iapply K $$ %f2 %hr Hs Hos HB

end emit

section li
variable [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `LI` entered from a `call` with `rsp = S - 8 * (n + 1)`. -/
theorem xjd7_li {f : Regs} {pm : Perm} {S j ra : Addr} {os : OS} {bs : List Byte} {n d : Nat} {v : Int}
    (hn : n = 0 ∨ n = 2) (hcfg : Cfg f) (hrip : f .RIP = &LI#64)
    (h4 : (f .GPR)[4]! = S - BitVec.ofNat 64 (8 * (n + 1)))
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 d)
    (h2 : (f .GPR)[2]! = BitVec.ofInt 64 v)
    (hd : d < 16) (hv1 : -2 ^ 63 ≤ v) (hv2 : v < 2 ^ 63) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) (256 - n) -∗
      bytesAt (S - BitVec.ofNat 64 (8 * (n + 1))) rwPerm (bytesOf 8 ra) -∗
      slots (S - BitVec.ofNat 64 (8 * n)) n -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜XRet (f .GPR) (S - BitVec.ofNat 64 (8 * (n + 1))) ra f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjBuf j (bs ++ Jit.liB d v) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs H0 Hr Hos HB K
  ihave Hs := slots_mvk rfl (k' := 256 - n - 38 + 38) (by rcases hn with rfl | rfl <;> omega) $$ Hs
  ihave ⟨Hs, Hm⟩ := (slots_split (a := S - 2056#64) (b := S - BitVec.ofNat 64 (8 * (n + 1 + 38))) (256 - n - 38) 38
    (by rcases hn with rfl | rfl <;> bv_omega)).1 $$ Hs
  rw [bytesOf_qword ra]
  have M := li_spec (os := os) (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (j := j) (bs := bs) (d := d) (v := v) hcfg hrip rfl
    (by rw [h4]; rcases hn with rfl | rfl <;> bv_omega) (by rw [h4]; rcases hn with rfl | rfl <;> bv_omega)
    h7 h6 h2 hd hv1 hv2 hl
  rw [h4, show S - BitVec.ofNat 64 (8 * (n + 1)) - 304 = S - BitVec.ofNat 64 (8 * (n + 1 + 38)) by
      rcases hn with rfl | rfl <;> bv_omega] at M
  iapply M $$ HR HΦ Hm Hos HB H0
  iintro %f2 %hr ⟨Hm, Hos, HB⟩ H0
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat (a := S - 2056#64) (256 - n - 38) 38 (by rcases hn with rfl | rfl <;> bv_omega) $$ Hs Hm
  ihave Hs := slots_cat (a := S - 2056#64) (256 - n - 38 + 38) 1 (by rcases hn with rfl | rfl <;> bv_omega) $$ Hs H0
  ihave Hs := slots_cat (a := S - 2056#64) (256 - n - 38 + 38 + 1) n (by rcases hn with rfl | rfl <;> bv_omega) $$ Hs Hr
  ihave Hs := slots_mvk rfl (by rcases hn with rfl | rfl <;> omega) (k' := 257) $$ Hs
  iapply K $$ %f2 %hr Hs Hos HB

end li

section xr
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `xrealloc` called with `rsp = S`. -/
theorem xjd7_xr {f : Regs} {pm : Perm} {S ra b : Addr} {os : OS} {cap nc : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &xrealloc#64) (h4 : (f .GPR)[4]! = S - 8#64) (hsl : 2056 ≤ S.toNat)
    (h7 : (f .GPR)[7]! = b)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc) (hn : bs.length ≤ nc) (hn0 : 0 < nc) (hn1 : nc < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 256 -∗
      bytesAt (S - 8#64) rwPerm (bytesOf 8 ra) -∗ xjOs os -∗ gbuf b cap bs -∗
      (∀ f', ⌜XRet (f .GPR) (S - 8#64) ra f'⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        gbuf (f' .GPR)[0]! nc bs -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs H0 Hos Hg K
  ihave ⟨Hs, Hm⟩ := (slots_split (b := S - 152#64) 238 18 (by bv_omega)).1 $$ Hs
  rw [bytesOf_qword]
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := cap) (n := nc) (bs := bs) hcfg hrip rfl h6 hn hn0 (by omega)
  rw [h4, h7, show S - 8#64 - 144 = S - 152#64 by bv_omega] at M
  iapply M $$ HR HΦ Hm Hos Hg H0
  iintro %f2 %hr ⟨Hm, Hos, Hg⟩ H0
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat (a := S - 2056#64) 238 18 (by bv_omega) $$ Hs Hm
  ihave Hs := slots_cat (a := S - 2056#64) 256 1 (by bv_omega) $$ Hs H0
  iapply K $$ %f2 %hr Hs Hos Hg

end xr

end SafeJIT.X86.Sep
