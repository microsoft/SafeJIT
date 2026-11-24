import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.Intf.Free
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.HeapExt
import SafeJIT.Sep.Model.Bignum
import SafeJIT.Sep.Model.Alloc

/-! The interface of `SafeJIT.X86.Sep.Heap`, as on RV64 (`SafeJIT.Sep.Intf.Heap`): `gc_add`,
`gc_add_fn`, the runtime's context `rtCtx` and world `rtWorld`, `free` in that world, and the
strings `str_new` and `str_value`.  The specifications stay parametric in the `JitModel`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## The read-only data -/

/-- Byte `k` of the read-only segment (`.rodata`, the image's `seg2`), read off its pages. -/
def roByte (k : Nat) : Byte :=
  BitVec.ofNat 8 ((Image.s2Words (k / 4096)).getD (k % 4096 / 8) 0 >>> (8 * (k % 4096 % 8)))

/-- The bytes `bs` lie in `.rodata` at `a`. -/
def RoHas (a : Addr) (bs : List Byte) : Prop :=
  0x418000 ≤ a.toNat ∧ a.toNat - 0x418000 + bs.length ≤ 0x4c6c ∧
    ∀ i < bs.length, roByte (a.toNat - 0x418000 + i) = bs.getD i 0

instance (a : Addr) (bs : List Byte) : Decidable (RoHas a bs) := by
  unfold RoHas; infer_instance

theorem segBytes_seg2_getD {k : Nat} (hk : k < 0x4c6c) :
    (segBytes Image.seg2).getD k 0 = roByte k := by
  rw [segBytes_getD (by simpa [Image.seg2] using hk)]
  simp only [Image.seg2]
  unfold Image.s2Data
  rw [Image.paged_getD' Image.s2Page_length _ (by simp [Image.s2Pages]; omega)]
  simp only [Image.s2Page]
  rw [Image.mkPage_getD _ (Nat.mod_lt _ (by omega))]
  rfl

variable [G : EngineGS]

/-- Read-only ownership of `.rodata`. -/
def roImg (pm : Perm) : IP := bytesQ 0x418000#64 .discard pm (segBytes Image.seg2)

instance {pm} : Persistent (roImg pm) := by unfold roImg; infer_instance

/-- Bytes of `.rodata`, cut out of `roImg`; the side condition is closed by `decide +kernel`. -/
theorem roImg_bytes {pm : Perm} {a : Addr} {bs : List Byte} (h : RoHas a bs) :
    roImg pm ⊢ bytesQ a .discard pm bs := by
  obtain ⟨hlo, hn, hb⟩ := h
  have hlen : (segBytes Image.seg2).length = 0x4c6c := segBytes_length _
  have hget : ∀ i < bs.length, (segBytes Image.seg2).getD (a.toNat - (0x418000#64 : Addr).toNat + i) 0
      = bs.getD i 0 := fun i hi => by
    rw [segBytes_seg2_getD (by simp; omega)]; simpa using hb i hi
  unfold roImg
  generalize segBytes Image.seg2 = L at hlen hget ⊢
  exact bytesQ_of_getD (by simp; omega) (by simp; omega) hget

theorem roImg_rt {pm : Perm} : roImg pm ⊢ rtRo pm := by
  iintro #H
  isplitl
  · iapply roImg_bytes (by decide +kernel) $$ H
  · iapply roImg_bytes (by decide +kernel) $$ H

theorem roImg_mk {pm : Perm} : roImg pm ⊢ mkRo pm := by
  iintro #H
  isplitl
  · rw [ptsN_eq_bytes]; iapply roImg_bytes (by decide +kernel) $$ H
  · rw [ptsN_eq_bytes]; iapply roImg_bytes (by decide +kernel) $$ H

/-! ## The runtime's context and world -/

/-- `op_names`: pointers to the opcode names in `.rodata`. -/
def opPtrs : List (BitVec 64) :=
  [0x418231, 0x418237, 0x41823b, 0x41823f, 0x418244, 0x41824e, 0x418258, 0x418263, 0x41826e,
   0x418272, 0x418276, 0x41827a, 0x41827e, 0x418282, 0x418287, 0x41828b, 0x418290, 0x418295,
   0x418294, 0x418299, 0x41829c, 0x41829f, 0x4182a2, 0x4182a6, 0x4182aa, 0x4182a5, 0x4182a9,
   0x4182ad, 0x4182b2, 0x4182b1, 0x4182b6, 0x4182bc, 0x4182c0, 0x4182c4, 0x4182c8, 0x4182d5,
   0x4182e1, 0x4182e6, 0x4182ed, 0x4182f7, 0x418300, 0x418309, 0x418314, 0x41831f, 0x418328]

/-- The debugging output's read-only data in `.data`: the opcode names `op_names`. -/
def dbgRo : IP := bytesQ &op_names#64 .discard rwPerm (wordsBytes opPtrs)
instance : Persistent dbgRo := by unfold dbgRo; infer_instance

/-- The persistent context of the runtime: its code and read-only data. -/
def rtCtx (pm : Perm) : IP := iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm ∗ dbgRo)

instance {pm} : Persistent (rtCtx pm) := by unfold rtCtx; infer_instance

theorem rtCtx_pm {pm : Perm} : rtCtx pm ⊢ ⌜pm.r = true⌝ := by
  unfold rtCtx; iintro ⟨H, -⟩; iexact H
theorem rtCtx_text {pm : Perm} : rtCtx pm ⊢ textCode := by
  unfold rtCtx; iintro ⟨-, H, -⟩; iexact H
theorem rtCtx_ro {pm : Perm} : rtCtx pm ⊢ roImg pm := by
  unfold rtCtx; iintro ⟨-, -, H, -⟩; iexact H
theorem rtCtx_dbg {pm : Perm} : rtCtx pm ⊢ dbgRo := by
  unfold rtCtx; iintro ⟨-, -, -, H⟩; iexact H
theorem rtCtx_tr {pm : Perm} : rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) := by
  unfold rtCtx; iintro ⟨%h, #Ht, #Hr, -⟩; iframe Ht Hr; ipureintro; exact h
theorem rtCtx_rt {pm : Perm} : rtCtx pm ⊢ rtRo pm := rtCtx_ro.trans roImg_rt
theorem rtCtx_mk {pm : Perm} : rtCtx pm ⊢ mkRo pm := rtCtx_ro.trans roImg_mk

/-- `strtod`'s static scratch: `dig`, `num` and `den`. -/
abbrev sdWorld : IP := iprop(anyBytes &dig#64 801 ∗ bnAt &num#64 ∗ bnAt &den#64)

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The runtime's mutable world: the kernel, the standard streams, `errno`, the allocator,
the heap and `printf`'s (`x`, `edig`) and `strtod`'s scratch buffers. -/
def rtWorld : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗
  bnAt &x#64 ∗ anyBytes &edig#64 780 ∗ sdWorld)
/-- The runtime's world with the loans `LS` outstanding: allocation is still possible. -/
def rtWorldL (LS : List Addr) : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗
  heapL LS ∗ bnAt &x#64 ∗ anyBytes &edig#64 780 ∗ sdWorld)

/-- View a live object in the runtime's world. -/
theorem rtWorld_view {p : Addr} {k : Kind} :
    ⊢ rtWorld -∗ objAt p k -∗ ∃ dq, objView p dq k ∗ (objView p dq k -∗ rtWorld) := by
  iintro HW #Ho
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR⟩
  icases heap_view $$ HH Ho with ⟨%dq, Hv, Hcl⟩
  iexists dq; iframe Hv
  iintro Hv
  iexists os; iframe
  iapply Hcl $$ Hv
/-- Read access to the type word of a live object in the runtime's world. -/
theorem rtWorld_ty {p : Addr} {k : Kind} :
    ⊢ rtWorld -∗ objAt p k -∗ ∃ dq, ptsN p dq rwPerm 4 k.code ∗ (ptsN p dq rwPerm 4 k.code -∗ rtWorld) := by
  iintro HW #Ho
  icases rtWorld_view $$ HW Ho with ⟨%dq, Hv, Hcl⟩
  icases objView_ty $$ Hv with ⟨Ht, Hv⟩
  iexists dq; iframe Ht
  iintro Ht
  iapply Hcl; iapply Hv $$ Ht
/-- Read access to a live string in the runtime's world. -/
theorem rtWorld_str {p : Addr} {cs : List Byte} :
    ⊢ rtWorld -∗ objAt p (.str cs) -∗ ∃ dq, ptsN p dq rwPerm 4 0 ∗
      ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) ∗ bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) ∗
      (ptsN p dq rwPerm 4 0 -∗ ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
        bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) -∗ rtWorld) := by
  iintro HW #Ho
  icases rtWorld_view $$ HW Ho with ⟨%dq, Hv, Hcl⟩
  simp only [objView]
  icases Hv with ⟨H0, H1, H2⟩
  iexists dq; iframe H0; iframe H1; iframe H2
  iintro H0 H1 H2
  iapply Hcl; iframe
/-- The heap in the runtime's world. -/
theorem rtWorld_heap : rtWorld ⊢ heapInv ∗ (heapInv -∗ rtWorld) := by
  unfold rtWorld
  iintro ⟨%os, Hos, HS, He, HA, HH, HR⟩
  iframe HH
  iintro HH; iexists os; iframe
/-- Borrow a live string out of the runtime's world, keeping the rest of the world usable. -/
theorem rtWorld_borrow_str {p : Addr} {cs : List Byte} :
    ⊢ rtWorld -∗ objAt p (.str cs) -∗ ∃ dq, rtWorldL [p] ∗ ptsN p dq rwPerm 4 0 ∗
      ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) ∗ bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) ∗
      (ptsN p dq rwPerm 4 0 -∗ ptsN (p + 4#64) dq rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
        bytesQ (p + 8#64) dq rwPerm (cs ++ [0]) -∗ rtWorldL [p] -∗ rtWorld) := by
  iintro HW #Ho
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR⟩
  icases heap_borrow_str (LS := []) $$ HH Ho with ⟨%dq, HH, H0, H1, H2, Hret⟩
  iexists dq; iframe H0 H1 H2
  isplitl [Hos HS He HA HH HR]
  · unfold rtWorldL; iexists os; iframe
  iintro H0 H1 H2 HW
  unfold rtWorldL
  icases HW with ⟨%os', Hos, HS, He, HA, HH, HR⟩
  ihave HH := Hret $$ H0 H1 H2 HH
  iexists os'; iframe

/-! ## The collector's lists -/

/-- `gc_add(o)` (`0x404f10`): add the fresh collectible object `o`, its fields initialized,
to the heap. -/
spec_theorem gc_add_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {LS : List Addr} {k : Kind} (hcfg : Cfg f) (hrip : f .RIP = &gc_add#64) (hpr' : pm'.r = true)
    (hk : k.Coll)
    (hp : (f .GPR)[7]!.toNat % 16 = 0 ∧ 16 ≤ (f .GPR)[7]!.toNat ∧ (f .GPR)[7]!.toNat < 2 ^ 47) :
    ⊢ textCode -∗ heapL LS -∗ ptsN (f .GPR)[7]! (.own 1) rwPerm 4 k.code -∗ objRest (f .GPR)[7]! k -∗
      objBody (f .GPR)[7]! k -∗ newBlk (f .GPR)[7]! k -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(heapL LS ∗ objAt (f .GPR)[7]! k)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `gc_add_fn(fn)` (`0x404f30`): add the fresh function `fn`, its fields initialized, to the
heap and to the registry `gc_fns` (a fresh `{fn, next}` cell, never freed). -/
spec_theorem gc_add_fn_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {fi : FnInfo} (hcfg : Cfg f) (hrip : f .RIP = &gc_add_fn#64)
    (hpr' : pm'.r = true) (hpm : pm.r = true)
    (hp : (f .GPR)[7]!.toNat % 16 = 0 ∧ 16 ≤ (f .GPR)[7]!.toNat ∧ (f .GPR)[7]!.toNat < 2 ^ 47) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 144) 18 -∗ osIs os -∗ stdStreams os -∗
      errno -∗ allocInv -∗ heapInv -∗ ptsN (f .GPR)[7]! (.own 1) rwPerm 4 (Kind.fn fi).code -∗
      objRest (f .GPR)[7]! (.fn fi) -∗ objBody (f .GPR)[7]! (.fn fi) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(slots ((f .GPR)[4]! - 144) 18 ∗
        osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗ objAt (f .GPR)[7]! (.fn fi))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `free(p)` (`0x40a190`) in the runtime's world. -/
spec_theorem free_rt {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &free#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ rtWorld -∗ freeable (f .GPR)[7]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => rtWorld) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-! ## Strings -/

/-- `str_new(s, len)` (`0x4060d0`), with the loans `LS` outstanding: a new string object
holding the `len` bytes at `s`.  It may call `js_error`, hence the ABI stack alignment. -/
spec_theorem str_new_specL {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {LS : List Addr} {pm ps : Perm} {dq : DFrac} {bs : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = &str_new#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1608 ≤ (f .GPR)[4]!.toNat)
    (hps : ps.r = true) (hlen : bs.length = (f .GPR)[6]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 1600) 200 -∗ rtWorldL LS -∗
      bytesQ (f .GPR)[7]! dq ps bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(objAt (f' .GPR)[0]! (.str bs) ∗
        bytesQ (f .GPR)[7]! dq ps bs ∗ slots ((f .GPR)[4]! - 1600) 200 ∗ rtWorldL LS)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `str_new(s, len)` (`0x4060d0`): a new string object holding the `len` bytes at `s`. -/
spec_theorem str_new_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm ps : Perm} {dq : DFrac} {bs : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = &str_new#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1608 ≤ (f .GPR)[4]!.toNat)
    (hps : ps.r = true) (hlen : bs.length = (f .GPR)[6]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 1600) 200 -∗ rtWorld -∗
      bytesQ (f .GPR)[7]! dq ps bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(objAt (f' .GPR)[0]! (.str bs) ∗
        bytesQ (f .GPR)[7]! dq ps bs ∗ slots ((f .GPR)[4]! - 1600) 200 ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `str_value(s, len)` (`0x4062c0`): `str_new` tagged as a value. -/
spec_theorem str_value_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm ps : Perm} {dq : DFrac} {bs : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = &str_value#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1608 ≤ (f .GPR)[4]!.toNat)
    (hps : ps.r = true) (hlen : bs.length = (f .GPR)[6]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 1600) 200 -∗ rtWorld -∗
      bytesQ (f .GPR)[7]! dq ps bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ p, ⌜(f' .GPR)[0]! = objTag ||| p⌝ ∗
        objAt p (.str bs) ∗ bytesQ (f .GPR)[7]! dq ps bs ∗ slots ((f .GPR)[4]! - 1600) 200 ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
