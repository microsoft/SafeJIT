import SafeJITX86.Jit.PutBase
import SafeJITX86.Jit.Intf.Helpers
import SafeJITX86.Sep.Lemmas
import SafeJITX86.Sep.LeafPtsN

/-! Shared lemmas for the proofs of `load_double`, `gen_ic_check` and `gen_binop`
(`Jit/XhLoadDouble.lean`, `Jit/XhIcCheck.lean`, `Jit/XhGenBinop.lean`). -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Take the top slot (at `b`) off a block of `k + 1` slots, as bytes. -/
theorem x14_top {a b : Addr} (k : Nat) (hb : b = a + BitVec.ofNat 64 (8 * k)) :
    slots a (k + 1) ⊢ slots a k ∗ ∃ w : BitVec 64, bytesAt b rwPerm (bytesOf 8 w) := by
  iintro H
  ihave ⟨Hl, Hr⟩ := (slots_split (b := b) k 1 hb).1 $$ H
  ihave ⟨⟨%w, Hw⟩, -⟩ := slots_succ.1 $$ Hr
  iframe Hl
  iexists w
  have e : bytesAt b rwPerm (bytesOf 8 w) = ptsN b (.own 1) rwPerm 8 w := (ptsN_eq_bytes 8 b w).symm
  rw [e]
  iexact Hw

/-- Put a slot back on top of a block of `k` slots. -/
theorem x14_untop {a b : Addr} (k : Nat) (hb : b = a + BitVec.ofNat 64 (8 * k)) {w : BitVec 64} :
    ⊢ slots a k -∗ bytesAt b rwPerm (bytesOf 8 w) -∗ slots a (k + 1) := by
  iintro Hl Hw
  ihave Hw := ptsN_of_bytes $$ Hw
  ihave Hw := slots_of_ptsN $$ Hw
  iapply slots_cat k 1 hb $$ Hl Hw

/-- Put a slot holding `qword w` back on top of a block of `k` slots. -/
theorem x14_untopq {a b : Addr} (k : Nat) (hb : b = a + BitVec.ofNat 64 (8 * k)) {w : BitVec 64} :
    ⊢ slots a k -∗ bytesAt b rwPerm (qword w) -∗ slots a (k + 1) := by
  rw [← bytesOf_qword]; exact x14_untop k hb

/-- Put a word back on top of a block of `k` slots. -/
theorem x14_untopP {a b : Addr} (k : Nat) (hb : b = a + BitVec.ofNat 64 (8 * k)) {w : BitVec (8 * 8)} :
    ⊢ slots a k -∗ ptsN b (.own 1) rwPerm 8 w -∗ slots a (k + 1) := by
  iintro Hl Hw
  ihave Hw := slots_of_ptsN $$ Hw
  iapply slots_cat k 1 hb $$ Hl Hw

theorem x14_canon {d a : Addr} {n : Nat} (huser : ∀ i, i < n → UserAddr (d + BitVec.ofNat 64 i))
    (hn : 0 < n) (ha : a = d) : Canonical a := by
  have := (huser 0 hn).canonical; simpa [ha] using this

theorem x14_readable {μ : Mem} {d a : Addr} {p : Perm} {bs : List Byte} (h : Holds μ d p bs)
    (hw : d.toNat + bs.length < 2 ^ 64) (hq : p.r = true) {n : Nat} (hn : n ≤ bs.length) (ha : a = d) :
    μ.readable a n := by
  have := h.readable hw hq (off := 0) (n := n) (by omega); simpa [ha] using this

theorem x14_writable {μ : Mem} {d a : Addr} {p : Perm} {bs : List Byte} (h : Holds μ d p bs)
    (hw : d.toNat + bs.length < 2 ^ 64) (hq : p.w = true) {n : Nat} (hn : n ≤ bs.length) (ha : a = d) :
    μ.writable a n := by
  have := h.writable hw hq (off := 0) (n := n) (by omega); simpa [ha] using this

theorem x14_loadW {μ : Mem} {d a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)}
    (h : Holds μ d p (bytesOf n w)) (hw : d.toNat + (bytesOf n w).length < 2 ^ 64) (ha : a = d) :
    μ.load a n = some w := by
  subst ha; exact h.loadW hw

theorem x14_load8 {μ : Mem} {d a : Addr} {p : Perm} {w : BitVec 64} (h : Holds μ d p (bytesOf 8 w))
    (hw : d.toNat + (bytesOf 8 w).length < 2 ^ 64) (ha : a = d) : μ.load a 8 = some w := by
  subst ha; rw [bytesOf_qword] at h hw; exact h.load8 hw

theorem x14_store {μ : Mem} {d a : Addr} {p : Perm} {bs : List Byte} (h : Holds μ d p bs)
    {n : Nat} (hl : bs.length = n) (hn : n < 2 ^ 64) (w : BitVec (8 * n)) (ha : a = d) :
    Holds (μ.store a n w) d p (bytesOf n w) := by
  subst ha; exact h.store hl hn w

set_option hygiene false in
/-- Side goals of a memory step whose address is equal, up to `bv_omega`, to the resource's. -/
macro "xa" : tactic => `(tactic| first
  | mside
  | pside
  | (apply x14_canon huser (by simp); bv_omega)
  | (apply x14_readable hdat hfit rfl (by simp [bytesOf_qword, qword]); bv_omega)
  | (apply x14_writable hdat hfit rfl (by simp [bytesOf_qword, qword]); bv_omega)
  | (apply x14_load8 hdat hfit; bv_omega)
  | (apply x14_loadW hdat hfit; bv_omega)
  | (apply x14_store hdat (by simp) (by decide); bv_omega))

theorem x14_bytes {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)} :
    ptsN a (.own 1) p n w ⊢ bytesAt a p (bytesOf n w) := by rw [ptsN_eq_bytes]

section calls
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 1000000 in
/-- A call of `emit` (`emit_os_spec`) whose return address `ra` is at `s - 8`, below its two
stack arguments at `s` and `s + 8`, with the frame at the top of `slots a n` (just below `s - 8`). -/
theorem x14_emit [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
    {V : Vector (BitVec 64) 16} {f : Regs} {os : OS} {pm : Perm} {a s ra : Addr} {n : Nat}
    {wa wd : BitVec 64} {j : Addr} {bs : List Byte} {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &emit#64) (h4 : (f .GPR)[4]! = s - 8) (hV : xpK V f)
    (hs : s - 8 = a + BitVec.ofNat 64 (8 * n)) (hn : 28 ≤ n) (hn2 : n < 64)
    (hal : s.toNat % 16 = 0) (hsl : 240 ≤ s.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : wa.setWidth 32 = BitVec.ofNat 32 rm) (hvd : wd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots a n -∗ bytesAt (s - 8) rwPerm (bytesOf 8 ra) -∗
      bytesAt s rwPerm (bytesOf 8 wa) -∗ bytesAt (s + 8) rwPerm (bytesOf 8 wd) -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost V s (fun r => r = ra) f'⌝ -∗ slots a (n + 1) -∗ bytesAt s rwPerm (bytesOf 8 wa) -∗
        bytesAt (s + 8) rwPerm (bytesOf 8 wd) -∗ xjOs os -∗
        xjBuf j (bs ++ SafeJIT.X86.Jit.emitB pfx w opc reg mem rm disp) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 28 := ⟨n - 28, by omega⟩
  iintro #HR #HΦ Hs Hra Pa Pd HW HB K
  ihave ⟨Hs, Hf⟩ := (slots_split (b := s - 8 - 224) m 28 (by bv_omega)).1 $$ Hs
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Pd := ptsN_of_bytes $$ Pd
  ihave Hra : bytesAt (s - 8) rwPerm (qword ra) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  have M := xp_emit_os (os := os) (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (dqa := .own 1) (pa := rwPerm) (va := wa) (vd := wd) (j := j) (bs := bs) hcfg hrip rfl rfl
    (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) h7 h6 h2 h1 h8 h9 hva hvd hpfx hw hopc hreg hrm hd1 hd2 hl
  rw [h4, show s - 8 + 8#64 = s by bv_omega, show s - 8 + 16#64 = s + 8 by bv_omega] at M
  iapply M $$ HR HΦ Hf HW HB Hra Pa Pd
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hf, HW, HB, Pa, Pd⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hs := slots_cat m 28 (by bv_omega) $$ Hs Hf
  ihave Hs := slots_cat (m + 28) 1 (by bv_omega) $$ Hs Hra
  have hp : xpPost V s (fun r => r = ra) f2 :=
    ⟨hcfg2, hrip2, by rw [h42]; bv_omega, fun i hi => (hk2 i hi).trans (hV i hi)⟩
  ihave Pa := x14_bytes $$ Pa
  ihave Pd := x14_bytes $$ Pd
  iapply K $$ %f2 %hp Hs Pa Pd HW HB

set_option maxHeartbeats 1000000 in
/-- A call of `branch_fwd` whose return address `ra` is at `s - 8`. -/
theorem x14_bf [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]
    {V : Vector (BitVec 64) 16} {f : Regs} {os : OS} {pm : Perm} {a s ra : Addr} {n : Nat}
    {j : Addr} {bs : List Byte} {cc : Option Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &branch_fwd#64) (h4 : (f .GPR)[4]! = s - 8) (hV : xpK V f)
    (hs : s - 8 = a + BitVec.ofNat 64 (8 * n)) (hn : 24 ≤ n) (hn2 : n < 64)
    (hal : s.toNat % 16 = 0) (hsl : 208 ≤ s.toNat) (h7 : (f .GPR)[7]! = j)
    (h6 : (f .GPR)[6]!.setWidth 32 = match cc with | none => 0xffffffff#32 | some c => BitVec.ofNat 32 c)
    (hcc : ∀ c, cc = some c → c < 16) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots a n -∗ bytesAt (s - 8) rwPerm (bytesOf 8 ra) -∗
      xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost V s (fun r => r = ra) f' ∧
          (f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 ((bs ++ SafeJIT.X86.Jit.branchFwdB cc).length - 4)⌝ -∗
        slots a (n + 1) -∗ xjOs os -∗ xjBuf j (bs ++ SafeJIT.X86.Jit.branchFwdB cc) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
  iintro #HR #HΦ Hs Hra HW HB K
  ihave ⟨Hs, Hf⟩ := (slots_split (b := s - 8 - 192) m 24 (by bv_omega)).1 $$ Hs
  ihave Hra : bytesAt (s - 8) rwPerm (qword ra) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  have M := branch_fwd_spec (os := os) (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (j := j) (bs := bs) (cc := cc) hcfg hrip rfl (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) h7 h6 hcc hl
  rw [h4] at M
  iapply M $$ HR HΦ Hf HW HB Hra
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%h0, Hf, HW, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hs := slots_cat m 24 (by bv_omega) $$ Hs Hf
  ihave Hs := slots_cat (m + 24) 1 (by bv_omega) $$ Hs Hra
  have hp : xpPost V s (fun r => r = ra) f2 ∧
      (f2 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 ((bs ++ SafeJIT.X86.Jit.branchFwdB cc).length - 4) :=
    ⟨⟨hcfg2, hrip2, by rw [h42]; bv_omega, fun i hi => (hk2 i hi).trans (hV i hi)⟩, h0⟩
  iapply K $$ %f2 %hp Hs HW HB

set_option maxHeartbeats 1000000 in
/-- A call of `tag_of` whose return address `ra` is at `s - 8`. -/
theorem x14_tag [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt]
    {V : Vector (BitVec 64) 16} {f : Regs} {os : OS} {pm : Perm} {a s ra : Addr} {n : Nat}
    {j : Addr} {bs : List Byte} {r : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &tag_of#64) (h4 : (f .GPR)[4]! = s - 8) (hV : xpK V f)
    (hs : s - 8 = a + BitVec.ofNat 64 (8 * n)) (hn : 34 ≤ n) (hn2 : n < 64)
    (hal : s.toNat % 16 = 0) (hsl : 288 ≤ s.toNat) (h7 : (f .GPR)[7]! = j)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r) (hr : r < 16) (hl : bs.length + 32 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots a n -∗ bytesAt (s - 8) rwPerm (bytesOf 8 ra) -∗
      xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost V s (fun r => r = ra) f'⌝ -∗
        slots a (n + 1) -∗ xjOs os -∗ xjBuf j (bs ++ SafeJIT.X86.Jit.tagOfB r) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 34 := ⟨n - 34, by omega⟩
  iintro #HR #HΦ Hs Hra HW HB K
  ihave ⟨Hs, Hf⟩ := (slots_split (b := s - 8 - 272) m 34 (by bv_omega)).1 $$ Hs
  ihave Hra : bytesAt (s - 8) rwPerm (qword ra) $$ [Hra]
  · rw [← bytesOf_qword]; iexact Hra
  have M := tag_of_spec (os := os) (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (j := j) (bs := bs) (r := r) hcfg hrip rfl (by rw [h4]; bv_omega) (by rw [h4]; bv_omega) h7 h6 hr hl
  rw [h4] at M
  iapply M $$ HR HΦ Hf HW HB Hra
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hf, HW, HB⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hs := slots_cat m 34 (by bv_omega) $$ Hs Hf
  ihave Hs := slots_cat (m + 34) 1 (by bv_omega) $$ Hs Hra
  have hp : xpPost V s (fun r => r = ra) f2 :=
    ⟨hcfg2, hrip2, by rw [h42]; bv_omega, fun i hi => (hk2 i hi).trans (hV i hi)⟩
  iapply K $$ %f2 %hp Hs HW HB

end calls

end SafeJIT.X86.Sep
