import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterCase
import SafeJITX86.Jit.XJcIterOpInv
import SafeJITX86.Jit.XJcIterStub1
import SafeJITX86.Jit.XJcFin
import SafeJITX86.Jit.Intf.XGen
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Bridges

/-! # `xji_case`: common facts for the instructions' code in `jit_compile`'s `switch` -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep

@[simp] theorem xjo5_jexec_map {α β} (g : α → β) (m : JM α) (i : JIn) (s : JS) :
    jexec (g <$> m) i s = (g (jexec m i s).1, (jexec m i s).2) := rfl

theorem xjo5_u16_lt (c : FnCode) (k : Nat) : c.u16 k < 65536 := by
  simp only [FnCode.u16, FnCode.byte]
  have := (c.code.getD k 0).isLt; have := (c.code.getD (k + 1) 0).isLt; omega

theorem xjo5_pw_len : ∀ (l : List Nat) (m L : Nat), m ≤ L → (∀ x ∈ l, m ≤ x ∧ x + 4 ≤ L) →
    l.Pairwise (· + 4 ≤ ·) → m + 4 * l.length ≤ L
  | [], _, _, h, _, _ => by simpa using h
  | a :: l, m, L, _, hx, hp => by
    rw [List.pairwise_cons] at hp
    have ha := hx a (by simp)
    have := xjo5_pw_len l (a + 4) L ha.2 (fun x hm => ⟨hp.1 x hm, (hx x (by simp [hm])).2⟩) hp.2
    simp only [List.length_cons]; omega

/-- The fixups of a step's prefix state take at least four bytes of code each. -/
theorem xjo5_fix_len (pc : Nat) (i : JIn) (n : Nat) :
    4 * (xjPreInsn pc i (xjTraj i n).2).fix.length ≤ (xjPreInsn pc i (xjTraj i n).2).buf.length := by
  obtain ⟨hf0, hb0, -⟩ := xjPreInsn_facts pc i (xjTraj i n).2
  obtain ⟨h1, h2, -⟩ := xjtraj_ok i n
  rw [hf0, hb0]
  have := xjo5_pw_len ((xjTraj i n).2.fix.map Prod.fst) 0 _ (Nat.zero_le _)
    (fun x hx => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
      exact ⟨Nat.zero_le _, h1 f hf⟩) h2
  simpa using this

/-- The code of `genInsn` from a step's prefix state extends it. -/
theorem xjo5_len_le (pc op : Nat) (d : Int) (i : JIn) (n : Nat) :
    (xjPreInsn pc i (xjTraj i n).2).buf.length ≤
      (jexec (genInsn pc op d) i (xjPreInsn pc i (xjTraj i n).2)).2.buf.length :=
  (xjo5_ext pc op d i n).len

theorem xjo5_pcMap_len (pc : Nat) (i : JIn) (n : Nat) :
    (xjPreInsn pc i (xjTraj i n).2).pcMap.length = i.fc.len := by
  rw [(xjPreInsn_facts pc i (xjTraj i n).2).2.2.2.2.1]; exact (xjtraj_pcMapOK i n).1

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjo5_u16_bytes (b1 b2 : Byte) :
    bytesOf 2 (BitVec.ofNat 16 (b1.toNat + 256 * b2.toNat)) = [b1, b2] := by
  have h1 := b1.isLt; have h2 := b2.isLt
  simp only [bytesOf, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · apply BitVec.eq_of_toNat_eq; simp; omega

variable [G : EngineGS] [HG : HeapGS]

theorem xjo5_fnro {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜fi.fc.CodeWF ∧ fi.fc.WalkWF ∧
    fi.consts.length = fi.fc.nconsts ∧ fi.tgts.length = fi.fc.len ∧ 1 ≤ fi.fc.maxStack ∧
    fi.fc.nconsts ≤ 65535⌝ := by
  unfold fnRo; iintro ⟨%h, -⟩; ipureintro
  exact ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- A byte of the function's code. -/
theorem xjo5_code_c {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.fc.len) :
    fnRo p fi ⊢ (fi.codeP + BitVec.ofNat 64 i) ↦ₘ{.discard} ⟨rwPerm, fi.fc.code.getD i 0⟩ := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, Hc, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ i _ h $$ Hc
  iexact Hb

theorem xjo5_code_b {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.fc.len) :
    fnRo p fi ⊢ bytesQ (fi.codeP + BitVec.ofNat 64 i) .discard rwPerm [fi.fc.code.getD i 0] := by
  iintro #Hf
  ihave #Hb := xjo5_code_c h $$ Hf
  simp only [bytesQ]
  iframe Hb

/-- A `u16` operand of the function's code. -/
theorem xjo5_code_u16 {p : Addr} {fi : FnInfo} {i : Nat} (h : i + 1 < fi.fc.len) :
    fnRo p fi ⊢ bytesQ (fi.codeP + BitVec.ofNat 64 i) .discard rwPerm
      (bytesOf 2 (BitVec.ofNat 16 (fi.fc.u16 i))) := by
  iintro #Hf
  ihave #H1 := xjo5_code_c (i := i) (by omega) $$ Hf
  ihave #H2 := xjo5_code_c (i := i + 1) h $$ Hf
  unfold FnCode.u16 FnCode.byte
  rw [xjo5_u16_bytes, bytesQ_cons, bytesQ_cons, show fi.codeP + BitVec.ofNat 64 i + 1 =
    fi.codeP + BitVec.ofNat 64 (i + 1) by rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl]
  iframe H1 H2
  simp only [bytesQ]; iempintro

/-- Borrowing the top `m` slots of the callee stack below `S` from `jit_compile`'s frame. -/
theorem xjo5_fr_borrow {S : Addr} {f : Regs} {p : Addr} (m : Nat) (hm : m ≤ 257) :
    xjcFr0 S f p ⊢ slots (S - BitVec.ofNat 64 (8 * m)) m ∗
      (slots (S - BitVec.ofNat 64 (8 * m)) m -∗ xjcFr0 S f p) := by
  unfold xjcFr0 xjcFr1
  have e := slots_split_top (a := S - 2056#64) (b := S - BitVec.ofNat 64 (8 * m)) (k := 257) m hm
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega)
  iintro ⟨Ha, Hs, Hr⟩
  ihave ⟨Hs1, Hs2⟩ := e.1 $$ Hs
  iframe Hs2
  iintro Hs2
  iframe Ha Hr
  iapply e.2
  iframe

theorem xjo5_ng {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ bytesAt (j + 312#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 s.guards.length)) ∗
      (bytesAt (j + 312#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 s.guards.length)) -∗ xjSt j pmp s) := by
  unfold xjSt xjGuards
  iintro ⟨%hf, Hb, Hp, Hx, Hd, ⟨%vs, %hv, Hv, Hn, Ht⟩, Hy, Hz⟩
  rw [ptsN_eq_bytes 4 (j + 312#64)]
  isplitl [Hn]
  · iexact Hn
  iintro Hn
  isplitr
  · ipureintro; exact hf
  iframe
  ipureintro; exact hv

/-- The goal of `xji_case` for the instruction `op` at `pc`, from the state `s` to the result
`rs` of its code. -/
def xjoGoal (E : CoPset) (Φ : Byte → IP) (f g : Regs) (os : OS) (pm : Perm) (S p pmp : Addr)
    (fi : FnInfo) (fb : List Byte) (pc op : Nat) (s : Jit.JS) (rs : Nat × Jit.JS) : IP :=
  iprop(□ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      xjcPc S pc -∗ xjcFr0 S f p -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
      xjSt (S + 0x60#64) pmp s -∗
      (∀ g', ⌜XJiT g' S p pmp pc (pc + opSize op + rs.1) rs.2⌝ -∗
        xjcPc S pc -∗ xjcFr0 S f p -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
        xjSt (S + 0x60#64) pmp rs.2 -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})

end SafeJIT.X86.Sep
