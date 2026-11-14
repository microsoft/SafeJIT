import SafeJIT.Holds
import SafeJIT.Jit.Intf.BinopFr

/-! The interface of `SafeJIT.Jit.JcFrame`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: the frame of its main loop, and the tails of the per-opcode cases. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers `jit_compile` saves. -/
def jcSaved : List Nat := [1, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
/-- The collects-feedback mask in `s5`. -/
def fbMask : BitVec 64 := 0x38dffffff00#64
/-- The register facts that hold throughout the main loop of `jit_compile` (entry registers `x`,
stack pointer `S`, function `fp`, at bytecode `pc`). -/
structure JcB (x y : Nat → BitVec 64) (S fp : Addr) (pc : Nat) : Prop where
  r0 : y 0 = 0
  r2 : y 2 = S
  r3 : y 3 = gpAddr
  r8 : y 8 = fp
  r9 : y 9 = BitVec.ofNat 64 (4 * pc)
  r19 : y 19 = BitVec.ofNat 64 (2 * pc)
  r20 : y 20 = &op_operand_bytes#64
  r21 : y 21 = fbMask
  r22 : y 22 = 41#64
  r25 : y 25 = BitVec.ofNat 64 pc
  r26 : y 26 = 18446744073709551615#64
  ro : ∀ j, j ∉ callerSaved → j ∉ jcSaved → y j = x j
/-- The registers the cases may write. -/
def jcFree : List Nat := [1, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 24, 27, 28, 29, 30, 31]
theorem jcFree_ne : ∀ r ∈ jcFree, ∀ j ∈ [0, 2, 3, 8, 9, 19, 20, 21, 22, 25, 26], j ≠ r := by decide
theorem jcFree_ro : ∀ r ∈ jcFree, r ∈ callerSaved ∨ r ∈ jcSaved := by decide
theorem JcB.upd {x y : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcB x y S fp pc) {r : Nat}
    (v : BitVec 64) (hr : r ∈ jcFree) : JcB x (updX y r v) S fp pc := by
  have hn := jcFree_ne r hr
  have e : ∀ j ∈ [0, 2, 3, 8, 9, 19, 20, 21, 22, 25, 26], updX y r v j = y j := fun j hj => by
    simp [updX, hn j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e 0 (by decide)]; exact h.r0
  · rw [e 2 (by decide)]; exact h.r2
  · rw [e 3 (by decide)]; exact h.r3
  · rw [e 8 (by decide)]; exact h.r8
  · rw [e 9 (by decide)]; exact h.r9
  · rw [e 19 (by decide)]; exact h.r19
  · rw [e 20 (by decide)]; exact h.r20
  · rw [e 21 (by decide)]; exact h.r21
  · rw [e 22 (by decide)]; exact h.r22
  · rw [e 25 (by decide)]; exact h.r25
  · rw [e 26 (by decide)]; exact h.r26
  · intro j h1 h2
    have : j ≠ r := by
      rintro rfl; rcases jcFree_ro j hr with h | h <;> contradiction
    simp [updX, this]; exact h.ro j h1 h2
theorem JcB.clob {x y y' : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcB x y S fp pc)
    (hc : Clobbers y y' callerSaved) : JcB x y' S fp pc :=
  ⟨by rw [hc 0 (by decide)]; exact h.r0, by rw [hc 2 (by decide)]; exact h.r2,
   by rw [hc 3 (by decide)]; exact h.r3, by rw [hc 8 (by decide)]; exact h.r8,
   by rw [hc 9 (by decide)]; exact h.r9, by rw [hc 19 (by decide)]; exact h.r19,
   by rw [hc 20 (by decide)]; exact h.r20, by rw [hc 21 (by decide)]; exact h.r21,
   by rw [hc 22 (by decide)]; exact h.r22, by rw [hc 25 (by decide)]; exact h.r25,
   by rw [hc 26 (by decide)]; exact h.r26, fun j h1 h2 => by rw [hc j h1]; exact h.ro j h1 h2⟩
/-- Peel register updates off a `JcB` goal. -/
macro "jcb" : tactic => `(tactic| (repeat (apply JcB.upd <;> try decide)))
/-- The registers at `400069bc`, the dispatch on the opcode `op` at `pc` (depth `d`). -/
structure JcA (x y : Nat → BitVec 64) (S fp : Addr) (codeP : Addr) (pc op d : Nat) : Prop extends
    JcB x y S fp pc where
  r18 : y 18 = BitVec.ofNat 64 (pc + opSize op)
  r27 : y 27 = BitVec.ofNat 64 (pc + opSize op)
  r24 : y 24 = BitVec.ofNat 64 d
  r23 : y 23 = BitVec.ofNat 64 op
  r28 : y 28 = BitVec.ofNat 64 op
  r11 : y 11 = codeP
/-- The registers at the jump to the case of the instruction `op` at `pc` (depth `d`). -/
structure JcR (x y : Nat → BitVec 64) (S fp : Addr) (codeP : Addr) (pc op d : Nat) : Prop extends
    JcA x y S fp codeP pc op d where
  r15 : y 15 = codeP + BitVec.ofNat 64 (pc + 1)
/-- The registers at the end of a case, which continues with the instruction at `nx`. -/
structure JcP (x y : Nat → BitVec 64) (S fp : Addr) (pc nx : Nat) : Prop extends JcB x y S fp pc where
  r18 : y 18 = BitVec.ofNat 64 nx
theorem u16_bv (m : FnCode) (j : Nat) :
    (BitVec.setWidth 64 (m.code.getD (j + 1) 0) <<< 8#6 ||| BitVec.setWidth 64 (m.code.getD j 0)) <<< 3#6 =
      BitVec.ofInt 64 ((m.u16 j : Int) * 8) := by
  have e : ∀ a b : BitVec 8, (BitVec.setWidth 64 b <<< 8#6 ||| BitVec.setWidth 64 a) <<< 3#6 =
      (BitVec.setWidth 64 a + BitVec.setWidth 64 b * 256#64) * 8#64 := by intro a b; bv_decide
  rw [e, show ((m.u16 j : Int) * 8) = ((m.u16 j * 8 : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast]
  unfold FnCode.u16 FnCode.byte
  apply BitVec.eq_of_toNat_eq
  have := (m.code.getD j 0).isLt; have := (m.code.getD (j + 1) 0).isLt
  simp; omega
theorem ldxCode_le (rd b : Nat) (off : Int) (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (ldxCode rd b off).length ≤ 4 := by
  have := liCode_short T6 off h1 h2
  unfold ldxCode; split <;> simp <;> omega
theorem sdxCode_le (rd b : Nat) (off : Int) (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (sdxCode rd b off).length ≤ 4 := by
  have := liCode_short T6 off h1 h2
  unfold sdxCode; split <;> simp <;> omega
theorem JcP.mk15 {x z y' : Nat → BitVec 64} {S fp : Addr} {pc nx : Nat} (g : JcB x z S fp pc)
    (h18 : z 18 = BitVec.ofNat 64 nx) (hy : ∀ j, j ≠ 15 → y' j = z j) : JcP x y' S fp pc nx := by
  have e : y' = updX z 15 (y' 15) := by
    funext j; by_cases hj : j = 15
    · subst hj; simp [updX]
    · simp [updX, hj, hy j hj]
  rw [e]
  exact ⟨g.upd _ (by decide), by simp [updX, h18]⟩
variable [G : EngineGS]

/-- `pc_map` of the `struct J` at `j`. -/
def jPcMap (j : Addr) (P : List Int) : IP := iprop(∃ p : Addr, ptsN (j + 24#64) (.own 1) rwPerm 8 p ∗
  mblock p (4 * P.length) (codeBytes (P.map (BitVec.ofInt 32))))
/-- `deopt_exit`/`epilogue` of the `struct J` at `j`. -/
def jDE (j : Addr) (de ep : Nat) : IP := iprop(ptsN (j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 de) ∗
  ptsN (j + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ep))
/-- What the main loop of `jit_compile` (stack pointer `S`, `struct J` at `S + 32`) works on beyond
`gbW`: 12 more free slots, the spill slot at `S`, `pc_map`, the exits and the feedback bytes. -/
def jcX (S fbp : Addr) (fb : List Byte) (s : JS) : IP :=
  iprop(slots (S - 464) 12 ∗ (∃ w : BitVec 64, ptsN S (.own 1) rwPerm 8 w) ∗ jPcMap (S + 32) s.pcMap ∗
    jDE (S + 32) s.deoptExit s.epilogue ∗ bytesQ fbp (.own 1) rwPerm fb)
theorem jcX_of {S fbp : Addr} {fb : List Byte} {s s' : JS} (h1 : s'.pcMap = s.pcMap)
    (h2 : s'.deoptExit = s.deoptExit) (h3 : s'.epilogue = s.epilogue) : jcX S fbp fb s ⊢ jcX S fbp fb s' := by
  unfold jcX; rw [h1, h2, h3]
def jcW (os : OS) (S fp fbp : Addr) (fb : List Byte) (s : JS) : IP :=
  iprop(gbW os (S + 32) fp (.own 1) S s ∗ jcX S fbp fb s)
/-- The continuation of a case: the stub (if there are guards) with the result `r` of `genInsn`. -/
abbrev jcK (x f : Nat → BitVec 64) (os : OS) (S fp fbp : Addr) (fb : List Byte) (Φ : Byte → IP)
    (pc op : Nat) (r : Nat × JS) : IP :=
  iprop(∀ y', ⌜JcP x y' S fp pc (pc + opSize op + r.1)⌝ -∗ jcW os S fp fbp fb r.2 -∗
    WP (AExpr.run ⟨if r.2.guards.length = 0 then &jit_compile+0x364#64 else &jit_compile+0x870#64, y', f⟩) {{ Φ }})
/-- A call of `LDX(j, rd, base, off)`. -/
spec_theorem w_ldx {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {rd base : Nat} {off : Int} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 rd) (h12 : y 12 = BitVec.ofNat 64 base)
    (h13 : y 13 = BitVec.ofInt 64 off) (hrd : rd < 32) (hb : base < 32) (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (LDX rd base off) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&LDX#64, y, f⟩) {{ Φ }}

/-- The tail of most cases: go to the stub if the instruction has guards. -/
spec_theorem jc_tail {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {S fp fbp : Addr} {fb : List Byte} {s : JS}
    {pc : Addr} (hpc : pc = &jit_compile+0x10e0#64 ∨ pc = &jit_compile+0xab8#64 ∨ pc = &jit_compile+0x9fc#64 ∨ pc = &jit_compile+0xb14#64 ∨ pc = &jit_compile+0x7c4#64 ∨ pc = &jit_compile+0xe18#64 ∨ pc = &jit_compile+0xe3c#64 ∨ pc = &jit_compile+0xe84#64 ∨ pc = &jit_compile+0xef4#64 ∨ pc = &jit_compile+0xf98#64 ∨ pc = &jit_compile+0x1010#64) (hy0 : y 0 = 0) (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) :
    ⊢ textCode -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜∀ j, j ≠ 15 → y' j = y j⌝ -∗ jcW os S fp fbp fb s -∗
        WP (AExpr.run ⟨if s.guards.length = 0 then &jit_compile+0x364#64 else &jit_compile+0x870#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }}

/-- The case tail `lw; bnez → j stub; j &jit_compile+0x364`. -/
spec_theorem jc_tail2 {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {S fp fbp : Addr} {fb : List Byte} {s : JS}
    {pc : Addr} (hpc : pc = &jit_compile+0x14d4#64 ∨ pc = &jit_compile+0x1520#64 ∨ pc = &jit_compile+0x131c#64 ∨ pc = &jit_compile+0x13b8#64) (hy0 : y 0 = 0)
    (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) :
    ⊢ textCode -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜∀ j, j ≠ 15 → y' j = y j⌝ -∗ jcW os S fp fbp fb s -∗
        WP (AExpr.run ⟨if s.guards.length = 0 then &jit_compile+0x364#64 else &jit_compile+0x870#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }}

/-- `GET_GLOBAL`. -/
spec_theorem jc_getg {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc d : Nat}
    (h : JcR x y S fp fi.codeP pc Op.GET_GLOBAL d) (hfc : i.fc = fi.fc) (hpcl : pc + 2 < fi.fc.code.length)
    (hd : d < s.stype.length) (hn : fi.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 14 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.GET_GLOBAL (exec (genInsn pc Op.GET_GLOBAL d) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xe90#64, y, f⟩) {{ Φ }}
