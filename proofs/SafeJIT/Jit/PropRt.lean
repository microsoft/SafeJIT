import SafeJIT.Jit.ObjRt

/-!
# JIT code for `GET_PROP` and `SET_PROP`
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep

def gpH : List W := [0x3055293#32, 0x3a0313#32, 73568867#32, 0x1051293#32, 0x102d293#32, 0x2e303#32,
  0x400693#32, 47388771#32, 0x82b303#32, 0x5b683#32, 47387235#32, 0x85b683#32, 433763#32, 0x145e683#32,
  0x102b283#32, 0x369693#32, 0xd282b3#32, 0x2b503#32]

def gpW (n : Nat) : List W :=
  gpH ++ encJ (((3 + n : Nat) : Int) * 4) 0 :: spillCode 0 n ++ [0x48b3283#32, 0x280e7#32]

theorem retJ_111 (off : Int) : retJ 111#32 off = encJ off 0 := by
  simp only [retJ, encJ]; generalize BitVec.ofInt 21 off = b; unfold W; bv_decide

theorem exec_gp (pc : Nat) (d : Int) (i : JIn) (s : JS)
    (o1 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + (d - 1)) * 8) (o2 : ((i.fc.nlocals : Int) + (d - 1)) * 8 < 2 ^ 63) :
    (exec (genGetProp pc d) i s).2 = { s with
      buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + (d - 1)) * 8) ++ liCode A1 (icAddr i pc) ++
        gpW (nlr i) ++ sdxCode A0 S1 (((i.fc.nlocals : Int) + (d - 1)) * 8),
      stype := s.stype.set (d - 1).toNat AT_UNKNOWN, ssrc := s.ssrc.set (d - 1).toNat (-1) } := by
  have hl1 : -2 ^ 63 ≤ icAddr i pc := by unfold icAddr; have := @BitVec.le_toInt 64 (i.ics + BitVec.ofNat 64 (IC_SIZE * i.fc.u16 (pc + 1))); omega
  have hl2 : icAddr i pc < 2 ^ 63 := by unfold icAddr; have := @BitVec.toInt_lt 64 (i.ics + BitVec.ofNat 64 (IC_SIZE * i.fc.u16 (pc + 1))); omega
  have hn := nlr_le i
  rw [exec_genGetProp]
  simp only [loadStack_exec, exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) _ o1 o2,
    exec_LI (show A1 < 32 by decide) _ hl1 hl2, exec_put, exec_patchTo,
    exec_storeStack (show A0 < 32 by decide) _ _ o1 o2]
  generalize s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + (d - 1)) * 8) ++ liCode A1 (icAddr i pc) = P
  generalize nlr i = n at hn ⊢
  have hp : ∀ a b : Nat, poff (P.length + a) (P.length + b) = ((b : Int) - a) * 4 := by
    intro a b; unfold poff; push_cast; omega
  have hp2 : poff (P.length + 18) (P.length + 19 + (n + 2)) = (((3 + n : Nat) : Int) * 4) := by
    unfold poff; push_cast; omega
  simp only [icW, List.append_assoc, List.cons_append, List.nil_append, hp, hp2,
    List.set_append_right _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  simp (config := {decide := true}) [patchW, patchOk, retB, encB, gpW, gpH, retJ_111]
  intro h; unfold NLREG at hn; omega

def spH : List W := [0x3055293#32, 0x3a0313#32, 73569891#32, 0x1051293#32, 0x102d293#32, 0x2e303#32,
  0x400693#32, 47389795#32, 0x82b303#32, 0x5b683#32, 47388259#32, 0x145e683#32, 0x102b303#32, 0x369693#32,
  0xd30333#32, 0xc33023#32, 0x85b683#32, 427107#32, 0xd2b423#32, 0x60513#32]

def spW (n : Nat) : List W :=
  spH ++ encJ (((3 + n : Nat) : Int) * 4) 0 :: spillCode 0 n ++ [0x50b3283#32, 0x280e7#32]

theorem exec_sp (pc : Nat) (d : Int) (i : JIn) (s : JS)
    (o1 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + (d - 2)) * 8) (o2 : ((i.fc.nlocals : Int) + (d - 2)) * 8 < 2 ^ 63)
    (o3 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + (d - 1)) * 8) (o4 : ((i.fc.nlocals : Int) + (d - 1)) * 8 < 2 ^ 63) :
    (exec (genSetProp pc d) i s).2 = { s with
      buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + (d - 2)) * 8) ++ liCode A1 (icAddr i pc) ++
        ldxCode A2 S1 (((i.fc.nlocals : Int) + (d - 1)) * 8) ++ spW (nlr i) ++
        sdxCode A0 S1 (((i.fc.nlocals : Int) + (d - 2)) * 8),
      stype := s.stype.set (d - 2).toNat (s.stype.getD (d - 1).toNat 0),
      ssrc := s.ssrc.set (d - 2).toNat (-1) } := by
  have hl1 : -2 ^ 63 ≤ icAddr i pc := by unfold icAddr; have := @BitVec.le_toInt 64 (i.ics + BitVec.ofNat 64 (IC_SIZE * i.fc.u16 (pc + 1))); omega
  have hl2 : icAddr i pc < 2 ^ 63 := by unfold icAddr; have := @BitVec.toInt_lt 64 (i.ics + BitVec.ofNat 64 (IC_SIZE * i.fc.u16 (pc + 1))); omega
  have hn := nlr_le i
  rw [exec_genSetProp]
  simp only [loadStack_exec, exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) _ o1 o2,
    exec_LDX (show A2 < 32 by decide) (show S1 < 32 by decide) _ o3 o4,
    exec_LI (show A1 < 32 by decide) _ hl1 hl2, exec_put, exec_patchTo,
    exec_storeStack (show A0 < 32 by decide) _ _ o1 o2]
  generalize s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + (d - 2)) * 8) ++ liCode A1 (icAddr i pc) ++
    ldxCode A2 S1 (((i.fc.nlocals : Int) + (d - 1)) * 8) = P
  generalize nlr i = n at hn ⊢
  have hp : ∀ a b : Nat, poff (P.length + a) (P.length + b) = ((b : Int) - a) * 4 := by
    intro a b; unfold poff; push_cast; omega
  have hp2 : poff (P.length + 20) (P.length + 21 + (n + 2)) = (((3 + n : Nat) : Int) * 4) := by
    unfold poff; push_cast; omega
  simp only [icW, List.append_assoc, List.cons_append, List.nil_append, hp, hp2,
    List.set_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  simp (config := {decide := true}) [patchW, patchOk, retB, encB, spW, spH, retJ_111]
  intro h; unfold NLREG at hn; omega

theorem gpW_split (n : Nat) : gpW n = (gpH ++ [encJ (((3 + n : Nat) : Int) * 4) 0]) ++ (spillCode 0 n ++
    [(Instr.ld (rg T0) (rg S6) (BitVec.ofInt 12 ((H_GET_PROP * 8 : Nat) : Int))).encode,
     (Instr.jalr (rg RA) (rg T0) (BitVec.ofInt 12 0)).encode]) := by
  have e1 : (Instr.ld (rg T0) (rg S6) (BitVec.ofInt 12 ((H_GET_PROP * 8 : Nat) : Int))).encode = 0x48b3283#32 := by decide
  have e2 : (Instr.jalr (rg RA) (rg T0) (BitVec.ofInt 12 0)).encode = 0x280e7#32 := by decide
  rw [e1, e2]; simp [gpW]

theorem spW_split (n : Nat) : spW n = (spH ++ [encJ (((3 + n : Nat) : Int) * 4) 0]) ++ (spillCode 0 n ++
    [(Instr.ld (rg T0) (rg S6) (BitVec.ofInt 12 ((H_SET_PROP * 8 : Nat) : Int))).encode,
     (Instr.jalr (rg RA) (rg T0) (BitVec.ofInt 12 0)).encode]) := by
  have e1 : (Instr.ld (rg T0) (rg S6) (BitVec.ofInt 12 ((H_SET_PROP * 8 : Nat) : Int))).encode = 0x50b3283#32 := by decide
  have e2 : (Instr.jalr (rg RA) (rg T0) (BitVec.ofInt 12 0)).encode = 0x280e7#32 := by decide
  rw [e1, e2]; simp [spW]

@[simp] theorem gpW_length (n : Nat) : (gpW n).length = 21 + n := by simp [gpW, gpH]; omega
@[simp] theorem spW_length (n : Nat) : (spW n).length = 23 + n := by simp [spW, spH]; omega

open Iris Iris.BI Iris.ProgramLogic Iris.Std Std SafeJIT.Image

theorem exec_callHelper (h : Nat) (i : JIn) (s : JS) :
    (exec (callHelper h) i s).2 = { s with buf := s.buf ++ spillCode 0 (nlr i) ++
      [(Instr.ld (rg T0) (rg S6) (BitVec.ofInt 12 ((h * 8 : Nat) : Int))).encode,
       (Instr.jalr (rg RA) (rg T0) (BitVec.ofInt 12 0)).encode] } := by
  simp [callHelper, exec_bind, exec_spillLocals, LD_eq _ (show T0 < 32 by decide) (show S6 < 32 by decide),
    JALR_eq _ (show RA < 32 by decide) (show T0 < 32 by decide)]

/-- The code facts of words that the final code holds, after a state that ends with neither fixups
nor guards. -/
theorem CF.ofSeg {i : JIn} {q : Nat} {s : JS} {ws : List W} (hs : StW s)
    (hS : Seg (compile i).buf s.buf.length ws) :
    CF i q { s with failed := false } { s with buf := s.buf ++ ws, failed := false } := by
  refine ⟨rfl, fun k hk1 hk2 => ?_⟩
  dsimp only at hk1 hk2; simp only [List.length_append] at hk2
  have e := hS (k - s.buf.length) (by omega)
  rw [show s.buf.length + (k - s.buf.length) = k by omega] at e
  have hlt : k < (compile i).buf.length := by
    have : (ws[k - s.buf.length]?).isSome := by simp; omega
    rw [← e] at this; simpa using this
  refine ⟨hlt, fun t h => absurd (hs.1.1 _ h) (by simp; omega), fun _ h => absurd (hs.2 _ h) (by omega),
    fun _ _ => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_lt_succ (Nat.lt_succ_of_le hk1)), e]

section
variable [G : EngineGS]
variable {E : CoPset} {B : Addr} {C : List W} {n : Nat} {x f : Nat → BitVec 64} {Φ : Byte → IP}

theorem wp_jit_slli {rd a : Nat} {sh : BitVec 6}
    (hC : C[n]? = some (Instr.slli (rg rd) (rg a) sh).encode) (hrd : rd < 32) (ha : a < 32) :
    ⊢ codeAt B C -∗
      ▷ WP (AExpr.run ⟨ipc B (n + 1), updX x rd (x a <<< sh), f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  iapply (wp_jit_reg (r := ⟨ipc B n, x, f⟩) hC rfl (by simp) rfl
    (fun _ _ => by simp only [Instr.next, ARegs.st, AState.regs, toNat_rg hrd, toNat_rg ha, ipc_add4])) $$ Hc H

theorem wp_jit_srli {rd a : Nat} {sh : BitVec 6}
    (hC : C[n]? = some (Instr.srli (rg rd) (rg a) sh).encode) (hrd : rd < 32) (ha : a < 32) :
    ⊢ codeAt B C -∗
      ▷ WP (AExpr.run ⟨ipc B (n + 1), updX x rd (x a >>> sh), f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  iapply (wp_jit_reg (r := ⟨ipc B n, x, f⟩) hC rfl (by simp) rfl
    (fun _ _ => by simp only [Instr.next, ARegs.st, AState.regs, toNat_rg hrd, toNat_rg ha, ipc_add4])) $$ Hc H

theorem wp_jit_add {rd a b : Nat}
    (hC : C[n]? = some (Instr.add (rg rd) (rg a) (rg b)).encode) (hrd : rd < 32) (ha : a < 32) (hb : b < 32) :
    ⊢ codeAt B C -∗
      ▷ WP (AExpr.run ⟨ipc B (n + 1), updX x rd (x a + x b), f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  iapply (wp_jit_reg (r := ⟨ipc B n, x, f⟩) hC rfl (by simp) rfl
    (fun _ _ => by simp only [Instr.next, ARegs.st, AState.regs, toNat_rg hrd, toNat_rg ha, toNat_rg hb,
      ipc_add4])) $$ Hc H

theorem wp_jit_lwu {rd base : Nat} {off : BitVec 12} {a : Addr} {dq : DFrac} {p : Perm} {w : BitVec 32}
    (hC : C[n]? = some (Instr.lwu (rg rd) (rg base) off).encode) (hrd : rd < 32) (hb : base < 32)
    (ha : x base + off.signExtend 64 = a) (hal : a.toNat % 4 = 0) (hpr : p.r = true) :
    ⊢ codeAt B C -∗ ptsN a dq p 4 w -∗
      ▷ (ptsN a dq p 4 w -∗ WP (AExpr.run ⟨ipc B (n + 1), updX x rd (w.setWidth 64), f⟩)
        @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp H
  iapply (wp_jit_load (r := ⟨ipc B n, x, f⟩) (k := 4) (w := w) hC rfl (by simp) rfl
    (by simp only [toNat_rg hb]; exact ha) (by decide) hal hpr) $$ Hc Hp
  iintro !> Hp %fl %m %hld
  simp only [Instr.next, ARegs.st, AState.regs, toNat_rg hb, toNat_rg hrd, ha] at hld ⊢
  simp only [hld, Option.getD_some, ipc_add4]
  iapply H $$ Hp

end

section
variable [G : EngineGS] [HG : HeapGS]

omit G HG in
theorem kind_code4 {k : Kind} (h : k.code = 4#32) : k = .obj := by
  cases k <;> simp_all [Kind.code] <;> exact absurd h (by decide)

/-- Open the heap at the object `p`, inside the runtime's world. -/
theorem rtWorld_objO {p : Addr} :
    ⊢ objAt p .obj -∗ rtWorld -∗ objBodyO p ∗ (objBodyO p -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  ihave Hb := (show objBody p Kind.obj ⊢ objBodyO p from .rfl) $$ Hb
  iframe Hb
  iintro Hb
  ihave HH := Hcl $$ [Hb]
  · unfold objBody; iexact Hb
  unfold rtWorld; iexists os; iframe

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

omit G HG in
theorem gpW_le : 174 ≤ jeW - 14 + vcW ε.nj (ε.d + 1) := by
  unfold vcW vcR; omega

/-- The miss path of `GET_PROP`: the call of `rt_get_prop` at `L + 19`. The caller lends the inline
cache cell out of the spilled frame. -/
theorem wp_gpMiss {L nm : Nat} {v a : BitVec 64} {s0 : JS} (hr : RegsOk ε x ls)
    (hls : ls.length = ε.i.fc.nlocals) (hv : x A0 = v) (ha : x A1 = a)
    (hal : a.toNat % 8 = 0) (hs0 : StW s0) (hl0 : s0.buf.length = L + 19)
    (hc0 : CF ε.i q s0 (exec (callHelper H_GET_PROP) ε.i s0).2) :
    ⊢ jCtx ε Φ -∗ □ valOk v -∗ □ propName nm -∗ jRes ε Φ ls st -∗
      ▷ (jResM ε Φ ls st ==∗ icCell a nm ∗
        slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * 174)) 174 ∗ rtWorld ∗ joinSt ε.nj ∗
        (∀ x', ⌜RegsOk ε x' ls⌝ -∗ □ valOk (x' A0) -∗ icCell a nm -∗
          slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * 174)) 174 -∗ rtWorld -∗ joinSt ε.nj -∗
          WP (AExpr.run ⟨ipc ε.B (L + 21 + nlr ε.i), x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B (L + 19), x, f⟩) {{ Φ }} := by
  iintro #Hj #Hv #Hpn R K
  rw [← hl0]
  have hv10 : x 10 = v := hv
  have ha11 : x 11 = a := ha
  iapply (wp_rtCallG (W := 174) (Q := iprop(□ valOk v ∗ □ propName nm ∗ icCell a nm))
    (Q2 := fun x' => iprop(□ valOk (x' 10) ∗ icCell a nm))
    (show H_GET_PROP < 11 by decide) gpW_le
    (fun y h0 h3 h16 hsl h10 h11 h12 => by
      iintro #HC #HΦ ⟨#Hv, #Hpn, Hi⟩ Hl HW K
      rw [show helperFn H_GET_PROP = &rt_get_prop#64 by decide]
      have spec := rt_get_prop_spec (x := y) (f := f) (Φ := Φ) (pm := ε.pm) (n := nm) h0 h3 h16
        (by omega) (by rw [h11, ha11]; exact hal)
      rw [h10, h11, hv10, ha11, show (1392 : BitVec 64) = BitVec.ofNat 64 (8 * 174) from rfl] at spec
      iapply spec $$ HC Hv Hpn Hi Hl HW HΦ
      iintro %x' %hcl #Hv' Hi Hl HW
      iapply K $$ %x' %hcl [Hi] Hl HW
      isplitl []
      · imodintro; iexact Hv'
      · iexact Hi)
    hr hls hs0 hc0) $$ Hj R
  iintro !> R
  imod K $$ R with ⟨Hi, Hl, HW, HJ, K⟩
  imodintro
  isplitl [Hi]
  · isplitl []; · imodintro; iexact Hv
    isplitl []; · imodintro; iexact Hpn
    iexact Hi
  iframe Hl HW HJ
  iintro %x' %hr' ⟨#Hv', Hi⟩ Hl HW HJ
  rw [callHelper_len, hl0, show L + 19 + nlr ε.i + 2 = L + 21 + nlr ε.i by omega]
  iapply K $$ %x' %hr' [] Hi Hl HW HJ
  imodintro; rw [show x' A0 = x' 10 from rfl]; iexact Hv'


set_option hygiene false in
/-- The `GET_PROP` miss after opening the object. -/
macro "gp_miss" : tactic => `(tactic| (
  ihave HW := Hcl $$ [Hcap Hsh Hdp Hm]
  · iexists sh, ns, vs; isplitl [Hcap Hsh Hdp Hm]
    · iexists cap, d, rest; iframe; ipureintro; exact hc
    isplit
    · iexact Hsa
    · iexact Hvs
  icases K with ⟨K, -⟩
  iapply K $$ %_ %(fun j h1 h2 h3 => by simp [updX, h1, h2, h3]) [Hi0 Hi1 Hi2 Hi3] HW
  unfold icCell; iexists w0, w1, w3; iframe; iexact Hok))

set_option hygiene false in
macro "gpc " k:num : tactic => `(tactic| (rw [hS $k (by decide)]; first | decide | (simp only [Int.natCast_add, Int.add_sub_add_left]; decide)))

/-- The inline part of `GET_PROP` (`gpW`, from `L`): the cache hit loads the property into `a0`
and jumps to `L + 21`; anything else goes to the call at `L + 19`. -/
theorem wp_gpBody {B : Addr} {C : List W} {L nm n : Nat} {v a : BitVec 64} (hn : n ≤ 5)
    (hS : Seg C L (gpW n)) (hx0 : x 0 = 0) (h20 : x 20 = BitVec.ofInt 64 TAG_INT) (hv : x 10 = v) (ha : x 11 = a)
    (hal : a.toNat % 8 = 0) :
    ⊢ codeAt B C -∗ □ valOk v -∗ icCell a nm -∗ rtWorld -∗
      ((∀ x', ⌜∀ j, j ≠ 5 → j ≠ 6 → j ≠ 13 → x' j = x j⌝ -∗ icCell a nm -∗ rtWorld -∗
          WP (AExpr.run ⟨ipc B (L + 19), x', f⟩) {{ Φ }}) ∧
        (∀ x', ⌜∀ j, j ≠ 5 → j ≠ 6 → j ≠ 13 → j ≠ 10 → x' j = x j⌝ -∗ □ valOk (x' 10) -∗ icCell a nm -∗
          rtWorld -∗ WP (AExpr.run ⟨ipc B (L + 21 + n), x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc B L, x, f⟩) {{ Φ }} := by
  iintro #Hc #Hv Hi HW K
  rw [gpW_split] at hS
  obtain ⟨hS1, hJ⟩ := Seg.append.1 hS
  obtain ⟨hS, hJ⟩ := Seg.append.1 hS1
  have c0 : C[L + 0]? = some (Instr.srli (rg 5) (rg 10) (BitVec.ofInt 6 48)).encode := by gpc 0
  have c1 : C[L + 1]? = some (Instr.addi (rg 6) (rg 20) (BitVec.ofInt 12 3)).encode := by gpc 1
  have c2 : C[L + 2]? = some (brInstr 1 (rg 5) (rg 6) ((((L + 19 : Nat) : Int) - ((L + 2 : Nat) : Int)) * 4)).encode := by gpc 2
  iapply (wp_jit_srli c0 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_addi c1 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_br c2 (Or.inr (Or.inl rfl)) (by decide) (by decide) (by omega) (by omega)) $$ Hc
  inext
  ihave Hv' := (show valOk v ⊢ iprop(⌜v >>> 48 ≠ 0xFFFC#64⌝ ∨ ∃ k, ⌜v >>> 48 = 0xFFFC#64⌝ ∗
      objAt (v &&& ptrMask) k) by
    unfold valOk; iintro (%hn | %hs | H)
    · ileft; ipureintro; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · ileft; ipureintro; obtain ⟨h1, -⟩ := hs; bv_decide
    · iright; iexact H) $$ Hv
  have e5 : (BitVec.ofInt 6 48) = 48#6 := by decide
  have e6 : BitVec.ofInt 64 TAG_INT + 3#64 = 0xFFFC#64 := by decide
  icases Hv' with (%hn | ⟨%k, %ht, #Ho⟩)
  · rw [if_pos (by simp only [brCond, updX]; simp [hv, h20, e6, hn])]
    icases K with ⟨K, -⟩
    iapply K $$ %_ %(fun j h1 h2 h3 => by simp [updX, h1, h2]) Hi HW
  rw [if_neg (by simp only [brCond, updX]; simp [hv, h20, e6, ht])]
  have c3 : C[L + 3]? = some (Instr.slli (rg 5) (rg 10) (BitVec.ofInt 6 16)).encode := by gpc 3
  have c4 : C[L + 4]? = some (Instr.srli (rg 5) (rg 5) (BitVec.ofInt 6 16)).encode := by gpc 4
  have c5 : C[L + 5]? = some (Instr.lwu (rg 6) (rg 5) (BitVec.ofInt 12 0)).encode := by gpc 5
  have c6 : C[L + 6]? = some (Instr.addi (rg 13) (rg 0) (BitVec.ofInt 12 4)).encode := by gpc 6
  have c7 : C[L + 7]? = some (brInstr 1 (rg 6) (rg 13)
    ((((L + 19 : Nat) : Int) - ((L + 7 : Nat) : Int)) * 4)).encode := by gpc 7
  ihave %hpa := objAt_pure $$ Ho
  ihave ⟨%dq, Ht, Hret⟩ := rtWorld_ty $$ HW Ho
  iapply (wp_jit_slli c3 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_srli c4 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_lwu c5 (by decide) (by decide) (by simp [updX, hv]; unfold ptrMask; bv_decide) (by omega) rfl) $$ Hc Ht
  iintro !> Ht
  ihave HW := Hret $$ Ht
  iapply (wp_jit_addi c6 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_br c7 (Or.inr (Or.inl rfl)) (by decide) (by decide) (by omega) (by omega)) $$ Hc
  inext
  by_cases hk : k = .obj
  rotate_left
  · have hk4 : k.code ≠ 4#32 := fun h => hk (kind_code4 h)
    rw [if_pos (by simp only [brCond, updX]; simp [hx0]; bv_decide)]
    icases K with ⟨K, -⟩
    iapply K $$ %_ %(fun j h1 h2 h3 => by simp [updX, h1, h2, h3]) Hi HW
  subst hk
  rw [if_neg (by simp only [brCond, updX]; simp [hx0]; decide)]
  have c8 : C[L + 8]? = some (Instr.ld (rg 6) (rg 5) (BitVec.ofInt 12 8)).encode := by gpc 8
  have c9 : C[L + 9]? = some (Instr.ld (rg 13) (rg 11) (BitVec.ofInt 12 0)).encode := by gpc 9
  have c10 : C[L + 10]? = some (brInstr 1 (rg 6) (rg 13)
    ((((L + 19 : Nat) : Int) - ((L + 10 : Nat) : Int)) * 4)).encode := by gpc 10
  have c11 : C[L + 11]? = some (Instr.ld (rg 13) (rg 11) (BitVec.ofInt 12 8)).encode := by gpc 11
  have c12 : C[L + 12]? = some (brInstr 1 (rg 13) (rg 0)
    ((((L + 19 : Nat) : Int) - ((L + 12 : Nat) : Int)) * 4)).encode := by gpc 12
  ihave ⟨Hb, Hcl⟩ := rtWorld_objO $$ Ho HW
  unfold objBodyO objRaw
  icases Hb with ⟨%sh, %ns, %vs, ⟨%cap, %d, %rest, %hc, Hcap, Hsh, Hdp, Hm⟩, #Hsa, #Hvs⟩
  icases (show icCell a nm ⊢ iprop(∃ (sh nx : BitVec 64) (sl : BitVec 32),
    ptsN a (.own 1) rwPerm 8 sh ∗ ptsN (a + 8#64) (.own 1) rwPerm 8 nx ∗
    ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nm) ∗ ptsN (a + 20#64) (.own 1) rwPerm 4 sl ∗
    icOk nm sh nx sl) from .rfl) $$ Hi with ⟨%w0, %w1, %w3, Hi0, Hi1, Hi2, Hi3, #Hok⟩
  have hal20 : (a + 20#64).toNat % 4 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hal8 : (a + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hp8 : ((v &&& ptrMask) + 8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl]; omega
  have hp16 : ((v &&& ptrMask) + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl]; omega
  iapply (wp_jit_ld c8 (by decide) (by decide) (by simp [updX, hv]; unfold ptrMask; bv_decide) hp8 rfl) $$ Hc Hsh
  iintro !> Hsh
  iapply (wp_jit_ld c9 (by decide) (by decide) (by simp [updX, ha]) hal rfl) $$ Hc Hi0
  iintro !> Hi0
  iapply (wp_jit_br c10 (Or.inr (Or.inl rfl)) (by decide) (by decide) (by omega) (by omega)) $$ Hc
  inext
  by_cases hb1 : sh = w0
  rotate_left
  · rw [if_pos (by simp only [brCond, updX]; simp [hb1])]
    gp_miss
  rw [if_neg (by simp only [brCond, updX]; simp [hb1])]
  iapply (wp_jit_ld c11 (by decide) (by decide) (by simp [updX, ha]) hal8 rfl) $$ Hc Hi1
  iintro !> Hi1
  iapply (wp_jit_br c12 (Or.inr (Or.inl rfl)) (by decide) (by decide) (by omega) (by omega)) $$ Hc
  inext
  by_cases hb2 : w1 = 0
  rotate_left
  · rw [if_pos (by simp only [brCond, updX]; simpa [hx0] using hb2)]
    gp_miss
  rw [if_neg (by simp only [brCond, updX]; simp [hb2, hx0])]
  have c13 : C[L + 13]? = some (Instr.lwu (rg 13) (rg 11) (BitVec.ofInt 12 20)).encode := by gpc 13
  have c14 : C[L + 14]? = some (Instr.ld (rg 5) (rg 5) (BitVec.ofInt 12 16)).encode := by gpc 14
  have c15 : C[L + 15]? = some (Instr.slli (rg 13) (rg 13) (BitVec.ofInt 6 3)).encode := by gpc 15
  have c16 : C[L + 16]? = some (Instr.add (rg 5) (rg 5) (rg 13)).encode := by gpc 16
  have c17 : C[L + 17]? = some (Instr.ld (rg 10) (rg 5) (BitVec.ofInt 12 0)).encode := by gpc 17
  have c18 : C[L + 18]? = some (jalInstr (rg 0)
    ((((L + 21 + n : Nat) : Int) - ((L + 18 : Nat) : Int)) * 4)).encode := by
    have := (Seg.cons.1 hJ).1
    rw [show L + gpH.length = L + 18 from rfl] at this
    rw [this, encJ_eq _ (by decide), show (((L + 21 + n : Nat) : Int) - ((L + 18 : Nat) : Int)) * 4 =
      (((3 + n : Nat) : Int)) * 4 by push_cast; omega]
  subst hb1 hb2
  ihave %hs0 := shapeAt_ne0 $$ Hsa
  ihave ⟨%ns', Hsa', Hc'⟩ := (show icOk nm sh 0 w3 ⊢ iprop(∃ ns', shapeAt sh ns' ∗
      (⌜(0 : Addr) = 0 ∧ w3.toNat < ns'.length⌝ ∨ ⌜(0 : Addr) ≠ 0 ∧ w3.toNat = ns'.length ∧ ns'.length < 4⌝ ∗
        shapeAt 0 (nm :: ns'))) by
      unfold icOk; iintro (%h | H)
      · exact absurd h hs0
      · iexact H) $$ Hok
  ihave %he := shapeAt_agree $$ Hsa Hsa'
  subst he
  icases Hc' with (%⟨-, hsl⟩ | ⟨%⟨h, -⟩, -⟩)
  rotate_left
  · exact absurd rfl h
  have hmv : w3.toNat < vs.length := by omega
  unfold mblock
  icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
  ihave ⟨He, Hbc⟩ := arr_elem vs rest w3.toNat d hmv $$ Hb
  have hd16 : d.toNat % 16 = 0 := hmb.1
  have e : BitVec.setWidth 64 w3 <<< 3 = BitVec.ofNat 64 (8 * w3.toNat) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  iapply (wp_jit_lwu c13 (by decide) (by decide) (by simp [updX, ha]) hal20 rfl) $$ Hc Hi3
  iintro !> Hi3
  iapply (wp_jit_ld c14 (by decide) (by decide) (by simp [updX, hv]; unfold ptrMask; bv_decide) hp16 rfl) $$ Hc Hdp
  iintro !> Hdp
  iapply (wp_jit_slli c15 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_add c16 (by decide) (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_ld c17 (by decide) (by decide) (by simp [updX, e]) (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) rfl) $$ Hc He
  iintro !> He
  iapply (wp_jit_j c18 (by omega) (by omega)) $$ Hc
  inext
  ihave Hb := Hbc $$ He
  ihave HW := Hcl $$ [Hcap Hsh Hdp Hbh Hbp Hb]
  · iexists sh, ns, vs; isplitl [Hcap Hsh Hdp Hbh Hbp Hb]
    · iexists cap, d, rest; iframe; ipureintro; exact ⟨hc, hmb⟩
    isplit
    · iexact Hsa
    · iexact Hvs
  icases K with ⟨-, K⟩
  iapply K $$ %_ %(fun j h1 h2 h3 h4 => by simp [updX, h1, h2, h3, h4]) [] [Hi0 Hi1 Hi2 Hi3] HW
  · imodintro
    simp (config := { decide := true }) only [updX, if_true]
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hmv)) $$ Hvs
  · unfold icCell; iexists sh, 0, w3; iframe; iexact Hok
end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

theorem jCtx_obj : jCtx ε Φ ⊢ ⌜ε.i.ics = ε.fi.icsP ∧ ε.i.fc = ε.fi.fc⌝ ∗ objAt ε.p (.fn ε.fi) := by
  unfold jCtx; iintro ⟨%hc, -, #Ho, -⟩
  isplitl []; · ipureintro; exact ⟨hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hc.2.1⟩
  iexact Ho


/-- Borrow the world and the globals out of `jRes`. -/
theorem jRes_worldG : jRes ε Φ ls st ⊢ rtWorld ∗ globalsInv ∗ (rtWorld -∗ globalsInv -∗ jRes ε Φ ls st) := by
  unfold jRes jResM
  iintro ⟨%lm, %hl, ⟨%hN, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩, #Hl⟩
  iframe HW HG
  iintro HW HG
  iexists lm
  isplitr; · ipureintro; exact hl
  isplitr []
  · isplitl []; · ipureintro; exact hN
    iframe
    isplitl [HW]; · iexact HW
    isplitl [HG]; · iexact HG
    isplitl [HJ]; · iexact HJ
    iexact HD
  iexact Hl

/-- `GET_PROP` on the stack `st ++ [v]`. -/
theorem wp_GP {pc : Nat} {v : BitVec 64} (hop : ε.i.fc.byte pc = 43) (hd : 0 ≤ ε.i.fc.depthAt pc)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc 43 (st ++ [v]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc 43 (st ++ [v]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [v]) -∗ jRes ε Φ ls (st ++ [v]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  ihave #Hc := jCtx_code $$ Hj
  ihave ⟨%hji, #Ho⟩ := jCtx_obj $$ Hj
  obtain ⟨hics, hfc⟩ := hji
  rw [exec_OBJ (show 42 ≤ 43 by decide) (show 43 ≤ 44 by decide)] at hc ⊢
  have eO := exec_genObjOp pc ((st ++ [v]).length : Int) ε.i s
  simp only [hop] at eO
  rw [if_neg (by decide), if_pos (by decide)] at eO
  simp only [eO] at hc ⊢
  simp only [List.length_append, List.length_singleton] at hc ⊢
  have o1 : -2 ^ 63 ≤ ((ε.i.fc.nlocals : Int) + (((st.length + 1 : Nat) : Int) - 1)) * 8 := by omega
  have o2 : ((ε.i.fc.nlocals : Int) + (((st.length + 1 : Nat) : Int) - 1)) * 8 < 2 ^ 63 := by omega
  rw [exec_gp pc _ ε.i s o1 o2] at hc ⊢
  have e1 : ((ε.i.fc.nlocals : Int) + (((st.length + 1 : Nat) : Int) - 1)) * 8 =
      ((ε.i.fc.nlocals : Int) + st.length) * 8 := by omega
  rw [e1] at hc ⊢
  have hC := CF.app' hs (ws := ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
    liCode A1 (icAddr ε.i pc) ++ gpW (nlr ε.i) ++ sdxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))
    (by simp only [List.append_assoc]) (by rfl) (by rfl) hc
  obtain ⟨⟨⟨hC1, hC2⟩, hC3⟩, hC4⟩ := Seg.append.1 hC |>.imp (Seg.append.1 · |>.imp Seg.append.1 id) id
  have hl1 : -2 ^ 63 ≤ icAddr ε.i pc := by unfold icAddr; have := @BitVec.le_toInt 64 (ε.i.ics + BitVec.ofNat 64 (IC_SIZE * ε.i.fc.u16 (pc + 1))); omega
  have hl2 : icAddr ε.i pc < 2 ^ 63 := by unfold icAddr; have := @BitVec.toInt_lt 64 (ε.i.ics + BitVec.ofNat 64 (IC_SIZE * ε.i.fc.u16 (pc + 1))); omega
  ihave ⟨%hlen, R⟩ := jRes_len $$ R
  iapply (wp_ld1 (n := s.buf.length) hr hls (by simp at hlen; omega) hC1) $$ Hj R
  iintro !> %x1 %⟨hr1, hx1⟩ R #Hv
  iapply (wp_li (show A1 < 32 by decide) (by decide) (icAddr ε.i pc) hl1 hl2 hC2 hr1.1) $$ Hc
  inext
  have hr2 := hr1.upd (show A1 ∈ callerSaved by decide) (BitVec.ofInt 64 (icAddr ε.i pc))
  generalize hx2 : updX x1 A1 (BitVec.ofInt 64 (icAddr ε.i pc)) = x2 at hr2 ⊢
  ihave ⟨%hic, -, #Hns⟩ := objAt_ics $$ Ho
  obtain ⟨-, hicA, hicB⟩ := hic
  have hk := hicB pc (hfc ▸ hd) (Or.inl (hfc ▸ hop))
  generalize hkk : ε.fi.fc.u16 (pc + 1) = k at hk
  have hA : BitVec.ofInt 64 (icAddr ε.i pc) = Sep.icAddr ε.fi k := by
    unfold icAddr; rw [BitVec.ofInt_toInt, hics, hfc, hkk]; rfl
  have hal : (Sep.icAddr ε.fi k).toNat % 8 = 0 := by
    unfold Sep.icAddr; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  ihave #Hpn := (BigSepL.bigSepL_lookup (Φ := fun _ n => propName n) (List.getElem?_eq_getElem hk)) $$ Hns
  ihave ⟨HW, HG, Rcl⟩ := jRes_worldG $$ R
  ihave ⟨HS, HIc, HGcl⟩ := globalsInv_ic $$ HG
  imod (ic_lend hk) $$ Ho HW HIc with ⟨HW, Hi, Hloan⟩
  ihave Kr : icCell (Sep.icAddr ε.fi k) ε.fi.ics[k] -∗ rtWorld ==∗ jRes ε Φ ls (st ++ [v]) $$ [HS HGcl Hloan Rcl]
  · iintro Hi HW
    imod (ic_return hk) $$ Ho HW Hi Hloan with ⟨HW, HIc⟩
    ihave HG := HGcl $$ HS HIc
    imodintro; iapply Rcl $$ HW HG
  have hn5 : nlr ε.i ≤ 5 := nlr_le ε.i
  simp only [List.length_append, ← Nat.add_assoc, gpW_length] at hC3 hC4
  generalize hL : s.buf.length + (ldxCode A0 S1 ((↑ε.i.fc.nlocals + ↑st.length) * 8)).length +
    (liCode A1 (icAddr ε.i pc)).length = L at hC3 hC4 ⊢
  ihave Kc : ∀ x4, ⌜RegsOk ε x4 ls⌝ -∗ □ valOk (x4 A0) -∗ jRes ε Φ ls (st ++ [v]) -∗
      WP (AExpr.run ⟨ipc ε.B (L + 21 + nlr ε.i), x4, f⟩) {{ Φ }} $$ [K HV]
  · iintro %x4 %hr4 #Hv4 R
    iapply (wp_stF (ls := ls) (st := st ++ [v]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
      (by decide) hC4 hr4 (by push_cast; rfl) (by simp; omega) (by omega) (ls' := ls)
      (st' := st ++ [x4 A0])
      ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R Hv4
    iintro !> R
    unfold KF
    rw [show L + 21 + nlr ε.i + (sdxCode A0 S1 ((↑ε.i.fc.nlocals + ↑st.length) * 8)).length =
      (s.buf ++ ldxCode A0 S1 ((↑ε.i.fc.nlocals + ↑st.length) * 8) ++ liCode A1 (icAddr ε.i pc) ++
        gpW (nlr ε.i) ++ sdxCode A0 S1 ((↑ε.i.fc.nlocals + ↑st.length) * 8)).length by
      simp only [List.length_append, ← hL, gpW_length]; omega]
    iapply K $$ %_ %f %ls %(st ++ [x4 A0]) %⟨hr4.scr _ _, hf, hls, by simp⟩ [] R [HV]
    · iapply (tyOk_pushT (s := s) (t := AT_UNKNOWN) (by simp) (by simp) (by simp))
      isplit
      · iapply tyOk_pop $$ Ht
      · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))
    · inext; iexact HV
  have hx10 : x2 10 = v := by rw [← hx2]; exact hx1
  have hx11 : x2 11 = Sep.icAddr ε.fi k := by rw [← hx2, ← hA]; simp [updX, A1]
  iapply (wp_gpBody (x := x2) (f := f) hn5 hC3 hr2.1 hr2.2.2.2.2.2.1 hx10 hx11 hal) $$ Hc Hv Hi HW
  isplit
  · iintro %x' %hx' Hi HW
    imod Kr $$ Hi HW with R
    have hr' : RegsOk ε x' ls := hr2.agree (fun j hj => hx' j (fun h => hj (h ▸ by decide))
      (fun h => hj (h ▸ by decide)) (fun h => hj (h ▸ by decide)))
    rw [gpW_split] at hC3
    have hC5 := (Seg.append.1 hC3).2
    simp only [show (gpH ++ [encJ (((3 + nlr ε.i : Nat) : Int) * 4) 0]).length = 19 from rfl] at hC5
    generalize hP : s.buf ++ ldxCode A0 S1 ((↑ε.i.fc.nlocals + ↑st.length) * 8) ++ liCode A1 (icAddr ε.i pc) ++
      (gpH ++ [encJ (((3 + nlr ε.i : Nat) : Int) * 4) 0]) = P
    have hs0 : StW { s with buf := P, failed := false } :=
      StW.app hs (by rw [← hP]; simp only [List.append_assoc]; exact List.prefix_append _ _) rfl rfl
    have hl0 : P.length = L + 19 := by
      rw [← hP]; simp only [List.length_append, ← hL]; rfl
    have hc0 : CF ε.i q { s with buf := P, failed := false } (exec (callHelper H_GET_PROP) ε.i { s with buf := P, failed := false }).2 := by
      rw [exec_callHelper]
      have := CF.ofSeg (q := q) (s := { s with buf := P }) (StW.app hs (by rw [← hP]; simp only [List.append_assoc]; exact List.prefix_append _ _) rfl rfl) (hl0 ▸ hC5)
      simpa only [List.append_assoc] using this
    have hxa : x' A0 = v := by rw [show x' A0 = x' 10 from rfl, hx' 10 (by decide) (by decide) (by decide), hx10]
    have hxb : x' A1 = Sep.icAddr ε.fi k := by rw [show x' A1 = x' 11 from rfl, hx' 11 (by decide) (by decide) (by decide), hx11]
    iapply (wp_gpMiss (f := f) (nm := ε.fi.ics[k]) hr' hls hxa hxb hal hs0 hl0 hc0) $$ Hj Hv Hpn R
    iintro !> R
    ihave ⟨%hN, Hvs, Hsl, Hl, HW, HG, HJ, Hcl⟩ := jResM_frameRtG gpW_le $$ R
    ihave ⟨HS, HIc, HGcl⟩ := globalsInv_ic $$ HG
    imod (ic_lend hk) $$ Ho HW HIc with ⟨HW, Hi, Hloan⟩
    imodintro
    iframe Hi Hl HW HJ
    iintro %x4 %hr4 #Hv4 Hi Hl HW HJ
    imod (ic_return hk) $$ Ho HW Hi Hloan with ⟨HW, HIc⟩
    ihave HG := HGcl $$ HS HIc
    ihave R := Hcl $$ %ls %(st ++ [v]) %hN Hvs Hsl Hl HW HG HJ
    ihave R := jRes_ofM $$ R
    iapply Kc $$ %x4 %hr4 Hv4 R
  · iintro %x' %hx' #Hv' Hi HW
    imod Kr $$ Hi HW with R
    have hr' : RegsOk ε x' ls := hr2.agree (fun j hj => hx' j (fun h => hj (h ▸ by decide))
      (fun h => hj (h ▸ by decide)) (fun h => hj (h ▸ by decide)) (fun h => hj (h ▸ by decide)))
    iapply Kc $$ %x' %hr' [] R
    rw [show x' A0 = x' 10 from rfl]; iexact Hv'

end

set_option hygiene false in
macro "spc " k:num : tactic => `(tactic| (rw [hS $k (by decide)]; first | decide | (simp only [Int.natCast_add, Int.add_sub_add_left]; decide)))


section
variable [G : EngineGS] [HG : HeapGS]
variable {x f : Nat → BitVec 64} {Φ : Byte → IP}

omit HG in
/-- `sd rs, off(base)`, storing the value `u` of `rs`. -/
theorem wp_jit_sd' {E : CoPset} {B : Addr} {C : List W} {n : Nat} {rs base : Nat} {off : BitVec 12}
    {a : Addr} {p : Perm} {w u : BitVec 64}
    (hC : C[n]? = some (Instr.sd (rg base) (rg rs) (off.extractLsb' 5 7) (off.extractLsb' 0 5)).encode)
    (hrs : rs < 32) (hb : base < 32)
    (ha : x base + off.signExtend 64 = a) (hal : a.toNat % 8 = 0) (hpr : p.r = true) (hpw : p.w = true)
    (hu : x rs = u) :
    ⊢ codeAt B C -∗ ptsN a (.own 1) p 8 w -∗
      ▷ (ptsN a (.own 1) p 8 u -∗ WP (AExpr.run ⟨ipc B (n + 1), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hu; exact wp_jit_sd hC hrs hb ha hal hpr hpw

set_option hygiene false in
/-- The `SET_PROP` miss after opening the object. -/
macro "sp_miss" : tactic => `(tactic| (
  ihave HW := Hcl $$ [Hcap Hsh Hdp Hm]
  · iexists sh, ns, vs; isplitl [Hcap Hsh Hdp Hm]
    · iexists cap, d, rest; iframe; ipureintro; exact hc
    isplit
    · iexact Hsa
    · iexact Hvs
  icases K with ⟨K, -⟩
  iapply K $$ %_ %(fun j h1 h2 h3 => by simp [updX, h1, h2, h3]) [Hi0 Hi1 Hi2 Hi3] HW
  unfold icCell; iexists w0, w1, w3; iframe; iexact Hok))

/-- The inline part of `SET_PROP` (`spW`, from `L`): the cache hit stores the value `w` (in `a2`)
into the object, moves the object along the cached transition, puts `w` into `a0` and jumps to
`L + 23`; anything else goes to the call at `L + 21`. -/
theorem wp_spBody {B : Addr} {C : List W} {L nm n : Nat} {v a w : BitVec 64} (hn : n ≤ 5)
    (hS : Seg C L (spW n)) (hx0 : x 0 = 0) (h20 : x 20 = BitVec.ofInt 64 TAG_INT) (hv : x 10 = v) (ha : x 11 = a)
    (hw : x 12 = w) (hal : a.toNat % 8 = 0) :
    ⊢ codeAt B C -∗ □ valOk v -∗ □ valOk w -∗ icCell a nm -∗ rtWorld -∗
      ((∀ x', ⌜∀ j, j ≠ 5 → j ≠ 6 → j ≠ 13 → x' j = x j⌝ -∗ icCell a nm -∗ rtWorld -∗
          WP (AExpr.run ⟨ipc B (L + 21), x', f⟩) {{ Φ }}) ∧
        (∀ x', ⌜(∀ j, j ≠ 5 → j ≠ 6 → j ≠ 13 → j ≠ 10 → x' j = x j) ∧ x' 10 = w⌝ -∗ icCell a nm -∗
          rtWorld -∗ WP (AExpr.run ⟨ipc B (L + 23 + n), x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc B L, x, f⟩) {{ Φ }} := by
  iintro #Hc #Hv #Hw Hi HW K
  rw [spW_split] at hS
  obtain ⟨hS1, hJ⟩ := Seg.append.1 hS
  obtain ⟨hS, hJ⟩ := Seg.append.1 hS1
  have c0 : C[L + 0]? = some (Instr.srli (rg 5) (rg 10) (BitVec.ofInt 6 48)).encode := by spc 0
  have c1 : C[L + 1]? = some (Instr.addi (rg 6) (rg 20) (BitVec.ofInt 12 3)).encode := by spc 1
  have c2 : C[L + 2]? = some (brInstr 1 (rg 5) (rg 6) ((((L + 21 : Nat) : Int) - ((L + 2 : Nat) : Int)) * 4)).encode := by spc 2
  iapply (wp_jit_srli c0 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_addi c1 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_br c2 (Or.inr (Or.inl rfl)) (by decide) (by decide) (by omega) (by omega)) $$ Hc
  inext
  ihave Hv' := (show valOk v ⊢ iprop(⌜v >>> 48 ≠ 0xFFFC#64⌝ ∨ ∃ k, ⌜v >>> 48 = 0xFFFC#64⌝ ∗
      objAt (v &&& ptrMask) k) by
    unfold valOk; iintro (%hn | %hs | H)
    · ileft; ipureintro; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · ileft; ipureintro; obtain ⟨h1, -⟩ := hs; bv_decide
    · iright; iexact H) $$ Hv
  have e6 : BitVec.ofInt 64 TAG_INT + 3#64 = 0xFFFC#64 := by decide
  icases Hv' with (%hn | ⟨%k, %ht, #Ho⟩)
  · rw [if_pos (by simp only [brCond, updX]; simp [hv, h20, e6, hn])]
    icases K with ⟨K, -⟩
    iapply K $$ %_ %(fun j h1 h2 h3 => by simp [updX, h1, h2]) Hi HW
  rw [if_neg (by simp only [brCond, updX]; simp [hv, h20, e6, ht])]
  have c3 : C[L + 3]? = some (Instr.slli (rg 5) (rg 10) (BitVec.ofInt 6 16)).encode := by spc 3
  have c4 : C[L + 4]? = some (Instr.srli (rg 5) (rg 5) (BitVec.ofInt 6 16)).encode := by spc 4
  have c5 : C[L + 5]? = some (Instr.lwu (rg 6) (rg 5) (BitVec.ofInt 12 0)).encode := by spc 5
  have c6 : C[L + 6]? = some (Instr.addi (rg 13) (rg 0) (BitVec.ofInt 12 4)).encode := by spc 6
  have c7 : C[L + 7]? = some (brInstr 1 (rg 6) (rg 13) ((((L + 21 : Nat) : Int) - ((L + 7 : Nat) : Int)) * 4)).encode := by spc 7
  ihave %hpa := objAt_pure $$ Ho
  ihave ⟨%dq, Ht, Hret⟩ := rtWorld_ty $$ HW Ho
  iapply (wp_jit_slli c3 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_srli c4 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_lwu c5 (by decide) (by decide) (by simp [updX, hv]; unfold ptrMask; bv_decide) (by omega) rfl) $$ Hc Ht
  iintro !> Ht
  ihave HW := Hret $$ Ht
  iapply (wp_jit_addi c6 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_br c7 (Or.inr (Or.inl rfl)) (by decide) (by decide) (by omega) (by omega)) $$ Hc
  inext
  by_cases hk : k = .obj
  rotate_left
  · have hk4 : k.code ≠ 4#32 := fun h => hk (kind_code4 h)
    rw [if_pos (by simp only [brCond, updX]; simp [hx0]; bv_decide)]
    icases K with ⟨K, -⟩
    iapply K $$ %_ %(fun j h1 h2 h3 => by simp [updX, h1, h2, h3]) Hi HW
  subst hk
  rw [if_neg (by simp only [brCond, updX]; simp [hx0]; decide)]
  have c8 : C[L + 8]? = some (Instr.ld (rg 6) (rg 5) (BitVec.ofInt 12 8)).encode := by spc 8
  have c9 : C[L + 9]? = some (Instr.ld (rg 13) (rg 11) (BitVec.ofInt 12 0)).encode := by spc 9
  have c10 : C[L + 10]? = some (brInstr 1 (rg 6) (rg 13) ((((L + 21 : Nat) : Int) - ((L + 10 : Nat) : Int)) * 4)).encode := by spc 10
  ihave ⟨Hb, Hcl⟩ := rtWorld_objO $$ Ho HW
  unfold objBodyO objRaw
  icases Hb with ⟨%sh, %ns, %vs, ⟨%cap, %d, %rest, %hc, Hcap, Hsh, Hdp, Hm⟩, #Hsa, #Hvs⟩
  icases (show icCell a nm ⊢ iprop(∃ (sh nx : BitVec 64) (sl : BitVec 32),
    ptsN a (.own 1) rwPerm 8 sh ∗ ptsN (a + 8#64) (.own 1) rwPerm 8 nx ∗
    ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nm) ∗ ptsN (a + 20#64) (.own 1) rwPerm 4 sl ∗
    icOk nm sh nx sl) from .rfl) $$ Hi with ⟨%w0, %w1, %w3, Hi0, Hi1, Hi2, Hi3, #Hok⟩
  have hal20 : (a + 20#64).toNat % 4 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hal8 : (a + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hp8 : ((v &&& ptrMask) + 8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl]; omega
  have hp16 : ((v &&& ptrMask) + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl]; omega
  iapply (wp_jit_ld c8 (by decide) (by decide) (by simp [updX, hv]; unfold ptrMask; bv_decide) hp8 rfl) $$ Hc Hsh
  iintro !> Hsh
  iapply (wp_jit_ld c9 (by decide) (by decide) (by simp [updX, ha]) hal rfl) $$ Hc Hi0
  iintro !> Hi0
  iapply (wp_jit_br c10 (Or.inr (Or.inl rfl)) (by decide) (by decide) (by omega) (by omega)) $$ Hc
  inext
  by_cases hb1 : sh = w0
  rotate_left
  · rw [if_pos (by simp only [brCond, updX]; simp [hb1])]
    sp_miss
  rw [if_neg (by simp only [brCond, updX]; simp [hb1])]
  subst hb1
  have c11 : C[L + 11]? = some (Instr.lwu (rg 13) (rg 11) (BitVec.ofInt 12 20)).encode := by spc 11
  have c12 : C[L + 12]? = some (Instr.ld (rg 6) (rg 5) (BitVec.ofInt 12 16)).encode := by spc 12
  have c13 : C[L + 13]? = some (Instr.slli (rg 13) (rg 13) (BitVec.ofInt 6 3)).encode := by spc 13
  have c14 : C[L + 14]? = some (Instr.add (rg 6) (rg 6) (rg 13)).encode := by spc 14
  have c15 : C[L + 15]? = some (Instr.sd (rg 6) (rg 12) ((BitVec.ofInt 12 0).extractLsb' 5 7) ((BitVec.ofInt 12 0).extractLsb' 0 5)).encode := by spc 15
  have c16 : C[L + 16]? = some (Instr.ld (rg 13) (rg 11) (BitVec.ofInt 12 8)).encode := by spc 16
  have c17 : C[L + 17]? = some (brInstr 0 (rg 13) (rg 0) ((((L + 19 : Nat) : Int) - ((L + 17 : Nat) : Int)) * 4)).encode := by spc 17
  have c18 : C[L + 18]? = some (Instr.sd (rg 5) (rg 13) ((BitVec.ofInt 12 8).extractLsb' 5 7) ((BitVec.ofInt 12 8).extractLsb' 0 5)).encode := by spc 18
  have c19 : C[L + 19]? = some (Instr.addi (rg 10) (rg 12) (BitVec.ofInt 12 0)).encode := by spc 19
  have c20 : C[L + 20]? = some (jalInstr (rg 0) ((((L + 23 + n : Nat) : Int) - ((L + 20 : Nat) : Int)) * 4)).encode := by
    have := (Seg.cons.1 hJ).1
    rw [show L + spH.length = L + 20 from rfl] at this
    rw [this, encJ_eq _ (by decide), show (((L + 23 + n : Nat) : Int) - ((L + 20 : Nat) : Int)) * 4 =
      (((3 + n : Nat) : Int)) * 4 by push_cast; omega]
  ihave %hs0 := shapeAt_ne0 $$ Hsa
  ihave ⟨%ns', #Hsa', #Hc'⟩ := (show icOk nm sh w1 w3 ⊢ iprop(∃ ns', shapeAt sh ns' ∗
      (⌜w1 = 0 ∧ w3.toNat < ns'.length⌝ ∨ ⌜w1 ≠ 0 ∧ w3.toNat = ns'.length ∧ ns'.length < 4⌝ ∗
        shapeAt w1 (nm :: ns'))) by
      unfold icOk; iintro (%h | H)
      · exact absurd h hs0
      · iexact H) $$ Hok
  ihave %he := shapeAt_agree $$ Hsa Hsa'
  subst he
  unfold mblock
  icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
  have hd16 : d.toNat % 16 = 0 := hmb.1
  have hlen := hmb.2.2.2
  simp only [List.length_append, wordsBytes_length] at hlen
  have e : BitVec.setWidth 64 w3 <<< 3 = BitVec.ofNat 64 (8 * w3.toNat) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  iapply (wp_jit_lwu c11 (by decide) (by decide) (by simp [updX, ha]) hal20 rfl) $$ Hc Hi3
  iintro !> Hi3
  iapply (wp_jit_ld c12 (by decide) (by decide) (by simp [updX, hv]; unfold ptrMask; bv_decide) hp16 rfl) $$ Hc Hdp
  iintro !> Hdp
  iapply (wp_jit_slli c13 (by decide) (by decide)) $$ Hc
  inext
  iapply (wp_jit_add c14 (by decide) (by decide) (by decide)) $$ Hc
  inext
  icases Hc' with (%⟨hnx, hsl⟩ | ⟨%⟨hnx, hsl, h4⟩, #Hnx⟩)
  · subst hnx
    have hmv : w3.toNat < vs.length := by omega
    ihave ⟨He, Hbc⟩ := arr_set vs rest w3.toNat d hmv $$ Hb
    iapply (wp_jit_sd' (u := w) c15 (by decide) (by decide) (by simp [updX, e]) (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) rfl rfl (by simp [updX, hw])) $$ Hc He
    iintro !> He
    iapply (wp_jit_ld c16 (by decide) (by decide) (by simp [updX, ha]) hal8 rfl) $$ Hc Hi1
    iintro !> Hi1
    iapply (wp_jit_br c17 (Or.inl rfl) (by decide) (by decide) (by omega) (by omega)) $$ Hc
    inext
    rw [if_pos (by simp only [brCond, updX]; simp [hx0])]
    iapply (wp_jit_addi c19 (by decide) (by decide)) $$ Hc
    inext
    iapply (wp_jit_j c20 (by omega) (by omega)) $$ Hc
    inext
    ihave Hb := Hbc $$ He
    ihave Hob : objBodyO (v &&& ptrMask) $$ [Hcap Hsh Hdp Hbh Hbp Hb]
    · iapply objO_close (rest := rest) (vs := vs.set w3.toNat w) (ns := ns)
        ⟨by simp; omega, hc.2⟩ $$ Hcap Hsh Hdp [Hbh Hbp Hb] Hsa
      · unfold mblock
        isplitr
        · ipureintro
          refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
          simp only [List.length_append, wordsBytes_length, List.length_set]; omega
        isplitl [Hbh]; · iexact Hbh
        isplitl [Hbp]; · iexact Hbp
        iexact Hb
      · iapply valOks_set vs _ _ hmv
        isplitl; · iexact Hvs
        iexact Hw
    ihave HW := Hcl $$ [Hob]
    · unfold objBodyO objRaw mblock; iexact Hob
    icases K with ⟨-, K⟩
    iapply K $$ %_ %⟨fun j h1 h2 h3 h4 => by simp [updX, h1, h2, h3, h4], by simp [updX, hw]⟩ [Hi0 Hi1 Hi2 Hi3] HW
    unfold icCell; iexists sh, 0, w3; iframe; iexact Hok
  · have hr8 : 8 ≤ rest.length := by omega
    ihave ⟨⟨%w', He⟩, Hbc⟩ := obj_push vs rest d hr8 $$ Hb
    have esl : BitVec.ofNat 64 (8 * w3.toNat) = BitVec.ofNat 64 (8 * vs.length) := by rw [hsl, hc.1]
    iapply (wp_jit_sd' (u := w) c15 (by decide) (by decide) (by simp [updX, e, esl]) (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) rfl rfl (by simp [updX, hw])) $$ Hc He
    iintro !> He
    iapply (wp_jit_ld c16 (by decide) (by decide) (by simp [updX, ha]) hal8 rfl) $$ Hc Hi1
    iintro !> Hi1
    iapply (wp_jit_br c17 (Or.inl rfl) (by decide) (by decide) (by omega) (by omega)) $$ Hc
    inext
    rw [if_neg (by simp only [brCond, updX]; simp [hx0]; exact hnx)]
    iapply (wp_jit_sd' (u := w1) c18 (by decide) (by decide) (by simp [updX, hv]; unfold ptrMask; bv_decide) hp8 rfl rfl (by simp [updX])) $$ Hc Hsh
    iintro !> Hsh
    iapply (wp_jit_addi c19 (by decide) (by decide)) $$ Hc
    inext
    iapply (wp_jit_j c20 (by omega) (by omega)) $$ Hc
    inext
    ihave Hb := Hbc $$ He
    ihave Hob : objBodyO (v &&& ptrMask) $$ [Hcap Hsh Hdp Hbh Hbp Hb]
    · iapply objO_close (rest := rest.drop 8) (vs := vs ++ [w]) (ns := nm :: ns)
        ⟨by simp; omega, by simp; omega, hc.2.2⟩ $$ Hcap [Hsh] Hdp [Hbh Hbp Hb] Hnx
      · iexact Hsh
      · unfold mblock
        isplitr
        · ipureintro
          refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
          simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_cons,
            List.length_nil]; omega
        isplitl [Hbh]; · iexact Hbh
        isplitl [Hbp]; · iexact Hbp
        iexact Hb
      · iapply BigSepL.bigSepL_snoc.2
        isplitl; · iexact Hvs
        iexact Hw
    ihave HW := Hcl $$ [Hob]
    · unfold objBodyO objRaw mblock; iexact Hob
    icases K with ⟨-, K⟩
    iapply K $$ %_ %⟨fun j h1 h2 h3 h4 => by simp [updX, h1, h2, h3, h4], by simp [updX, hw]⟩ [Hi0 Hi1 Hi2 Hi3] HW
    unfold icCell; iexists sh, w1, w3; iframe; iexact Hok

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

omit G HG in
theorem spW_le : 178 ≤ jeW - 14 + vcW ε.nj (ε.d + 1) := by
  unfold vcW vcR; omega


/-- The miss path of `SET_PROP`: the call of `rt_set_prop` at `L + 21`. The caller lends the inline
cache cell and the shapes out of the spilled frame. -/
theorem wp_spMiss {L nm : Nat} {v a w : BitVec 64} {s0 : JS} (hr : RegsOk ε x ls)
    (hls : ls.length = ε.i.fc.nlocals) (hv : x A0 = v) (ha : x A1 = a)
    (hw : x A2 = w) (hal : a.toNat % 8 = 0) (hs0 : StW s0) (hl0 : s0.buf.length = L + 21)
    (hc0 : CF ε.i q s0 (exec (callHelper H_SET_PROP) ε.i s0).2) :
    ⊢ jCtx ε Φ -∗ □ valOk v -∗ □ valOk w -∗ □ propName nm -∗ jRes ε Φ ls st -∗
      ▷ (jResM ε Φ ls st ==∗ icCell a nm ∗ shapesInv ∗
        slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * 178)) 178 ∗ rtWorld ∗ joinSt ε.nj ∗
        (∀ x', ⌜RegsOk ε x' ls ∧ x' A0 = w⌝ -∗ icCell a nm -∗ shapesInv -∗
          slots (ε.x0 SP - 112 - BitVec.ofNat 64 (8 * 178)) 178 -∗ rtWorld -∗ joinSt ε.nj -∗
          WP (AExpr.run ⟨ipc ε.B (L + 23 + nlr ε.i), x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B (L + 21), x, f⟩) {{ Φ }} := by
  iintro #Hj #Hv #Hw #Hpn R K
  rw [← hl0]
  have hv10 : x 10 = v := hv
  have ha11 : x 11 = a := ha
  have hw12 : x 12 = w := hw
  iapply (wp_rtCallG (W := 178) (Q := iprop(□ valOk v ∗ □ valOk w ∗ □ propName nm ∗ icCell a nm ∗ shapesInv))
    (Q2 := fun x' => iprop(⌜x' 10 = w⌝ ∗ icCell a nm ∗ shapesInv))
    (show H_SET_PROP < 11 by decide) spW_le
    (fun y h0 h3 h16 hsl h10 h11 h12 => by
      iintro #HC #HΦ ⟨#Hv, #Hw, #Hpn, Hi, HS⟩ Hl HW K
      rw [show helperFn H_SET_PROP = &rt_set_prop#64 by decide]
      have spec := rt_set_prop_spec (x := y) (f := f) (Φ := Φ) (pm := ε.pm) (n := nm) h0 h3 h16
        (by omega) (by rw [h11, ha11]; exact hal)
      rw [h10, h11, h12, hv10, ha11, hw12, show (1424 : BitVec 64) = BitVec.ofNat 64 (8 * 178) from rfl] at spec
      iapply spec $$ HC Hv Hw Hpn Hi Hl HW HS HΦ
      iintro %x' %⟨hcl, he⟩ Hi Hl HW HS
      iapply K $$ %x' %hcl [Hi HS] Hl HW
      isplitl []
      · ipureintro; exact he
      · iframe)
    hr hls hs0 hc0) $$ Hj R
  iintro !> R
  imod K $$ R with ⟨Hi, HS, Hl, HW, HJ, K⟩
  imodintro
  isplitl [Hi HS]
  · isplitl []; · imodintro; iexact Hv
    isplitl []; · imodintro; iexact Hw
    isplitl []; · imodintro; iexact Hpn
    iframe
  iframe Hl HW HJ
  iintro %x' %hr' ⟨%he, Hi, HS⟩ Hl HW HJ
  rw [callHelper_len, hl0, show L + 21 + nlr ε.i + 2 = L + 23 + nlr ε.i by omega]
  iapply K $$ %x' %⟨hr', he⟩ Hi HS Hl HW HJ

/-- `SET_PROP` on the stack `st ++ [o, w]`. -/
theorem wp_SP {pc : Nat} {o w : BitVec 64} (hop : ε.i.fc.byte pc = 44) (hd : 0 ≤ ε.i.fc.depthAt pc)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc 44 (st ++ [o, w]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (genInsn pc 44 (st ++ [o, w]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [o, w]) -∗ jRes ε Φ ls (st ++ [o, w]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  ihave #Hc := jCtx_code $$ Hj
  ihave ⟨%hji, #Ho⟩ := jCtx_obj $$ Hj
  obtain ⟨hics, hfc⟩ := hji
  ihave #Htv : □ tyV (s.stype.getD (st.length + 1) 0) w $$ [Ht]
  · imodintro; iapply (tyOk_getS (by simp)) $$ Ht
  rw [exec_OBJ (show 42 ≤ 44 by decide) (show 44 ≤ 44 by decide)] at hc ⊢
  have eO := exec_genObjOp pc ((st ++ [o, w]).length : Int) ε.i s
  simp only [hop] at eO
  rw [if_neg (by decide), if_neg (by decide)] at eO
  simp only [eO] at hc ⊢
  simp only [List.length_append, List.length_cons, List.length_nil] at hc ⊢
  have o1 : -2 ^ 63 ≤ ((ε.i.fc.nlocals : Int) + (((st.length + (0 + 1 + 1) : Nat) : Int) - 2)) * 8 := by omega
  have o2 : ((ε.i.fc.nlocals : Int) + (((st.length + (0 + 1 + 1) : Nat) : Int) - 2)) * 8 < 2 ^ 63 := by omega
  have o3 : -2 ^ 63 ≤ ((ε.i.fc.nlocals : Int) + (((st.length + (0 + 1 + 1) : Nat) : Int) - 1)) * 8 := by omega
  have o4 : ((ε.i.fc.nlocals : Int) + (((st.length + (0 + 1 + 1) : Nat) : Int) - 1)) * 8 < 2 ^ 63 := by omega
  rw [exec_sp pc _ ε.i s o1 o2 o3 o4] at hc ⊢
  have e1 : ((ε.i.fc.nlocals : Int) + (((st.length + (0 + 1 + 1) : Nat) : Int) - 2)) * 8 =
      ((ε.i.fc.nlocals : Int) + st.length) * 8 := by omega
  have e2 : ((ε.i.fc.nlocals : Int) + (((st.length + (0 + 1 + 1) : Nat) : Int) - 1)) * 8 =
      ((ε.i.fc.nlocals : Int) + (st.length + 1 : Nat)) * 8 := by omega
  rw [e1, e2] at hc ⊢
  have e3 : (((st.length + (0 + 1 + 1) : Nat) : Int) - 2).toNat = st.length := by omega
  have e4 : (((st.length + (0 + 1 + 1) : Nat) : Int) - 1).toNat = st.length + 1 := by omega
  simp only [e3, e4] at hc ⊢
  generalize hA0 : ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) = cA at hc ⊢
  generalize hA2 : ldxCode A2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1 : Nat)) * 8) = cB at hc ⊢
  generalize hSD : sdxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) = cS at hc ⊢
  have hC := CF.app' hs (ws := cA ++ liCode A1 (icAddr ε.i pc) ++ cB ++ spW (nlr ε.i) ++ cS)
    (by simp only [List.append_assoc]) (by rfl) (by rfl) hc
  obtain ⟨⟨⟨⟨hC1, hC2⟩, hC2b⟩, hC3⟩, hC4⟩ :=
    Seg.append.1 hC |>.imp (Seg.append.1 · |>.imp (Seg.append.1 · |>.imp Seg.append.1 id) id) id
  simp only [List.length_append, ← Nat.add_assoc] at hC2 hC2b hC3 hC4
  have hl1 : -2 ^ 63 ≤ icAddr ε.i pc := by unfold icAddr; have := @BitVec.le_toInt 64 (ε.i.ics + BitVec.ofNat 64 (IC_SIZE * ε.i.fc.u16 (pc + 1))); omega
  have hl2 : icAddr ε.i pc < 2 ^ 63 := by unfold icAddr; have := @BitVec.toInt_lt 64 (ε.i.ics + BitVec.ofNat 64 (IC_SIZE * ε.i.fc.u16 (pc + 1))); omega
  ihave ⟨%hlen, R⟩ := jRes_len $$ R
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hja : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [o, w])).length := by simp; omega
  have hjb : ε.i.fc.nlocals + (st.length + 1) < (ls ++ (st ++ [o, w])).length := by simp; omega
  have hva : (ls ++ (st ++ [o, w]))[ε.i.fc.nlocals + st.length] = o := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  have hvb : (ls ++ (st ++ [o, w]))[ε.i.fc.nlocals + (st.length + 1)] = w := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  subst hA0
  iapply (wp_ldF (ls := ls) (st := st ++ [o, w]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
    hC1 hr (by push_cast; rfl) hja (by omega)) $$ Hj R
  rw [hva]
  iintro !> R #Hv
  have hr1 := (hr.scr S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).upd (j := A0) (by decide) o
  generalize hx1 : updX (scr x S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) A0 o = x1 at hr1 ⊢
  iapply (wp_li (show A1 < 32 by decide) (by decide) (icAddr ε.i pc) hl1 hl2 hC2 hr1.1) $$ Hc
  inext
  have hr2 := hr1.upd (show A1 ∈ callerSaved by decide) (BitVec.ofInt 64 (icAddr ε.i pc))
  generalize hx2 : updX x1 A1 (BitVec.ofInt 64 (icAddr ε.i pc)) = x2 at hr2 ⊢
  subst hA2
  iapply (wp_ldF (ls := ls) (st := st ++ [o, w]) (j := ε.i.fc.nlocals + (st.length + 1)) (show A2 < 32 by decide)
    hC2b hr2 (by push_cast; rfl) hjb (by omega)) $$ Hj R
  rw [hvb]
  iintro !> R #Hw
  have hr3 := (hr2.scr S1 (((ε.i.fc.nlocals : Int) + (st.length + 1 : Nat)) * 8)).upd (j := A2) (by decide) w
  generalize hx3 : updX (scr x2 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1 : Nat)) * 8)) A2 w = x3 at hr3 ⊢
  ihave ⟨%hic, -, #Hns⟩ := objAt_ics $$ Ho
  obtain ⟨-, hicA, hicB⟩ := hic
  have hk := hicB pc (hfc ▸ hd) (Or.inr (hfc ▸ hop))
  generalize hkk : ε.fi.fc.u16 (pc + 1) = k at hk
  have hA : BitVec.ofInt 64 (icAddr ε.i pc) = Sep.icAddr ε.fi k := by
    unfold icAddr; rw [BitVec.ofInt_toInt, hics, hfc, hkk]; rfl
  have hal : (Sep.icAddr ε.fi k).toNat % 8 = 0 := by
    unfold Sep.icAddr; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  ihave #Hpn := (BigSepL.bigSepL_lookup (Φ := fun _ n => propName n) (List.getElem?_eq_getElem hk)) $$ Hns
  ihave ⟨HW, HG, Rcl⟩ := jRes_worldG $$ R
  ihave ⟨HS, HIc, HGcl⟩ := globalsInv_ic $$ HG
  imod (ic_lend hk) $$ Ho HW HIc with ⟨HW, Hi, Hloan⟩
  ihave Kr : icCell (Sep.icAddr ε.fi k) ε.fi.ics[k] -∗ rtWorld ==∗ jRes ε Φ ls (st ++ [o, w]) $$ [HS HGcl Hloan Rcl]
  · iintro Hi HW
    imod (ic_return hk) $$ Ho HW Hi Hloan with ⟨HW, HIc⟩
    ihave HG := HGcl $$ HS HIc
    imodintro; iapply Rcl $$ HW HG
  have hn5 : nlr ε.i ≤ 5 := nlr_le ε.i
  subst hSD
  simp only [List.length_append, ← Nat.add_assoc, spW_length] at hC3 hC4
  generalize hL : s.buf.length + (ldxCode A0 S1 ((↑ε.i.fc.nlocals + ↑st.length) * 8)).length +
    (liCode A1 (icAddr ε.i pc)).length +
    (ldxCode A2 S1 ((↑ε.i.fc.nlocals + ↑(st.length + 1)) * 8)).length = L at hC3 hC4 ⊢
  ihave Kc : ∀ x4, ⌜RegsOk ε x4 ls ∧ x4 A0 = w⌝ -∗ jRes ε Φ ls (st ++ [o, w]) -∗
      WP (AExpr.run ⟨ipc ε.B (L + 23 + nlr ε.i), x4, f⟩) {{ Φ }} $$ [K HV]
  · iintro %x4 %⟨hr4, hx4⟩ R
    rw [show st ++ [o, w] = (st ++ [o]) ++ [w] by simp] at *
    ihave R := jRes_pop $$ R
    ihave #Hv4 : □ valOk (x4 A0) $$ []
    · rw [hx4]; iexact Hw
    iapply (wp_stF (ls := ls) (st := st ++ [o]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
      (by decide) hC4 hr4 (by push_cast; rfl) (by simp; omega) (by omega) (ls' := ls)
      (st' := st ++ [x4 A0])
      ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R Hv4
    iintro !> R
    unfold KF
    rw [show L + 23 + nlr ε.i + (sdxCode A0 S1 ((↑ε.i.fc.nlocals + ↑st.length) * 8)).length =
      (s.buf ++ ldxCode A0 S1 ((↑ε.i.fc.nlocals + ↑st.length) * 8) ++ liCode A1 (icAddr ε.i pc) ++
        ldxCode A2 S1 ((↑ε.i.fc.nlocals + ↑(st.length + 1)) * 8) ++ spW (nlr ε.i) ++
        sdxCode A0 S1 ((↑ε.i.fc.nlocals + ↑st.length) * 8)).length by
      simp only [List.length_append, ← hL, spW_length]; omega]
    iapply K $$ %_ %f %ls %(st ++ [x4 A0]) %⟨hr4.scr _ _, hf, hls, by simp⟩ [] R [HV]
    · iapply (tyOk_pushT (s := s) (t := s.stype.getD (st.length + 1) 0) (by simp) (by simp) (by simp))
      isplit
      · iapply tyOk_pop; iapply tyOk_pop $$ Ht
      · rw [hx4]; iexact Htv
    · inext; iexact HV
  have hx10 : x3 10 = o := by rw [← hx3, ← hx2, ← hx1]; simp only [updX, scr, A0, A1, A2, S1, T6]; (repeat' split) <;> simp_all
  have hx11 : x3 11 = Sep.icAddr ε.fi k := by rw [← hx3, ← hx2, ← hA]; simp only [updX, scr, A0, A1, A2, S1, T6]; (repeat' split) <;> simp_all
  have hx12 : x3 12 = w := by rw [← hx3]; simp [updX, A2]
  iapply (wp_spBody (x := x3) (f := f) hn5 hC3 hr3.1 hr3.2.2.2.2.2.1 hx10 hx11 hx12 hal) $$ Hc Hv Hw Hi HW
  isplit
  · iintro %x' %hx' Hi HW
    imod Kr $$ Hi HW with R
    have hr' : RegsOk ε x' ls := hr3.agree (fun j hj => hx' j (fun h => hj (h ▸ by decide))
      (fun h => hj (h ▸ by decide)) (fun h => hj (h ▸ by decide)))
    rw [spW_split] at hC3
    have hC5 := (Seg.append.1 hC3).2
    simp only [show (spH ++ [encJ (((3 + nlr ε.i : Nat) : Int) * 4) 0]).length = 21 from rfl] at hC5
    generalize hP : s.buf ++ ldxCode A0 S1 ((↑ε.i.fc.nlocals + ↑st.length) * 8) ++ liCode A1 (icAddr ε.i pc) ++
      ldxCode A2 S1 ((↑ε.i.fc.nlocals + ↑(st.length + 1)) * 8) ++
      (spH ++ [encJ (((3 + nlr ε.i : Nat) : Int) * 4) 0]) = P
    have hs0 : StW { s with buf := P, failed := false } :=
      StW.app hs (by rw [← hP]; simp only [List.append_assoc]; exact List.prefix_append _ _) rfl rfl
    have hl0 : P.length = L + 21 := by
      rw [← hP]; simp only [List.length_append, ← hL]; rfl
    have hc0 : CF ε.i q { s with buf := P, failed := false } (exec (callHelper H_SET_PROP) ε.i { s with buf := P, failed := false }).2 := by
      rw [exec_callHelper]
      have := CF.ofSeg (q := q) (s := { s with buf := P }) (StW.app hs (by rw [← hP]; simp only [List.append_assoc]; exact List.prefix_append _ _) rfl rfl) (hl0 ▸ hC5)
      simpa only [List.append_assoc] using this
    have hxa : x' A0 = o := by rw [show x' A0 = x' 10 from rfl, hx' 10 (by decide) (by decide) (by decide), hx10]
    have hxb : x' A1 = Sep.icAddr ε.fi k := by rw [show x' A1 = x' 11 from rfl, hx' 11 (by decide) (by decide) (by decide), hx11]
    have hxc : x' A2 = w := by rw [show x' A2 = x' 12 from rfl, hx' 12 (by decide) (by decide) (by decide), hx12]
    iapply (wp_spMiss (f := f) (nm := ε.fi.ics[k]) hr' hls hxa hxb hxc hal hs0 hl0 hc0) $$ Hj Hv Hw Hpn R
    iintro !> R
    ihave ⟨%hN, Hvs, Hsl, Hl, HW, HG, HJ, Hcl⟩ := jResM_frameRtG spW_le $$ R
    ihave ⟨HS, HIc, HGcl⟩ := globalsInv_ic $$ HG
    imod (ic_lend hk) $$ Ho HW HIc with ⟨HW, Hi, Hloan⟩
    imodintro
    iframe Hi HS Hl HW HJ
    iintro %x4 %hr4 Hi HS Hl HW HJ
    imod (ic_return hk) $$ Ho HW Hi Hloan with ⟨HW, HIc⟩
    ihave HG := HGcl $$ HS HIc
    ihave R := Hcl $$ %ls %(st ++ [o, w]) %hN Hvs Hsl Hl HW HG HJ
    ihave R := jRes_ofM $$ R
    iapply Kc $$ %x4 %hr4 R
  · iintro %x' %⟨hx', he⟩ Hi HW
    imod Kr $$ Hi HW with R
    have hr' : RegsOk ε x' ls := hr3.agree (fun j hj => hx' j (fun h => hj (h ▸ by decide))
      (fun h => hj (h ▸ by decide)) (fun h => hj (h ▸ by decide)) (fun h => hj (h ▸ by decide)))
    iapply Kc $$ %x' %⟨hr', he⟩ R

end
end SafeJIT.Jit
