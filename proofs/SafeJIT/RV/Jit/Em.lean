import SafeJIT.RV.Jit.Cd
import SafeJIT.RV.Jit.HeadKeep

set_option linter.unusedSectionVars false

/-!
# Emitters as weakest-precondition rules

For each emitter `e` of the JIT model, run from the compiler state `s` (within a step whose deopt
stub starts at `q`): the code it emits, as it ends up in the final code (`CF`), runs from
`ipc B s.buf.length` to `ipc B (exec e i s).2.buf.length`. The rules are in continuation-passing
style, so they chain along the emitters of a step (split with `CF.bind`).
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem CF.app {i : JIn} {q : Nat} {s s' : JS} {ws : List W} (hs : StW s)
    (e : s' = { s with buf := s.buf ++ ws }) (hc : CF i q s s') :
    Seg (compile i).buf s.buf.length ws := by
  subst e
  intro k hk
  have := (hc.2 (s.buf.length + k) (Nat.le_add_right _ _) (by simp; omega)).plain
    (fun t h => by have := hs.1.1 _ h; simp at this; omega)
    (fun h => by have := hs.2 _ h; omega)
  rw [this]
  simp [List.getD_eq_getElem?_getD, hk]

/-- `CF` except at the positions `X` (branches patched later in the step). -/
def CFx (i : JIn) (q : Nat) (s s' : JS) (X : List Nat) : Prop :=
  s'.failed = false ∧ ∀ k, s.buf.length ≤ k → k < s'.buf.length → k ∉ X → Cd i q s' k

theorem CF.cfx {i : JIn} {q : Nat} {s s' : JS} (h : CF i q s s') : CFx i q s s' [] :=
  ⟨h.1, fun k h1 h2 _ => h.2 k h1 h2⟩

theorem CFx.cf {i : JIn} {q : Nat} {s s' : JS} {X : List Nat} (h : CFx i q s s' X)
    (hX : ∀ x ∈ X, x < s.buf.length ∨ s'.buf.length ≤ x) : CF i q s s' :=
  ⟨h.1, fun k h1 h2 => h.2 k h1 h2 (fun hk => by have := hX k hk; omega)⟩

theorem CFx.split {i : JIn} {q : Nat} {s s1 s2 : JS} {X : List Nat} (h0 : s.buf.length ≤ s1.buf.length)
    (h : Ext s1 s2) (hc : CFx i q s s2 X) : CFx i q s s1 X ∧ CFx i q s1 s2 X :=
  ⟨⟨h.failed hc.1, fun k hk1 hk2 hx => (hc.2 k hk1 (Nat.lt_of_lt_of_le hk2 h.len) hx).of_ext h hk2⟩,
   ⟨hc.1, fun k hk1 hk2 hx => hc.2 k (Nat.le_trans h0 hk1) hk2 hx⟩⟩

/-- Undo the patch of the branch at `p` (to `t`): the final code holds the patched branch. -/
theorem CFx.unpatch {i : JIn} {q : Nat} {s0 s2 : JS} {X : List Nat} {p t : Nat}
    (hp0 : s0.buf.length ≤ p) (hp : p < s2.buf.length) (hpf : ∀ t, (p, t) ∉ s2.fix)
    (hpg : p ∉ s2.guards) (hpX : p ∉ X) (hc : CFx i q s0 (exec (patchTo p t) i s2).2 X) :
    CFx i q s0 s2 (p :: X) ∧ patchOk (s2.buf.getD p 0) (poff p t) = true ∧
      (compile i).buf[p]? = some (patchW (s2.buf.getD p 0) (poff p t)) := by
  rw [exec_patchTo] at hc
  obtain ⟨hf, hc⟩ := hc
  simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at hf
  simp only [List.length_set] at hc
  refine ⟨⟨hf.1, fun k h1 h2 hx => ?_⟩, hf.2, ?_⟩
  · have hkp : k ≠ p := fun e => hx (e ▸ List.mem_cons_self ..)
    have := hc k h1 h2 (fun h => hx (List.mem_cons_of_mem _ h))
    simp only [Cd, getD_set_ne (Ne.symm hkp)] at this
    exact this
  · have := (hc p hp0 hp hpX).plain hpf hpg
    rw [getD_set_eq hp] at this; exact this

theorem CFx.mono {i : JIn} {q : Nat} {s s' : JS} {X Y : List Nat} (h : CFx i q s s' X)
    (hXY : ∀ x ∈ X, x ∈ Y) : CFx i q s s' Y :=
  ⟨h.1, fun k h1 h2 hy => h.2 k h1 h2 (fun hx => hy (hXY k hx))⟩

variable [G : EngineGS]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]

/-- A single instruction that only writes an integer register. -/
theorem wp_e_reg {i : JIn} {q : Nat} {s : JS} {e : JM Unit} {ins : Instr} {rd : Nat} {v : BitVec 64}
    {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hE : e = put ins.encode) (hd : Instr.decode ins.encode = some ins)
    (ha : ins.access ⟨ipc B s.buf.length, x, f⟩ = .none)
    (hn : ∀ m fl, (ins.next (ARegs.st ⟨ipc B s.buf.length, x, f⟩ m) fl).regs =
      ⟨ipc B s.buf.length + 4, updX x rd v, f⟩)
    (hs : StW s) (hc : CF i q s (exec e i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec e i s).2.buf.length, updX x rd v, f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hE
  have hC := CF.put hs rfl hc
  have hl : (exec (put ins.encode) i s).2.buf.length = s.buf.length + 1 := by simp
  rw [hl]
  exact wp_jit_reg hC rfl hd ha (fun m fl => by rw [hn, ipc_add4])

/-- A single instruction that only writes an FP register. -/
theorem wp_e_freg {i : JIn} {q : Nat} {s : JS} {e : JM Unit} {ins : Instr} {f' : Nat → BitVec 64}
    {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hE : e = put ins.encode) (hd : Instr.decode ins.encode = some ins)
    (ha : ins.access ⟨ipc B s.buf.length, x, f⟩ = .none)
    (hn : ∀ m fl, (ins.next (ARegs.st ⟨ipc B s.buf.length, x, f⟩ m) fl).regs =
      ⟨ipc B s.buf.length + 4, x, f'⟩)
    (hs : StW s) (hc : CF i q s (exec e i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec e i s).2.buf.length, x, f'⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hE
  have hC := CF.put hs rfl hc
  have hl : (exec (put ins.encode) i s).2.buf.length = s.buf.length + 1 := by simp
  rw [hl]
  iintro #Hc H
  iapply (wp_jit_none (r := ⟨ipc B s.buf.length, x, f⟩) hC rfl hd ha) $$ Hc
  iintro !> %fl %m
  rw [hn, ipc_add4]; iexact H

section
variable {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

local macro "rr" : tactic => `(tactic| (intro _ _; simp only [Instr.next, ARegs.st, AState.regs,
  toNat_rg (show _ < 32 by assumption), toNat_rg (show _ < 32 by omega)]))

/-- The rule of an R-type emitter `X rd a b` computing `op (x a) (x b)`. -/
abbrev RRule (X : Nat → Nat → Nat → JM Unit) (op : BitVec 64 → BitVec 64 → BitVec 64) : Prop :=
  ∀ {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    {rd a b : Nat}, rd < 32 → a < 32 → b < 32 → StW s → CF i q s (exec (X rd a b) i s).2 →
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (X rd a b) i s).2.buf.length, updX x rd (op (x a) (x b)), f⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}

theorem wp_ADD : RRule (G := G) ADD (· + ·) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (ADD_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_SUB : RRule (G := G) SUB ((· - ·)) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (SUB_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_SLT : RRule (G := G) SLT (fun u v => if u.slt v then 1 else 0) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (SLT_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_SLTU : RRule (G := G) SLTU (fun u v => if u < v then 1 else 0) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (SLTU_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_XOR : RRule (G := G) XOR ((· ^^^ ·)) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (XOR_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_OR : RRule (G := G) OR ((· ||| ·)) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (OR_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_AND : RRule (G := G) AND ((· &&& ·)) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (AND_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_MUL : RRule (G := G) MUL ((· * ·)) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (MUL_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_DIV : RRule (G := G) DIV (fun u v => if v = 0 then -1 else u.sdiv v) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (DIV_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_REM : RRule (G := G) REM (fun u v => u.srem v) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (REM_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_ADDW : RRule (G := G) ADDW (fun u v => (u.extractLsb' 0 32 + v.extractLsb' 0 32).signExtend 64) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (ADDW_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_SUBW : RRule (G := G) SUBW (fun u v => (u.extractLsb' 0 32 - v.extractLsb' 0 32).signExtend 64) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (SUBW_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_SLLW : RRule (G := G) SLLW (fun u v => (u.extractLsb' 0 32 <<< v.extractLsb' 0 5).signExtend 64) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (SLLW_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_SRLW : RRule (G := G) SRLW (fun u v => (u.extractLsb' 0 32 >>> v.extractLsb' 0 5).signExtend 64) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (SRLW_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_SRAW : RRule (G := G) SRAW (fun u v => ((u.extractLsb' 0 32).sshiftRight (v.extractLsb' 0 5).toNat).signExtend 64) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (SRAW_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

/-- The rule of an I-type emitter `X rd a imm` computing `op (x a) imm`. -/
abbrev IRule (X : Nat → Nat → Int → JM Unit) (op : BitVec 64 → Int → BitVec 64) : Prop :=
  ∀ {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    {rd a : Nat} {imm : Int}, rd < 32 → a < 32 → StW s → CF i q s (exec (X rd a imm) i s).2 →
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (X rd a imm) i s).2.buf.length, updX x rd (op (x a) imm), f⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}

theorem wp_ADDI : IRule (G := G) ADDI (fun u v => u + (BitVec.ofInt 12 v).signExtend 64) := by
  intro i q s E B x f Φ rd a imm h1 h2 hs hc
  exact wp_e_reg (ADDI_eq imm h1 h2) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2]) hs hc

theorem wp_SLTIU : IRule (G := G) SLTIU (fun u v => if u < (BitVec.ofInt 12 v).signExtend 64 then 1 else 0) := by
  intro i q s E B x f Φ rd a imm h1 h2 hs hc
  exact wp_e_reg (SLTIU_eq imm h1 h2) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2]) hs hc

theorem wp_XORI : IRule (G := G) XORI (fun u v => u ^^^ (BitVec.ofInt 12 v).signExtend 64) := by
  intro i q s E B x f Φ rd a imm h1 h2 hs hc
  exact wp_e_reg (XORI_eq imm h1 h2) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2]) hs hc

theorem wp_ANDI : IRule (G := G) ANDI (fun u v => u &&& (BitVec.ofInt 12 v).signExtend 64) := by
  intro i q s E B x f Φ rd a imm h1 h2 hs hc
  exact wp_e_reg (ANDI_eq imm h1 h2) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2]) hs hc

theorem wp_ADDIW : IRule (G := G) ADDIW (fun u v => ((u + (BitVec.ofInt 12 v).signExtend 64).extractLsb' 0 32).signExtend 64) := by
  intro i q s E B x f Φ rd a imm h1 h2 hs hc
  exact wp_e_reg (ADDIW_eq imm h1 h2) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2]) hs hc

/-- The rule of a shift emitter `X rd a sh` computing `op (x a) sh`. -/
abbrev ShRule (X : Nat → Nat → Int → JM Unit) (op : BitVec 64 → BitVec 6 → BitVec 64) : Prop :=
  ∀ {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    {rd a : Nat} {sh : Int}, rd < 32 → a < 32 → 0 ≤ sh ∧ sh < 64 → StW s →
    CF i q s (exec (X rd a sh) i s).2 →
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (X rd a sh) i s).2.buf.length, updX x rd (op (x a) (BitVec.ofInt 6 sh)), f⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}

theorem wp_SLLI : ShRule (G := G) SLLI (fun u v => u <<< v) := by
  intro i q s E B x f Φ rd a sh h1 h2 h3 hs hc
  exact wp_e_reg (SLLI_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2]) hs hc

theorem wp_SRLI : ShRule (G := G) SRLI (fun u v => u >>> v) := by
  intro i q s E B x f Φ rd a sh h1 h2 h3 hs hc
  exact wp_e_reg (SRLI_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2]) hs hc

theorem wp_SEXT_W {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64}
    {Φ : Byte → IP} {rd a : Nat} (h1 : rd < 32) (h2 : a < 32) (hs : StW s)
    (hc : CF i q s (exec (SEXT_W rd a) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (SEXT_W rd a) i s).2.buf.length,
          updX x rd ((x a).extractLsb' 0 32 |>.signExtend 64), f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  have e : ((x a + (BitVec.ofInt 12 (0 : Int)).signExtend 64).extractLsb' 0 32).signExtend 64 =
      ((x a).extractLsb' 0 32).signExtend 64 := by
    rw [show (BitVec.ofInt 12 (0 : Int)).signExtend 64 = 0#64 by decide, BitVec.add_zero]
  rw [← e]; exact wp_ADDIW h1 h2 hs hc

theorem wp_LUI {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64}
    {Φ : Byte → IP} {rd : Nat} {imm : Int} (h1 : rd < 32) (hs : StW s)
    (hc : CF i q s (exec (LUI rd imm) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (LUI rd imm) i s).2.buf.length,
          updX x rd ((BitVec.ofInt 20 imm ++ 0#12).signExtend 64), f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} :=
  wp_e_reg (LUI_eq imm h1) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1]) hs hc

end

/-! ## Floating point -/

/-- The rule of an FP emitter `X rd a b` writing `op (f a) (f b)` to the FP register `rd`. -/
abbrev FRule (X : Nat → Nat → Nat → JM Unit) (op : BitVec 64 → BitVec 64 → BitVec 64) : Prop :=
  ∀ {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    {rd a b : Nat}, rd < 32 → a < 32 → b < 32 → StW s → CF i q s (exec (X rd a b) i s).2 →
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (X rd a b) i s).2.buf.length, x, updF f rd (op (f a) (f b))⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}

/-- The rule of an FP compare `X rd a b` writing `op (f a) (f b)` to the integer register `rd`. -/
abbrev FXRule (X : Nat → Nat → Nat → JM Unit) (op : BitVec 64 → BitVec 64 → BitVec 64) : Prop :=
  ∀ {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    {rd a b : Nat}, rd < 32 → a < 32 → b < 32 → StW s → CF i q s (exec (X rd a b) i s).2 →
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (X rd a b) i s).2.buf.length, updX x rd (op (f a) (f b)), f⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}

theorem wp_FADD_D : FRule (G := G) FADD_D (fun u v => (riscv_f64Add 0#3 u v).2) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_freg (FADD_D_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_FSUB_D : FRule (G := G) FSUB_D (fun u v => (riscv_f64Sub 0#3 u v).2) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_freg (FSUB_D_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_FMUL_D : FRule (G := G) FMUL_D (fun u v => (riscv_f64Mul 0#3 u v).2) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_freg (FMUL_D_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_FDIV_D : FRule (G := G) FDIV_D (fun u v => (riscv_f64Div 0#3 u v).2) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_freg (FDIV_D_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_FLE_D : FXRule (G := G) FLE_D (fun u v => if (riscv_f64Le u v).2 then 1#64 else 0#64) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (FLE_D_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_FLT_D : FXRule (G := G) FLT_D (fun u v => if (riscv_f64Lt u v).2 then 1#64 else 0#64) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (FLT_D_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

theorem wp_FEQ_D : FXRule (G := G) FEQ_D (fun u v => if (riscv_f64Eq u v).2 then 1#64 else 0#64) := by
  intro i q s E B x f Φ rd a b h1 h2 h3 hs hc
  exact wp_e_reg (FEQ_D_eq h1 h2 h3) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2, toNat_rg h3]) hs hc

section
variable {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
  {rd a : Nat}

theorem wp_FNEG_D (h1 : rd < 32) (h2 : a < 32) (hs : StW s) (hc : CF i q s (exec (FNEG_D rd a) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (FNEG_D rd a) i s).2.buf.length, x,
          updF f rd (~~~(f a) &&& 0x8000000000000000#64 ||| (f a) &&& 0x7FFFFFFFFFFFFFFF#64)⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} :=
  wp_e_freg (FNEG_D_eq h1 h2) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2]) hs hc

theorem wp_FCVT_D_W (h1 : rd < 32) (h2 : a < 32) (hs : StW s) (hc : CF i q s (exec (FCVT_D_W rd a) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (FCVT_D_W rd a) i s).2.buf.length, x,
          updF f rd (riscv_i32ToF64 0#3 ((x a).extractLsb' 0 32)).2⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} :=
  wp_e_freg (FCVT_D_W_eq h1 h2) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2]) hs hc

theorem wp_FMV_D_X (h1 : rd < 32) (h2 : a < 32) (hs : StW s) (hc : CF i q s (exec (FMV_D_X rd a) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (FMV_D_X rd a) i s).2.buf.length, x, updF f rd (x a)⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} :=
  wp_e_freg (FMV_D_X_eq h1 h2) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2]) hs hc

theorem wp_FMV_X_D (h1 : rd < 32) (h2 : a < 32) (hs : StW s) (hc : CF i q s (exec (FMV_X_D rd a) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (FMV_X_D rd a) i s).2.buf.length, updX x rd (f a), f⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} :=
  wp_e_reg (FMV_X_D_eq h1 h2) (by simp) rfl (fun _ _ => by
    simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h1, toNat_rg h2]) hs hc

/-! ## Loads, stores, constants, calls -/

theorem wp_LD {base : Nat} {off : Int} {ad : Addr} {dq : DFrac} {p : Perm} {w : BitVec 64}
    (h1 : rd < 32) (h2 : base < 32) (hs : StW s) (hc : CF i q s (exec (LD rd base off) i s).2)
    (ha : x base + (BitVec.ofInt 12 off).signExtend 64 = ad) (hal : ad.toNat % 8 = 0) (hpr : p.r = true) :
    ⊢ codeAt B (compile i).buf -∗ ptsN ad dq p 8 w -∗
      ▷ (ptsN ad dq p 8 w -∗ WP (AExpr.run ⟨ipc B (exec (LD rd base off) i s).2.buf.length, updX x rd w, f⟩)
        @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [LD_eq off h1 h2] at hc ⊢
  have hC := CF.put hs rfl hc
  have hl : (exec (put (Instr.ld (rg rd) (rg base) (BitVec.ofInt 12 off)).encode) i s).2.buf.length =
    s.buf.length + 1 := by simp
  rw [hl]
  exact wp_jit_ld hC h1 h2 ha hal hpr

theorem wp_LWU {base : Nat} {off : Int} {ad : Addr} {dq : DFrac} {p : Perm} {w : BitVec 32}
    (h1 : rd < 32) (h2 : base < 32) (hs : StW s) (hc : CF i q s (exec (LWU rd base off) i s).2)
    (ha : x base + (BitVec.ofInt 12 off).signExtend 64 = ad) (hal : ad.toNat % 4 = 0) (hpr : p.r = true) :
    ⊢ codeAt B (compile i).buf -∗ ptsN ad dq p 4 w -∗
      ▷ (ptsN ad dq p 4 w -∗ WP (AExpr.run ⟨ipc B (exec (LWU rd base off) i s).2.buf.length,
          updX x rd (w.setWidth 64), f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [LWU_eq off h1 h2] at hc ⊢
  have hC := CF.put hs rfl hc
  have hl : (exec (put (Instr.lwu (rg rd) (rg base) (BitVec.ofInt 12 off)).encode) i s).2.buf.length =
    s.buf.length + 1 := by simp
  rw [hl]
  iintro #Hc Hp H
  iapply (wp_jit_load (r := ⟨ipc B s.buf.length, x, f⟩) (k := 4) (w := w) hC rfl (by simp) rfl
    (by simp only [toNat_rg h2]; exact ha) (by decide) hal hpr) $$ Hc Hp
  iintro !> Hp %fl %m %hld
  simp only [Instr.next, ARegs.st, AState.regs, toNat_rg h2, toNat_rg h1, ha] at hld ⊢
  simp only [hld, Option.getD_some, ipc_add4]
  iapply H $$ Hp

theorem wp_SD {base : Nat} {off : Int} {ad : Addr} {p : Perm} {w : BitVec 64}
    (h1 : rd < 32) (h2 : base < 32) (hs : StW s) (hc : CF i q s (exec (SD rd base off) i s).2)
    (ha : x base + (BitVec.ofInt 12 off).signExtend 64 = ad) (hal : ad.toNat % 8 = 0) (hpr : p.r = true)
    (hpw : p.w = true) :
    ⊢ codeAt B (compile i).buf -∗ ptsN ad (.own 1) p 8 w -∗
      ▷ (ptsN ad (.own 1) p 8 (x rd) -∗ WP (AExpr.run ⟨ipc B (exec (SD rd base off) i s).2.buf.length, x, f⟩)
        @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [SD_eq off h1 h2] at hc ⊢
  have hC := CF.put hs rfl hc
  have hl : (exec (put (Instr.sd (rg base) (rg rd) ((BitVec.ofInt 12 off).extractLsb' 5 7)
      ((BitVec.ofInt 12 off).extractLsb' 0 5)).encode) i s).2.buf.length = s.buf.length + 1 := by simp
  rw [hl]
  exact wp_jit_sd hC h1 h2 ha hal hpr hpw

theorem wp_LI {v : Int} (h1 : rd < 32) (h0 : rd ≠ 0) (o1 : -2 ^ 63 ≤ v) (o2 : v < 2 ^ 63) (hx0 : x 0 = 0)
    (hs : StW s) (hc : CF i q s (exec (LI rd v) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (LI rd v) i s).2.buf.length, updX x rd (BitVec.ofInt 64 v), f⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [exec_LI h1 v o1 o2] at hc ⊢
  have hC := CF.app hs rfl hc
  simp only [List.length_append]
  exact wp_li h1 h0 v o1 o2 hC hx0

theorem wp_LDX {base : Nat} {off : Int} {ad : Addr} {dq : DFrac} {p : Perm} {w : BitVec 64}
    (h1 : rd < 32) (h2 : base < 32) (h3 : base ≠ 31) (o1 : -2 ^ 63 ≤ off) (o2 : off < 2 ^ 63)
    (hx0 : x 0 = 0) (hs : StW s) (hc : CF i q s (exec (LDX rd base off) i s).2)
    (ha : x base + BitVec.ofInt 64 off = ad) (hal : ad.toNat % 8 = 0) (hpr : p.r = true) :
    ⊢ codeAt B (compile i).buf -∗ ptsN ad dq p 8 w -∗
      ▷ (ptsN ad dq p 8 w -∗ WP (AExpr.run ⟨ipc B (exec (LDX rd base off) i s).2.buf.length,
          updX (scr x base off) rd w, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [exec_LDX h1 h2 off o1 o2] at hc ⊢
  have hC := CF.app hs rfl hc
  simp only [List.length_append]
  exact wp_ldx h1 h2 h3 off o1 o2 hC hx0 ha hal hpr

theorem wp_SDX {base : Nat} {off : Int} {ad : Addr} {p : Perm} {w : BitVec 64}
    (h1 : rd < 32) (hr : rd ≠ 31) (h2 : base < 32) (h3 : base ≠ 31) (o1 : -2 ^ 63 ≤ off) (o2 : off < 2 ^ 63)
    (hx0 : x 0 = 0) (hs : StW s) (hc : CF i q s (exec (SDX rd base off) i s).2)
    (ha : x base + BitVec.ofInt 64 off = ad) (hal : ad.toNat % 8 = 0) (hpr : p.r = true) (hpw : p.w = true) :
    ⊢ codeAt B (compile i).buf -∗ ptsN ad (.own 1) p 8 w -∗
      ▷ (ptsN ad (.own 1) p 8 (x rd) -∗ WP (AExpr.run ⟨ipc B (exec (SDX rd base off) i s).2.buf.length,
          scr x base off, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [exec_SDX h1 h2 off o1 o2] at hc ⊢
  have hC := CF.app hs rfl hc
  simp only [List.length_append]
  exact wp_sdx h1 hr h2 h3 off o1 o2 hC hx0 ha hal hpr hpw

theorem wp_JALR {imm : Int} (h1 : rd < 32) (h2 : a < 32) (hs : StW s)
    (hc : CF i q s (exec (JALR rd a imm) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨(x a + (BitVec.ofInt 12 imm).signExtend 64) &&& ~~~1#64,
          updX x rd (ipc B (exec (JALR rd a imm) i s).2.buf.length), f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [JALR_eq imm h1 h2] at hc ⊢
  have hC := CF.put hs rfl hc
  have hl : (exec (put (Instr.jalr (rg rd) (rg a) (BitVec.ofInt 12 imm)).encode) i s).2.buf.length =
    s.buf.length + 1 := by simp
  rw [hl]
  exact wp_jit_jalr hC h1 h2

end

/-! ## Branches -/

omit G in
theorem exec_map {α β} (g : α → β) (m : JM α) (i : JIn) (s : JS) :
    exec (g <$> m) i s = (g (exec m i s).1, (exec m i s).2) := (Eq.trans rfl rfl)

omit G in
theorem exec_branchFwd (f3 a b : Nat) (i : JIn) (s : JS) :
    exec (branchFwd f3 a b) i s = (s.buf.length, { s with buf := s.buf ++ [encB 0 b a f3] }) := by
  simp [branchFwd, exec_bind, put, exec_map]

omit G in
theorem exec_jumpFwd (i : JIn) (s : JS) :
    exec jumpFwd i s = (s.buf.length, { s with buf := s.buf ++ [encJ 0 ZERO] }) := by
  simp [jumpFwd, exec_bind, put, exec_map]

omit G in
theorem exec_patchHere (g : Nat) (i : JIn) (s : JS) :
    exec (patchHere g) i s = exec (patchTo g s.buf.length) i s := by
  simp [patchHere, exec_bind]

omit G in
@[simp] theorem patchTo_len (p t : Nat) (i : JIn) (s : JS) :
    (exec (patchTo p t) i s).2.buf.length = s.buf.length := by
  simp [exec_patchTo]

omit G in
@[simp] theorem patchTo_fix (p t : Nat) (i : JIn) (s : JS) :
    (exec (patchTo p t) i s).2.fix = s.fix := by
  simp [exec_patchTo]

omit G in
@[simp] theorem patchTo_guards (p t : Nat) (i : JIn) (s : JS) :
    (exec (patchTo p t) i s).2.guards = s.guards := by
  simp [exec_patchTo]

omit G in
theorem exec_deoptIf (f3 a b : Nat) (i : JIn) (s : JS) (h : s.guards.length ≠ 64) :
    exec (deoptIf f3 a b) i s = ((),
      { s with buf := s.buf ++ [encB 0 b a f3], guards := s.guards ++ [s.buf.length],
               nguardsTotal := s.nguardsTotal + 1 }) := by
  simp [deoptIf, exec_bind, h, branchFwd, put]

omit G in
open Std.Do in
/-- The emitters keep the loop heads (see `SafeJIT.Jit.HeadKeep`). -/
theorem head_exec {α} {e : JM α}
    (he : ∀ hd, Std.Do.Triple e (fun _ s => ⌜s.head = hd⌝) (⇓ _ _ s => ⌜s.head = hd⌝))
    (i : JIn) (s : JS) : (exec e i s).2.head = s.head :=
  triple_exec (he s.head) i s rfl

omit G in
/-- `jumpToPcUnless` keeps the guards and the type state. -/
theorem jtu_keeps (F a b t : Nat) (i : JIn) (s : JS) :
    (exec (jumpToPcUnless F a b t) i s).2.guards = s.guards ∧ (exec (jumpToPcUnless F a b t) i s).2.stype = s.stype ∧
    (exec (jumpToPcUnless F a b t) i s).2.ssrc = s.ssrc ∧ (exec (jumpToPcUnless F a b t) i s).2.ltype = s.ltype := by
  simp only [jumpToPcUnless, exec_bind, put, exec_modify]
  exact triple_exec (jumpToPc_keeps_t t s.guards s.stype s.ssrc s.ltype) i _ ⟨rfl, rfl, rfl, rfl⟩

/-- `jump_to_pc` jumps straight to the head of the loop at `t` (the code is there already and
the local types imply its facts). -/
def jHead (i : JIn) (s : JS) (t : Nat) : Prop :=
  0 ≤ s.head.getD t (-1) ∧ impliesF s.ltype (nfact i) (i.lf.getD t 0) = true

instance {i s t} : Decidable (jHead i s t) := by unfold jHead; infer_instance

/-- Where `jump_to_pc` from the state `s` ends up (in the final code). -/
def jdest (i : JIn) (s : JS) (t : Nat) : Nat :=
  if jHead i s t then (s.head.getD t (-1)).toNat else lab i t

omit G in
theorem exec_jumpToPc (t : Nat) (i : JIn) (s : JS) :
    exec (jumpToPc t) i s = if jHead i s t then exec (jumpBack (s.head.getD t (-1)).toNat) i s else ((),
      { s with buf := s.buf ++ [encJ 0 ZERO], fix := s.fix ++ [(s.buf.length, t)] }) := by
  unfold jHead
  simp only [jumpToPc, exec_bind, exec_get, exec_read, exec_ite]
  split
  · rfl
  · simp [exec_bind, put]

omit G in
theorem exec_jumpToPc_fix (t : Nat) (i : JIn) (s : JS) (h : ¬ jHead i s t) :
    exec (jumpToPc t) i s = ((),
      { s with buf := s.buf ++ [encJ 0 ZERO], fix := s.fix ++ [(s.buf.length, t)] }) := by
  rw [exec_jumpToPc, if_neg h]

omit G in
theorem Cd.some {i : JIn} {q : Nat} {s : JS} {k : Nat} {w : W} (hc : Cd i q s k)
    (h : (compile i).buf.getD k 0 = w) : (compile i).buf[k]? = some w := by
  rw [← h, List.getElem?_eq_getElem hc.1]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc.1]

/-- A branch emitted with `encB`, to the position `t`. -/
theorem wp_encB {E : CoPset} {B : Addr} {C : List W} {n t f3 a b : Nat} {x f : Nat → BitVec 64}
    {Φ : Byte → IP} (hC : C[n]? = some (encB (poff n t) b a f3)) (h1 : a < 32) (h2 : b < 32)
    (hf : BrF3 f3) (ho : patchOk (encB 0 b a f3) (poff n t) = true) :
    ⊢ codeAt B C -∗
      ▷ (if brCond f3 (x a) (x b) then WP (AExpr.run ⟨ipc B t, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}
         else WP (AExpr.run ⟨ipc B (n + 1), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [encB_eq _ h2 h1 hf] at hC
  rw [patchOk_encB] at ho
  simp only [decide_eq_true_eq] at ho
  exact wp_jit_br hC hf h1 h2 ho.1 ho.2

/-- A jump emitted with `encJ`, to the position `t`. -/
theorem wp_encJ {E : CoPset} {B : Addr} {C : List W} {n t : Nat} {x f : Nat → BitVec 64}
    {Φ : Byte → IP} (hC : C[n]? = some (encJ (poff n t) ZERO))
    (ho : patchOk (encJ 0 ZERO) (poff n t) = true) :
    ⊢ codeAt B C -∗ ▷ WP (AExpr.run ⟨ipc B t, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [encJ_eq _ (by decide)] at hC
  rw [patchOk_encJ] at ho
  simp only [decide_eq_true_eq] at ho
  exact wp_jit_j hC ho.1 ho.2

omit G in
theorem BrF3.lt {f3 : Nat} (h : BrF3 f3) : f3 < 8 := by
  rcases h with h | h | h | h | h | h <;> omega

section
variable {i : JIn} {q : Nat} {s : JS} {E : CoPset} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

/-- A guard: deoptimize (jump to the stub `q`) if the condition holds. -/
theorem wp_deoptIf {f3 a b : Nat} (h1 : a < 32) (h2 : b < 32) (hf : BrF3 f3) (hs : StW s)
    (hc : CF i q s (exec (deoptIf f3 a b) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ (if brCond f3 (x a) (x b) then WP (AExpr.run ⟨ipc B q, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}
         else WP (AExpr.run ⟨ipc B (exec (deoptIf f3 a b) i s).2.buf.length, x, f⟩)
           @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  by_cases hg : s.guards.length = 64
  · exfalso
    have := hc.1
    simp [deoptIf, exec_bind, hg, fail] at this
  rw [exec_deoptIf _ _ _ _ _ hg] at hc ⊢
  have hk := hc.2 s.buf.length (Nat.le_refl _) (by simp)
  have hnf : ∀ t, (s.buf.length, t) ∉ s.fix := fun t h => Nat.lt_irrefl _ (hs.1.1 _ h)
  obtain ⟨ho, hw⟩ := hk.2.2.1 hnf (by simp)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some] at ho hw
  rw [patchW_encB _ _ h2 h1 hf.lt] at hw
  simp only [List.length_append, List.length_cons, List.length_nil]
  exact wp_encB (hk.some (by rw [List.getD_eq_getElem?_getD]; exact hw)) h1 h2 hf ho

omit G in
theorem exec_jumpBack (t : Nat) (i : JIn) (s : JS) :
    exec (jumpBack t) i s = exec (patchTo s.buf.length t) i { s with buf := s.buf ++ [encJ 0 ZERO] } := by
  simp [jumpBack, exec_bind, put]

/-- A jump back to the position `t`. -/
theorem wp_jumpBack {t : Nat} (hs : StW s) (hc : CF i q s (exec (jumpBack t) i s).2) :
    ⊢ codeAt B (compile i).buf -∗ ▷ WP (AExpr.run ⟨ipc B t, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [exec_jumpBack] at hc
  obtain ⟨-, ho, hC⟩ := CFx.unpatch (s2 := { s with buf := s.buf ++ [encJ 0 ZERO] }) (Nat.le_refl _) (by simp)
    (fun t h => Nat.lt_irrefl _ (hs.1.1 _ h)) (fun h => Nat.lt_irrefl _ (hs.2 _ h)) List.not_mem_nil hc.cfx
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some] at ho hC
  rw [patchW_encJ _ _ (by decide)] at hC
  exact wp_encJ hC ho

theorem jumpToPc_len (t : Nat) (i : JIn) (s : JS) :
    (exec (jumpToPc t) i s).2.buf.length = s.buf.length + 1 := by
  rw [exec_jumpToPc]; split
  · simp [exec_jumpBack, exec_patchTo]
  · simp

theorem jumpToPc_ok {t : Nat} (hc : CF i q s (exec (jumpToPc t) i s).2) (hj : ¬ jHead i s t) :
    0 ≤ (loopEnd i).pcMap.getD t (-1) := by
  rw [exec_jumpToPc_fix _ _ _ hj] at hc
  exact ((hc.2 s.buf.length (Nat.le_refl _) (by simp)).2.1 t (by simp)).1

/-- A jump to the code of the bytecode `t`: its head or its entry. -/
theorem wp_jumpToPc {t : Nat} (hs : StW s) (hc : CF i q s (exec (jumpToPc t) i s).2) :
    ⊢ codeAt B (compile i).buf -∗ ▷ WP (AExpr.run ⟨ipc B (jdest i s t), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold jdest
  by_cases hj : jHead i s t
  · rw [if_pos hj]
    rw [exec_jumpToPc, if_pos hj] at hc
    exact wp_jumpBack hs hc
  rw [if_neg hj]
  rw [exec_jumpToPc_fix _ _ _ hj] at hc
  have hk := hc.2 s.buf.length (Nat.le_refl _) (by simp)
  obtain ⟨-, ho, hw⟩ := hk.2.1 t (by simp)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some] at ho hw
  rw [patchW_encJ _ _ (by decide)] at hw
  exact wp_encJ (hk.some (by rw [List.getD_eq_getElem?_getD]; exact hw)) ho

/-- `if !(a <f3> b) goto t`. -/
theorem wp_jumpToPcUnless {f3 a b t : Nat} (h1 : a < 32) (h2 : b < 32) (hf : BrF3 f3) (hs : StW s)
    (hc : CF i q s (exec (jumpToPcUnless f3 a b t) i s).2) :
    (¬ jHead i s t → 0 ≤ (loopEnd i).pcMap.getD t (-1)) ∧
    (⊢ codeAt B (compile i).buf -∗
      ▷ (if brCond f3 (x a) (x b) then
          WP (AExpr.run ⟨ipc B (exec (jumpToPcUnless f3 a b t) i s).2.buf.length, x, f⟩)
            @ Stuckness.NotStuck; E {{ Φ }}
         else ▷ WP (AExpr.run ⟨ipc B (jdest i s t), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) := by
  let s1 : JS := { s with buf := s.buf ++ [encB 8 b a f3] }
  have e : exec (jumpToPcUnless f3 a b t) i s = exec (jumpToPc t) i s1 := by
    simp [jumpToPcUnless, exec_bind, put, s1]
  have ej : jHead i s1 t ↔ jHead i s t := Iff.rfl
  have ed : jdest i s1 t = jdest i s t := rfl
  rw [e, ← ed]
  rw [e] at hc
  have he : Ext s s1 := ext_exec (e := put (encB 8 b a f3)) (fun σ => put_spec _ σ) i hs
  have hs1 : StW s1 := he.sw
  obtain ⟨c0, c1⟩ := CF.split (by simp [s1]) (ext_exec (fun σ => jumpToPc_spec t σ) i hs1) hc
  refine ⟨fun hj => jumpToPc_ok c1 (by rwa [ej]), ?_⟩
  have hC := CF.put hs rfl c0
  rw [encB_eq _ h2 h1 hf] at hC
  have hl : (exec (jumpToPc t) i s1).2.buf.length = s.buf.length + 2 := by
    rw [jumpToPc_len]; simp [s1]
  rw [hl]
  iintro #Hc H
  iapply (wp_jit_br (t := s.buf.length + 2) (by rw [hC]; congr 3; omega) hf h1 h2 (by omega) (by omega))
    $$ Hc
  iintro !>
  split
  · iexact H
  · have := wp_jumpToPc (B := B) (x := x) (f := f) (E := E) (Φ := Φ) hs1 c1
    simp only [s1, List.length_append, List.length_cons, List.length_nil] at this
    iapply this $$ Hc H

/-- A forward branch `g ← branchFwd f3 a b; body; patchHere g`: the branch skips the code of `body`
(from `s1` to `s2`). -/
theorem CF.fwd {f3 a b : Nat} {s2 : JS} (hs : StW s) (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32)
    (hb : Ext { s with buf := s.buf ++ [encB 0 b a f3] } s2)
    (hc : CF i q s (exec (patchTo s.buf.length s2.buf.length) i s2).2) :
    CF i q { s with buf := s.buf ++ [encB 0 b a f3] } s2 ∧
    (compile i).buf[s.buf.length]? = some (encB (poff s.buf.length s2.buf.length) b a f3) ∧
    patchOk (encB 0 b a f3) (poff s.buf.length s2.buf.length) = true := by
  have hl1 : s.buf.length < ({ s with buf := s.buf ++ [encB 0 b a f3] } : JS).buf.length := by simp
  have hl2 := Nat.lt_of_lt_of_le hl1 hb.len
  have hfx : ∀ t, (s.buf.length, t) ∉ s2.fix := fun t h => by
    rw [hb.fix_iff hl1] at h; exact Nat.lt_irrefl _ (hs.1.1 _ h)
  have hgd : s.buf.length ∉ s2.guards := fun h => by
    rw [hb.guard_iff hl1] at h; exact Nat.lt_irrefl _ (hs.2 _ h)
  obtain ⟨c, ho, hC⟩ := CFx.unpatch (Nat.le_refl _) hl2 hfx hgd List.not_mem_nil hc.cfx
  have hw : s2.buf.getD s.buf.length 0 = encB 0 b a f3 := by
    rw [hb.getD hl1]; simp [List.getD_eq_getElem?_getD]
  rw [hw] at ho hC
  rw [patchW_encB _ _ h2 h1 hf.lt] at hC
  refine ⟨(CFx.split (Nat.le_of_lt hl1) hb c).2.cf (fun x hx => ?_), hC, ho⟩
  simp only [List.mem_singleton] at hx; exact Or.inl (hx ▸ hl1)

/-- The forward branch of `CF.fwd` as a rule: taken goes to the end of `body`. -/
theorem wp_fwd {f3 a b : Nat} {s2 : JS} (hs : StW s) (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32)
    (hb : Ext { s with buf := s.buf ++ [encB 0 b a f3] } s2)
    (hc : CF i q s (exec (patchTo s.buf.length s2.buf.length) i s2).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ (if brCond f3 (x a) (x b) then WP (AExpr.run ⟨ipc B s2.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}
         else WP (AExpr.run ⟨ipc B (s.buf.length + 1), x, f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} :=
  have h := CF.fwd hs hf h1 h2 hb hc
  wp_encB h.2.1 h1 h2 hf h.2.2

end

end SafeJIT.Jit
