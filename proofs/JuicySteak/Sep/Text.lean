/-
Instruction rules for `.text`.

`textCode` owns every word of `.text` read-only; it is persistent, so a proof
holds it in its intuitionistic context throughout.  The rules here are the
generic rules of `Sep.Rules` specialised to text word `k`: the instruction is
read off `textAt k` by `rfl` and its fetch is discharged from `textCode`.
-/
import JuicySteak.Sep.Rules

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

/-- Read-only ownership of `.text`. -/
def textCode : IP :=
  iprop(□ ∀ k, ⌜k < textLen⌝ → instrAt (textAddr k) (textAt k).encode)

instance : Persistent textCode := by unfold textCode; infer_instance

theorem textCode_at {k : Nat} {i : Instr} {pc : Addr} (hk : k < textLen) (ht : textAt k = .insn i)
    (hpc : pc = textAddr k) : textCode ⊢ instrAt pc i.encode := by
  subst hpc
  have : i.encode = (textAt k).encode := by rw [ht]; rfl
  rw [this]
  unfold textCode
  iintro #H
  iapply H
  ipureintro; exact hk

theorem textCode_ecall {k : Nat} {pc : Addr} (hk : k < textLen) (ht : textAt k = .ecall)
    (hpc : pc = textAddr k) : textCode ⊢ instrAt pc ecallInsn := by
  subst hpc
  have : ecallInsn = (textAt k).encode := by rw [ht]; rfl
  rw [this]
  unfold textCode
  iintro #H
  iapply H
  ipureintro; exact hk

theorem wp_text_none {E : CoPset} (k : Nat) (hk : k < textLen) {i : Instr} (ht : textAt k = .insn i)
    {r : ARegs} (hpc : r.pc = textAddr k) (hd : Instr.decode i.encode = some i)
    (ha : i.access r = .none) {Φ : Byte → IP} :
    ⊢ textCode -∗
      ▷ (∀ fl m, WP (AExpr.run (i.next (r.st m) fl).regs) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht H
  ihave Hi := (textCode_at hk ht hpc) $$ Ht
  iapply (wp_none ha (hpc ▸ textAddr_textPC k hk) hd) $$ Hi H

theorem wp_text_load {E : CoPset} (k : Nat) (hk : k < textLen) {i : Instr} (ht : textAt k = .insn i)
    {r : ARegs} (hpc : r.pc = textAddr k) (hd : Instr.decode i.encode = some i)
    {a' a : Addr} {n : Nat} {dq : DFrac} {p : Perm} {w : BitVec (8 * n)}
    (ha : i.access r = .load a' n) (haa : a' = a) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hal : a.toNat % n = 0) (hpr : p.r = true) {Φ : Byte → IP} :
    ⊢ textCode -∗ ptsN a dq p n w -∗
      ▷ (ptsN a dq p n w -∗ ∀ fl m, ⌜m.mem.load a' n = some w⌝ -∗
        WP (AExpr.run (i.next (r.st m) fl).regs) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst haa
  iintro #Ht Hp H
  ihave Hi := (textCode_at hk ht hpc) $$ Ht
  iapply (wp_load ha hn hal hpr (hpc ▸ textAddr_textPC k hk) hd) $$ Hi Hp H

theorem wp_text_store {E : CoPset} (k : Nat) (hk : k < textLen) {i : Instr}
    (ht : textAt k = .insn i) {r : ARegs} (hpc : r.pc = textAddr k)
    (hd : Instr.decode i.encode = some i)
    {a' a : Addr} {n : Nat} {p : Perm} {w w' : BitVec (8 * n)}
    (ha : i.access r = .store a' n w') (haa : a' = a) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (hal : a.toNat % n = 0)
    (hpr : p.r = true) (hpw : p.w = true) {Φ : Byte → IP} :
    ⊢ textCode -∗ ptsN a (.own 1) p n w -∗
      ▷ (ptsN a (.own 1) p n w' -∗ WP (AExpr.run ⟨r.pc + 4, r.x, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst haa
  iintro #Ht Hp H
  ihave Hi := (textCode_at hk ht hpc) $$ Ht
  iapply (wp_store ha hn hal hpr hpw (hpc ▸ textAddr_textPC k hk) hd) $$ Hi Hp H

end JuicySteak.Sep
