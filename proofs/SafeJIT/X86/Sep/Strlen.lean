/-
`strlen` (at `0x40adc0`, from musl) in the separation logic: it reads the string
and the return address it is given, and returns the length.

    410760: xor    %eax,%eax
    410762: cmpb   $0x0,(%rdi)
    410765: je     410780
    410767: nopw   0x0(%rax,%rax,1)
    410770: add    $0x1,%rax
    410774: cmpb   $0x0,(%rdi,%rax,1)
    410778: jne    410770
    41077a: ret
    41077b: nopl   0x0(%rax,%rax,1)
    410780: ret

Each instruction is one `xstep`; the loop is by induction on the bytes left
(`strlen_loop`).
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.Strlen
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.BridgeStack
import SafeJIT.X86.BridgeMemAlu7
import SafeJIT.X86.BridgeMemAluX1
import SafeJIT.X86.BridgeAluImm8
import SafeJIT.X86.BridgeNopSib2

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def strlenCode : List Byte :=
  [0x31, 0xc0, 0x80, 0x3f, 0x00, 0x74, 0x19, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xc0, 0x01, 0x80, 0x3c, 0x07, 0x00, 0x75, 0xf6, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xc3]

variable [G : EngineGS]

theorem strlen_code : textCode ⊢ codeAt 0x40adc0#64 strlenCode := textCode_code (by decide +kernel)

section
variable {E : CoPset} {Φ : Byte → IP} {p sp ra : Addr} {s : List Byte} {dq dq' : DFrac}
  {pm pm' : Perm} {Gr : Vector (BitVec 64) 16}

theorem strlen_exit (hsp : Gr[4]! = sp) (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (pc : Addr)
    (hpc : pc = 0x40adda#64 ∨ pc = 0x40ade0#64) (hrip : f .RIP = pc)
    (hgpr : f .GPR = Gr.set! 0 (BitVec.ofNat 64 s.length)) :
    ⊢ codeAt 0x40adc0#64 strlenCode -∗ bytesQ p dq pm (s ++ [0]) -∗ bytesQ sp dq' pm' (qword ra) -∗
      strlenK E Φ p sp ra s dq dq' pm pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hsp
  iintro #Hc Hs Hr HK
  rcases hpc with rfl | rfl <;>
  · xstep Hc with Hr (v := ra)
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply HK $$ %f %⟨hcfg, hrip, hgpr⟩ Hs Hr

/-- The loop at `0x40add0`, from RAX = `i`. -/
abbrev strlenLoop (E : CoPset) (Φ : Byte → IP) (p sp ra : Addr) (s : List Byte) (dq dq' : DFrac)
    (pm pm' : Perm) (Gr : Vector (BitVec 64) 16) (i : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x40add0#64 → f .GPR = Gr.set! 0 (BitVec.ofNat 64 i) →
    ⊢ codeAt 0x40adc0#64 strlenCode -∗ bytesQ p dq pm (s ++ [0]) -∗ bytesQ sp dq' pm' (qword ra) -∗
      strlenK E Φ p sp ra s dq dq' pm pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

theorem strlen_iter (hp : Gr[7]! = p) (hsp : Gr[4]! = sp) (h0 : (0 : Byte) ∉ s) (hpr : pm.r = true)
    (hpr' : pm'.r = true)
    (i : Nat) (hi : i < s.length)
    (hnext : i + 1 < s.length → strlenLoop E Φ p sp ra s dq dq' pm pm' Gr (i + 1)) :
    strlenLoop E Φ p sp ra s dq dq' pm pm' Gr i := by
  intro f hcfg hrip hgpr
  subst hp
  iintro #Hc Hs Hr HK
  -- add $0x1,%rax
  xstep Hc
  -- cmpb $0x0,(%rdi,%rax,1)
  xstep Hc with Hs (v := (s ++ [0]).getD (i + 1) 0)
  · exact (huser (i + 1) (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit hpr (by simp; omega)
  -- jne 410770
  xstep Hc
  have hz := cstr_getD_eq_zero h0 (j := i + 1) (by omega)
  by_cases hl : i + 1 = s.length
  · rw [hz.2 hl, if_neg (by decide)] at hrip
    iapply (strlen_exit hsp hpr' hcfg _ (.inl rfl) hrip (hl ▸ hgpr)) $$ Hc Hs Hr HK
  · rw [if_pos (by rw [beq_eq_false_iff_ne.2 (mt hz.1 hl)]; rfl)] at hrip
    iapply (hnext (by omega) f hcfg hrip hgpr) $$ Hc Hs Hr HK

theorem strlen_loop (hp : Gr[7]! = p) (hsp : Gr[4]! = sp) (h0 : (0 : Byte) ∉ s) (hpr : pm.r = true)
    (hpr' : pm'.r = true) :
    ∀ k i, i + k + 1 = s.length → strlenLoop E Φ p sp ra s dq dq' pm pm' Gr i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact strlen_iter hp hsp h0 hpr hpr' i (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact strlen_iter hp hsp h0 hpr hpr' i (by omega) fun _ => ih (i + 1) (by omega)

end

spec_holds strlen_spec := by
  replace hrip : f .RIP = 0x40adc0#64 := hrip
  generalize hG : f .GPR = Gr at *
  have hloop := strlen_loop (E := E) (Φ := Φ) (ra := ra) (dq := dq) (dq' := dq')
    (rfl : Gr[7]! = _) (rfl : Gr[4]! = _) h0 hpr hpr'
  iintro #Ht Hs Hr HK
  ihave #Hc := strlen_code $$ Ht
  -- xor %eax,%eax
  xstep Hc
  -- cmpb $0x0,(%rdi)
  xstep Hc with Hs (v := (s ++ [0]).getD 0 0)
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.load1 (i := 0) (by simp)
  · simpa using hdat.readable hfit hpr (n := 1) (off := 0) (by simp)
  -- je 410780
  xstep Hc
  have hz := cstr_getD_eq_zero h0 (j := 0) (by omega)
  by_cases hl : 0 = s.length
  · rw [hz.2 hl, if_pos (by decide)] at hrip
    iapply (strlen_exit rfl hpr' hcfg _ (.inr rfl) hrip (by rw [← hl]; exact hgpr)) $$ Hc Hs Hr HK
  rw [if_neg (by rw [beq_eq_false_iff_ne.2 (mt hz.1 hl)]; decide)] at hrip
  -- nopw 0x0(%rax,%rax,1)
  xstep Hc
  iapply (hloop (s.length - 1) 0 (by omega) f hcfg hrip hgpr) $$ Hc Hs Hr HK

end SafeJIT.X86.Sep
