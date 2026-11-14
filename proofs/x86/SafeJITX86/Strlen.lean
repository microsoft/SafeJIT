/-
The first whole-function proof: `strlen` (at `0x410760`, from musl) is safe
and returns the length of its argument.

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

Each instruction is one `x86_step` with its bridge lemma; the string bytes are
served by `Mem.cstring_load`.  The loop is by induction on the bytes left
(`strlen_loop`), so the spec is stated at a fixed step index.
-/
import SafeJITX86.StepTac
import SafeJITX86.BridgeStack
import SafeJITX86.BridgeMemAlu7
import SafeJITX86.BridgeMemAluX1
import SafeJITX86.BridgeAluImm8
import SafeJITX86.BridgeNopSib2

namespace SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)

def strlenCode : List Byte :=
  [0x31, 0xc0, 0x80, 0x3f, 0x00, 0x74, 0x19, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xc0, 0x01, 0x80, 0x3c, 0x07, 0x00, 0x75, 0xf6, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xc3]

theorem strlen_code {μ : Mem} (h : Image.seg1.loaded μ) : (codeSeg 0x410760#64 strlenCode).loaded μ :=
  seg1_slice h 0xf760 strlenCode (by decide) (by decide +kernel)

section
variable {n : Nat} {μ : Mem} {os : OS} {p sp ra : Addr} {s : List Byte} {G : Vector (BitVec 64) 16}
  (hcode : (codeSeg 0x410760#64 strlenCode).loaded μ) (hs : μ.cstring p s)
  (hcan : ∀ i ≤ s.length, Canonical (p + BitVec.ofNat 64 i))
  (hp : G[7]! = p) (hsp : G[4]! = sp) (hra : μ.load sp 8 = some ra) (hrd : μ.readable sp 8)
  (hk : ∀ f' : Regs, Cfg f' → f' .RIP = ra →
    f' .GPR = (G.set! 0 (BitVec.ofNat 64 s.length)).set! 4 (sp + 8) → SafeN n ⟨f', μ, os⟩)
include hcode hs hcan hp hsp hra hrd hk

omit hs hcan hp in
theorem strlen_exit {f : Regs} (hcfg : Cfg f) (pc : Addr)
    (hpc : pc = 0x41077a#64 ∨ pc = 0x410780#64) (hrip : f .RIP = pc)
    (hgpr : f .GPR = G.set! 0 (BitVec.ofNat 64 s.length)) : SafeN n ⟨f, μ, os⟩ := by
  subst hsp
  rcases hpc with rfl | rfl <;>
  · x86_step cycle_ret (v := ra)
    · exact hra
    · exact hrd
    exact hk f hcfg hrip hgpr

theorem strlen_iter (i : Nat) (hi : i < s.length)
    (hnext : i + 1 < s.length → ∀ f : Regs, Cfg f → f .RIP = 0x410770#64 →
      f .GPR = G.set! 0 (BitVec.ofNat 64 (i + 1)) → SafeN n ⟨f, μ, os⟩)
    (f : Regs) (hcfg : Cfg f) (hrip : f .RIP = 0x410770#64)
    (hgpr : f .GPR = G.set! 0 (BitVec.ofNat 64 i)) : SafeN n ⟨f, μ, os⟩ := by
  subst hp
  -- add $0x1,%rax
  x86_step cycle_add_r64_imm8
  -- cmpb $0x0,(%rdi,%rax,1)
  x86_step cycle_cmp_rm8_imm8_sx0 (v := (s ++ [0]).getD (i + 1) 0)
  · exact hcan (i + 1) (by omega)
  · exact (Mem.cstring_load hs (by omega)).1
  · exact (Mem.cstring_load hs (by omega)).2
  -- jne 410770
  x86_step cycle_jcc_rel8
  have hz := cstr_getD_eq_zero hs.2.2 (j := i + 1) (by omega)
  by_cases hl : i + 1 = s.length
  · rw [hz.2 hl, if_neg (by decide)] at hrip
    exact strlen_exit hcode hsp hra hrd hk hcfg _ (.inl rfl) hrip (hl ▸ hgpr)
  · rw [if_pos (by rw [beq_eq_false_iff_ne.2 (mt hz.1 hl)]; rfl)] at hrip
    exact hnext (by omega) f hcfg hrip hgpr

theorem strlen_loop : ∀ k i, i + k + 1 = s.length → ∀ f : Regs, Cfg f → f .RIP = 0x410770#64 →
    f .GPR = G.set! 0 (BitVec.ofNat 64 i) → SafeN n ⟨f, μ, os⟩ := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact strlen_iter hcode hs hcan hp hsp hra hrd hk i (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact strlen_iter hcode hs hcan hp hsp hra hrd hk i (by omega) fun _ => ih (i + 1) (by omega)

theorem strlen_body {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410760#64) (hgpr : f .GPR = G) :
    SafeN n ⟨f, μ, os⟩ := by
  have hloop := strlen_loop hcode hs hcan hp hsp hra hrd hk
  subst hp
  -- xor %eax,%eax
  x86_step cycle_xor_r32
  -- cmpb $0x0,(%rdi)
  x86_step cycle_cmp_rm8_imm8_m0 (v := (s ++ [0]).getD 0 0)
  · simpa using hcan 0 (by omega)
  · simpa using (Mem.cstring_load hs (i := 0) (by omega)).1
  · simpa using (Mem.cstring_load hs (i := 0) (by omega)).2
  -- je 410780
  x86_step cycle_jcc_rel8
  have hz := cstr_getD_eq_zero hs.2.2 (j := 0) (by omega)
  by_cases hl : 0 = s.length
  · rw [hz.2 hl, if_pos (by decide)] at hrip
    exact strlen_exit hcode hsp hra hrd hk hcfg _ (.inr rfl) hrip (by rw [← hl]; exact hgpr)
  rw [if_neg (by rw [beq_eq_false_iff_ne.2 (mt hz.1 hl)]; decide)] at hrip
  -- nopw 0x0(%rax,%rax,1)
  x86_step cycle_nop_sx32_p66
  exact hloop (s.length - 1) 0 (by omega) f hcfg hrip hgpr

end

/-- **`strlen`.** Called with a C string `s` at RDI and the return address
`ra` on the stack, `strlen` returns to `ra` with RAX = `s.length`, RSP
popped, the other general-purpose registers unchanged, and memory and kernel
state unchanged (flags and the registers the bridge lemmas do not mention
are unconstrained). -/
theorem strlen_spec {n : Nat} {σ : PState} {s : List Byte} {ra : Addr}
    (hcfg : Cfg σ.regs) (hrip : σ.regs .RIP = 0x410760#64) (hseg : Image.seg1.loaded σ.mem)
    (hs : σ.mem.cstring (σ.regs .GPR)[7]! s)
    (hcan : ∀ i ≤ s.length, Canonical ((σ.regs .GPR)[7]! + BitVec.ofNat 64 i))
    (hra : σ.mem.load (σ.regs .GPR)[4]! 8 = some ra) (hrd : σ.mem.readable (σ.regs .GPR)[4]! 8)
    (hk : ∀ f' : Regs, Cfg f' → f' .RIP = ra →
      f' .GPR = ((σ.regs .GPR).set! 0 (BitVec.ofNat 64 s.length)).set! 4 ((σ.regs .GPR)[4]! + 8) →
      SafeN n ⟨f', σ.mem, σ.os⟩) :
    SafeN n σ :=
  strlen_body (strlen_code hseg) hs hcan rfl rfl hra hrd hk hcfg hrip rfl
