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

Each instruction is one `safeN_cycle` step with its bridge lemma; fetches are
served from the text segment (`code_fetch`), the string bytes by
`Mem.cstring_load`.  The loop is by induction on the bytes left
(`strlen_loop`), so the spec is stated at a fixed step index.
-/
import SafeJITX86.Code
import SafeJITX86.BridgeStack
import SafeJITX86.BridgeMemAlu7
import SafeJITX86.BridgeMemAluX1
import SafeJITX86.BridgeAluImm8
import SafeJITX86.BridgeNopSib2

namespace SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)

theorem safeN_ret {n : Nat} {f : Regs} {μ : Mem} {os : OS} {pc sp ra : Addr} (hcfg : Cfg f)
    (hpc : f .RIP = pc) (htx : TextPC pc) (hf : μ.load pc 1 = some 0xc3#8 ∧ μ.executable pc 1)
    (hsp : (f .GPR)[4]! = sp) (hra : μ.load sp 8 = some ra) (hrd : μ.readable sp 8)
    (hk : ∀ f', Cfg f' → f' .RIP = ra → f' .GPR = (f .GPR).set! 4 (sp + 8) → SafeN n ⟨f', μ, os⟩) :
    SafeN n ⟨f, μ, os⟩ := by
  apply safeN_cycle (not_atSyscall_of hpc hf.1 (by decide))
    (fun orc => cycle_ret f pc orc hcfg hpc htx ra)
  rintro f' evs ⟨hc', hrip', hgpr', -, -, -, -, -, -, rfl⟩
  subst hsp
  refine ⟨μ, ?_, hk f' hc' hrip' hgpr'⟩
  simp only [serves_read, serves_nil, accessOk_ifetch, and_true]
  exact ⟨hf.1, hf.2, hra, by simpa [accessOk, akIfetch] using hrd⟩

def strlenCode : List Byte :=
  [0x31, 0xc0, 0x80, 0x3f, 0x00, 0x74, 0x19, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xc0, 0x01, 0x80, 0x3c, 0x07, 0x00, 0x75, 0xf6, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xc3]

theorem strlen_code {μ : Mem} (h : Image.seg1.loaded μ) : (codeSeg 0x410760#64 strlenCode).loaded μ :=
  Segment.loaded_slice h 0xf760 strlenCode rfl (by decide) (by decide +kernel)

/-- Fetch `n` code bytes: `fetch` closes `μ.load x n = some v` and `μ.executable x n`. -/
macro "fetch" F:term : tactic => `(tactic| first
  | exact ($F (by decide) (by decide)).1 | exact ($F (by decide) rfl).2)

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
  have F := @code_fetch _ _ _ hcode (by decide)
  subst hsp
  refine safeN_ret hcfg hrip ?_ ?_ (by rw [hgpr]; simp) hra hrd ?_
  · rcases hpc with rfl | rfl <;> decide
  · rcases hpc with rfl | rfl <;> exact ⟨by fetch F, by fetch F⟩
  · intro f' hc' hr' hg'; exact hk f' hc' hr' (by rw [hg', hgpr])

theorem strlen_iter (i : Nat) (hi : i < s.length)
    (hnext : i + 1 < s.length → ∀ f : Regs, Cfg f → f .RIP = 0x410770#64 →
      f .GPR = G.set! 0 (BitVec.ofNat 64 (i + 1)) → SafeN n ⟨f, μ, os⟩)
    (f : Regs) (hcfg : Cfg f) (hrip : f .RIP = 0x410770#64)
    (hgpr : f .GPR = G.set! 0 (BitVec.ofNat 64 i)) : SafeN n ⟨f, μ, os⟩ := by
  have F := @code_fetch _ _ _ hcode (by decide)
  subst hp
  -- add $0x1,%rax
  apply safeN_cycle (not_atSyscall_of hrip (F (by decide) rfl).1 (by decide))
    (fun orc => cycle_add_r64_imm8 f _ orc hcfg hrip (by decide) 0x48#8 0xc0#8 (by decide)
      (by decide) 0x01#8)
  rintro f1 evs ⟨hc1, hrip1, hgpr1, -, -, -, -, -, -, rfl⟩
  refine ⟨μ, ?_, ?_⟩
  · simp only [serves_read, serves_nil, accessOk_ifetch, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fetch F
  simp only [BitVec.reduceAdd] at hrip1
  simp [hgpr] at hgpr1
  -- cmpb $0x0,(%rdi,%rax,1)
  apply safeN_cycle (not_atSyscall_of hrip1 (F (by decide) rfl).1 (by decide))
    (fun orc => cycle_cmp_rm8_imm8_sx0 f1 _ orc hc1 hrip1 (by decide) 0x3c#8 (by decide) (by decide)
      (by decide) 0x07#8 (by decide) (by decide) 0#8 ((s ++ [0]).getD (i + 1) 0)
      (by simpa [hgpr1] using hcan (i + 1) (by omega)))
  rintro f2 evs ⟨hc2, hrip2, hgpr2, hzf2, -, -, -, -, -, rfl⟩
  refine ⟨μ, ?_, ?_⟩
  · have := Mem.cstring_load hs (i := i + 1) (by omega)
    simp only [serves_read, serves_nil, accessOk_ifetch, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try fetch F
    · simpa [hgpr1] using this.1
    · simpa [accessOk, akIfetch, hgpr1] using this.2
  simp only [BitVec.reduceAdd] at hrip2
  -- jne 410770
  apply safeN_cycle (not_atSyscall_of hrip2 (F (by decide) rfl).1 (by decide))
    (fun orc => cycle_jcc_rel8 f2 _ orc hc2 hrip2 (by decide) 0x75#8 (by decide) 0xf6#8)
  rintro f3 evs ⟨hc3, hrip3, hgpr3, -, -, -, -, -, -, rfl⟩
  refine ⟨μ, ?_, ?_⟩
  · simp only [serves_read, serves_nil, accessOk_ifetch, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> fetch F
  simp only [show (0x75#8).extractLsb' 0 4 = 5#4 from rfl, ccHolds_ne, hzf2] at hrip3
  simp at hrip3
  have hz := cstr_getD_eq_zero hs.2.2 (j := i + 1) (by omega)
  simp only [List.getD_eq_getElem?_getD, BitVec.ofNat_eq_ofNat] at hz
  have hg : f3 .GPR = G.set! 0 (BitVec.ofNat 64 (i + 1)) := by
    rw [hgpr3, hgpr2, hgpr1]
  by_cases hl : i + 1 = s.length
  · simp [hz.2 hl] at hrip3
    exact strlen_exit hcode hsp hra hrd hk hc3 _ (.inl rfl) hrip3 (hl ▸ hg)
  · rw [if_pos (by rw [beq_eq_false_iff_ne.2 (mt hz.1 hl)]; rfl)] at hrip3
    exact hnext (by omega) f3 hc3 hrip3 hg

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
  have F := @code_fetch _ _ _ hcode (by decide)
  have hloop := strlen_loop hcode hs hcan hp hsp hra hrd hk
  subst hp
  -- xor %eax,%eax
  apply safeN_cycle (not_atSyscall_of hrip (F (by decide) rfl).1 (by decide))
    (fun orc => cycle_xor_r32 f _ orc hcfg hrip (by decide) 0xc0#8 (by decide))
  rintro f1 evs ⟨hc1, hrip1, hgpr1, -, -, -, -, -, -, rfl⟩
  refine ⟨μ, ?_, ?_⟩
  · simp only [serves_read, serves_nil, accessOk_ifetch, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> fetch F
  simp only [BitVec.reduceAdd] at hrip1
  simp [hgpr] at hgpr1
  -- cmpb $0x0,(%rdi)
  apply safeN_cycle (not_atSyscall_of hrip1 (F (by decide) rfl).1 (by decide))
    (fun orc => cycle_cmp_rm8_imm8_m0 f1 _ orc hc1 hrip1 (by decide) 0x3f#8 (by decide) (by decide)
      (by decide) (by decide) 0#8 ((s ++ [0]).getD 0 0) (by simpa [hgpr1] using hcan 0 (by omega)))
  rintro f2 evs ⟨hc2, hrip2, hgpr2, hzf2, -, -, -, -, -, rfl⟩
  refine ⟨μ, ?_, ?_⟩
  · have := Mem.cstring_load hs (i := 0) (by omega)
    simp only [serves_read, serves_nil, accessOk_ifetch, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try fetch F
    · simpa [hgpr1] using this.1
    · simpa [accessOk, akIfetch, hgpr1] using this.2
  simp only [BitVec.reduceAdd] at hrip2
  -- je 410780
  apply safeN_cycle (not_atSyscall_of hrip2 (F (by decide) rfl).1 (by decide))
    (fun orc => cycle_jcc_rel8 f2 _ orc hc2 hrip2 (by decide) 0x74#8 (by decide) 0x19#8)
  rintro f3 evs ⟨hc3, hrip3, hgpr3, -, -, -, -, -, -, rfl⟩
  refine ⟨μ, ?_, ?_⟩
  · simp only [serves_read, serves_nil, accessOk_ifetch, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> fetch F
  have hz := cstr_getD_eq_zero hs.2.2 (j := 0) (by omega)
  generalize (s ++ [0]).getD 0 0 = x at hzf2 hz
  simp only [show (0x74#8).extractLsb' 0 4 = 4#4 from rfl, ccHolds_e, hzf2, BitVec.sub_zero,
    BitVec.reduceAdd] at hrip3
  have hg : f3 .GPR = G.set! 0 (BitVec.ofNat 64 0) := by rw [hgpr3, hgpr2, hgpr1]
  by_cases hl : 0 = s.length
  · obtain rfl := hz.2 hl
    rw [if_pos (by decide)] at hrip3
    exact strlen_exit hcode hsp hra hrd hk hc3 _ (.inr rfl) hrip3 (hl ▸ hg)
  rw [beq_eq_false_iff_ne.2 (mt hz.1 hl), if_neg (by decide)] at hrip3
  -- nopw 0x0(%rax,%rax,1)
  apply safeN_cycle (not_atSyscall_of hrip3 (F (by decide) rfl).1 (by decide))
    (fun orc => cycle_nop_sx32_p66 f3 _ orc hc3 hrip3 (by decide) 0x84#8 (by decide) (by decide)
      0x00#8 (by decide) 0#32)
  rintro f4 evs ⟨hc4, hrip4, hgpr4, -, -, -, -, -, -, rfl⟩
  refine ⟨μ, ?_, ?_⟩
  · simp only [serves_read, serves_nil, accessOk_ifetch, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fetch F
  simp only [BitVec.reduceAdd] at hrip4
  exact hloop (s.length - 1) 0 (by omega) f4 hc4 hrip4 (by rw [hgpr4, hg])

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
