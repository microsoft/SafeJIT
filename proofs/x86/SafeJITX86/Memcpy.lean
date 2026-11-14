/-
`memcpy` (at `0x410660`, `src/libc/string.c`) copies its source bytes to the
destination and returns.

    410660: mov    %rdi,%rax
    410663: test   %rdx,%rdx
    410666: je     410682
    410668: xor    %ecx,%ecx
    41066a: nopw   0x0(%rax,%rax,1)
    410670: movzbl (%rsi,%rcx,1),%r8d
    410675: mov    %r8b,(%rax,%rcx,1)
    410679: add    $0x1,%rcx
    41067d: cmp    %rcx,%rdx
    410680: jne    410670
    410682: ret

The loop is by induction on the bytes left (`memcpy_loop`); after `i`
iterations memory is `μ.storeList d (bs.take i)`, as in the RV64 proof.
-/
import SafeJITX86.Bridges
import SafeJIT.Proc.MemFacts

namespace SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS Cell)
open SafeJIT.Proc.Mem (samePerm_storeList can_sub storeList_outside
  storeList_snoc storeList_nil loadList_get)

def memcpyCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x48, 0x85, 0xd2, 0x74, 0x1a, 0x31, 0xc9, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x44, 0x0f, 0xb6, 0x04, 0x0e, 0x44, 0x88, 0x04, 0x08, 0x48, 0x83, 0xc1, 0x01, 0x48, 0x39, 0xca,
   0x75, 0xee, 0xc3]

theorem memcpy_code {μ : Mem} (h : Image.seg1.loaded μ) : (codeSeg 0x410660#64 memcpyCode).loaded μ :=
  seg1_slice h 0xf660 memcpyCode (by decide) (by decide +kernel)

/-- `[a, a+m)` and `[b, b+n)` do not overlap. -/
def RangeDisjoint (a : Addr) (m : Nat) (b : Addr) (n : Nat) : Prop :=
  a.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ a.toNat

theorem load_one_of {μ : Mem} {a : Addr} {c : Cell} (h : μ a = some c) :
    μ.load a 1 = some c.val := by
  simp [Mem.load, h]; bv_decide

theorem vector_set!_getElem!_same {α : Type} [Inhabited α] {n : Nat} (v : Vector α n) (i : Nat) :
    v.set! i v[i]! = v := by
  ext j hj; by_cases e : i = j <;> simp [e, hj]

theorem vector_set!_18 {α : Type} {n : Nat} (v : Vector α n) (r a b c : α) :
    (((v.set! 8 r).set! 1 a).set! 8 b).set! 1 c = (v.set! 8 b).set! 1 c := by
  ext j hj; by_cases e1 : 1 = j <;> by_cases e8 : 8 = j <;> simp [e1, e8]

theorem vector_set!_8_same {α : Type} [Inhabited α] (v : Vector α 16) (a x : α) :
    ((v.set! 0 a).set! 8 v[8]!).set! 1 x = (v.set! 0 a).set! 1 x := by
  ext j hj
  by_cases e : j = 8
  · subst e; simp
  · by_cases e1 : 1 = j <;> by_cases e0 : 0 = j <;> simp [e0, e1, Ne.symm e]

theorem vector_set!_1_same {α : Type} [Inhabited α] (v : Vector α 16) (a : α) :
    (v.set! 0 a).set! 1 v[1]! = v.set! 0 a := by
  ext j hj
  by_cases e : j = 1
  · subst e; simp
  · by_cases e0 : 0 = j <;> simp [e0, Ne.symm e]

theorem ofBool_sub_eq_zero {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofBool (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = 0#1) ↔ a ≠ b := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      omega
    simp only [h, ne_eq, not_false_eq_true, iff_true]
    rw [show (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = false from beq_eq_false_iff_ne.2 this]
    rfl

section
variable {n : Nat} {μ : Mem} {os : OS} {sp ra : Addr} {bs : List Byte} {G : Vector (BitVec 64) 16}
  (hcode : (codeSeg 0x410660#64 memcpyCode).loaded μ)
  (hlen : G[2]!.toNat = bs.length)
  (hs : μ.loadList G[6]! bs.length = some bs) (hsr : μ.readable G[6]! bs.length)
  (hdr : μ.readable G[7]! bs.length) (hdw : μ.writable G[7]! bs.length)
  (hcan : ∀ i < bs.length, Canonical (G[6]! + BitVec.ofNat 64 i) ∧ Canonical (G[7]! + BitVec.ofNat 64 i))
  (hdis : RangeDisjoint G[7]! bs.length G[6]! bs.length)
  (hsp : G[4]! = sp) (hra : (μ.storeList G[7]! bs).load sp 8 = some ra) (hrd : μ.readable sp 8)
  (hk : ∀ f' : Regs, Cfg f' → f' .RIP = ra → ∀ r1 r8 : BitVec 64,
    f' .GPR = (((G.set! 0 G[7]!).set! 8 r8).set! 1 r1).set! 4 (sp + 8) →
    SafeN n ⟨f', μ.storeList G[7]! bs, os⟩)
include hcode hlen hs hsr hdr hdw hcan hdis hsp hra hrd hk

omit hcode hlen hs hsr hdr hdw hcan hdis in
theorem memcpy_exit (hcode' : (codeSeg 0x410660#64 memcpyCode).loaded (μ.storeList G[7]! bs))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410682#64) (r1 r8 : BitVec 64)
    (hgpr : f .GPR = ((G.set! 0 G[7]!).set! 8 r8).set! 1 r1) :
    SafeN n ⟨f, μ.storeList G[7]! bs, os⟩ := by
  subst hsp
  x86_step (v := ra)
  · exact hra
  · exact (samePerm_storeList μ _ bs).can hrd
  exact hk f hcfg hrip r1 r8 hgpr

omit hcode in
theorem memcpy_iter (i : Nat) (hi : i < bs.length)
    (hnext : i + 1 < bs.length → ∀ f : Regs, Cfg f → f .RIP = 0x410670#64 → ∀ r : BitVec 64,
      f .GPR = ((G.set! 0 G[7]!).set! 8 r).set! 1 (BitVec.ofNat 64 (i + 1)) →
      (codeSeg 0x410660#64 memcpyCode).loaded (μ.storeList G[7]! (bs.take (i + 1))) →
      SafeN n ⟨f, μ.storeList G[7]! (bs.take (i + 1)), os⟩)
    (f : Regs) (hcfg : Cfg f) (hrip : f .RIP = 0x410670#64) (r : BitVec 64)
    (hgpr : f .GPR = ((G.set! 0 G[7]!).set! 8 r).set! 1 (BitVec.ofNat 64 i))
    (hc0 : (codeSeg 0x410660#64 memcpyCode).loaded (μ.storeList G[7]! (bs.take i))) :
    SafeN n ⟨f, μ.storeList G[7]! (bs.take i), os⟩ := by
  have hlt : bs.length < 2 ^ 64 := hlen ▸ G[2]!.isLt
  have hsl := hsr.1
  have hdl := hdr.1
  obtain ⟨c, hc, hci⟩ := loadList_get hs i hi
  have hout : ¬ ((G[6]! + BitVec.ofNat 64 i) - G[7]!).toNat < (bs.take i).length := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
    unfold RangeDisjoint at hdis
    rcases hdis with h | h <;> bv_omega
  have hc' : (μ.storeList G[7]! (bs.take i)) (G[6]! + BitVec.ofNat 64 i) = some c := by
    rw [storeList_outside _ _ _ _ hout, hc]
  have hsp' := samePerm_storeList μ G[7]! (bs.take i)
  have hst := storeList_snoc μ G[7]! (bs.take i) c.val c.val rfl (by simp; omega)
  have ht : bs.take i ++ [c.val] = bs.take (i + 1) := by rw [List.take_add_one, hci]; rfl
  rw [List.length_take, Nat.min_eq_left (by omega), ht] at hst
  -- movzbl (%rsi,%rcx,1),%r8d
  x86_step (v := c.val)
  · exact (hcan i hi).1
  · exact load_one_of hc'
  · exact hsp'.can (can_sub hsr i 1 (by omega))
  -- mov %r8b,(%rax,%rcx,1)
  x86_step
  · exact (hcan i hi).2
  · exact hsp'.can (can_sub hdr i 1 (by omega))
  · exact hsp'.can (can_sub hdw i 1 (by omega))
  rw [hst] at hc0 ⊢
  -- add $0x1,%rcx; cmp %rcx,%rdx; jne 410670
  x86_step; x86_step; x86_step
  rw [vector_set!_18] at hgpr
  have h2 : G[2]! = BitVec.ofNat 64 bs.length := by rw [← hlen]; simp
  rw [h2] at hrip
  by_cases hl : i + 1 = bs.length
  · rw [if_neg fun h => (ofBool_sub_eq_zero hlt (by omega)).1 h hl.symm] at hrip
    have hb : bs.take (i + 1) = bs := by rw [hl, List.take_length]
    rw [hb] at hc0 ⊢
    exact memcpy_exit hsp hra hrd hk hc0 hcfg hrip _ _ hgpr
  · rw [if_pos ((ofBool_sub_eq_zero hlt (by omega)).2 (Ne.symm hl))] at hrip
    exact hnext (by omega) f hcfg hrip _ hgpr hc0

omit hcode in
theorem memcpy_loop : ∀ k i, i + k + 1 = bs.length → ∀ f : Regs, Cfg f → f .RIP = 0x410670#64 →
    ∀ r : BitVec 64, f .GPR = ((G.set! 0 G[7]!).set! 8 r).set! 1 (BitVec.ofNat 64 i) →
    (codeSeg 0x410660#64 memcpyCode).loaded (μ.storeList G[7]! (bs.take i)) →
    SafeN n ⟨f, μ.storeList G[7]! (bs.take i), os⟩ := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact memcpy_iter hlen hs hsr hdr hdw hcan hdis hsp hra hrd hk i (by omega)
      fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact memcpy_iter hlen hs hsr hdr hdw hcan hdis hsp hra hrd hk i (by omega)
      fun _ => ih (i + 1) (by omega)

theorem memcpy_body {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410660#64) (hgpr : f .GPR = G) :
    SafeN n ⟨f, μ, os⟩ := by
  have hloop := memcpy_loop hlen hs hsr hdr hdw hcan hdis hsp hra hrd hk
  have hlt : bs.length < 2 ^ 64 := hlen ▸ G[2]!.isLt
  -- mov %rdi,%rax; test %rdx,%rdx; je 410682
  x86_step; x86_step; x86_step
  by_cases h0 : bs.length = 0
  · have hz : G[2]! = 0 := BitVec.eq_of_toNat_eq (by rw [hlen, h0]; rfl)
    rw [hz, if_pos (by decide)] at hrip
    rw [← storeList_nil μ G[7]!, ← List.eq_nil_of_length_eq_zero h0] at hcode ⊢
    exact memcpy_exit hsp hra hrd hk hcode hcfg hrip _ _
      (by rw [hgpr, vector_set!_8_same, vector_set!_1_same])
  have hz : G[2]! ≠ 0 := fun h => h0 (by rw [← hlen, h]; rfl)
  rw [if_neg (by rw [show (G[2]! == 0) = false from beq_eq_false_iff_ne.2 hz]; decide)] at hrip
  -- xor %ecx,%ecx; nopw 0x0(%rax,%rax,1)
  x86_step; x86_step
  rw [show μ = μ.storeList G[7]! (bs.take 0) by simp [storeList_nil]] at hcode ⊢
  exact hloop (bs.length - 1) 0 (by omega) f hcfg hrip _
    (by rw [hgpr, vector_set!_8_same]) hcode

end

/-- **`memcpy`.** Called with destination RDI, source RSI and length RDX = `bs.length`,
where the source holds `bs` and is readable, the destination is readable and writable, the
two ranges do not overlap, and the return address `ra` is on the stack, `memcpy` returns to
`ra` with the destination overwritten with `bs`, RAX = RDI, RSP popped, RCX and R8
clobbered, and the other general-purpose registers unchanged. -/
theorem memcpy_spec {n : Nat} {σ : PState} {bs : List Byte} {ra : Addr}
    (hcfg : Cfg σ.regs) (hrip : σ.regs .RIP = 0x410660#64) (hseg : Image.seg1.loaded σ.mem)
    (hlen : (σ.regs .GPR)[2]!.toNat = bs.length)
    (hs : σ.mem.loadList (σ.regs .GPR)[6]! bs.length = some bs)
    (hsr : σ.mem.readable (σ.regs .GPR)[6]! bs.length)
    (hdr : σ.mem.readable (σ.regs .GPR)[7]! bs.length)
    (hdw : σ.mem.writable (σ.regs .GPR)[7]! bs.length)
    (hcan : ∀ i < bs.length, Canonical ((σ.regs .GPR)[6]! + BitVec.ofNat 64 i) ∧
      Canonical ((σ.regs .GPR)[7]! + BitVec.ofNat 64 i))
    (hdis : RangeDisjoint (σ.regs .GPR)[7]! bs.length (σ.regs .GPR)[6]! bs.length)
    (hra : (σ.mem.storeList (σ.regs .GPR)[7]! bs).load (σ.regs .GPR)[4]! 8 = some ra)
    (hrd : σ.mem.readable (σ.regs .GPR)[4]! 8)
    (hk : ∀ f' : Regs, Cfg f' → f' .RIP = ra → ∀ r1 r8 : BitVec 64,
      f' .GPR = ((((σ.regs .GPR).set! 0 (σ.regs .GPR)[7]!).set! 8 r8).set! 1 r1).set! 4
        ((σ.regs .GPR)[4]! + 8) →
      SafeN n ⟨f', σ.mem.storeList (σ.regs .GPR)[7]! bs, σ.os⟩) :
    SafeN n σ :=
  memcpy_body (memcpy_code hseg) hlen hs hsr hdr hdw hcan hdis rfl hra hrd hk hcfg hrip rfl

end SafeJIT.X86
