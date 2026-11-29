import SafeJIT.Holds
import SafeJIT.Proc.Mem
import SafeJIT.Proc.MemFacts
import SafeJIT.Proc.Syscall
import SafeJIT.Sep.Bytecode
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Ghost
import SafeJIT.Sep.Kind
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.PtsN
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Sys`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

omit LY J in
theorem add_one_ofNat (a : Addr) (i : Nat) : a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
omit LY J in
/-- The owned map `h` holds the bytes `bs` with protection `p` at `a`. -/
def HasB (h : MemF Cell) (a : Addr) (p : Perm) (bs : List Byte) : Prop :=
  ∀ i (hi : i < bs.length), get? h (a + BitVec.ofNat 64 i) = some ⟨p, bs[i]⟩
omit LY J in
theorem HasB.cons {h : MemF Cell} {a : Addr} {p : Perm} {b : Byte} {bs : List Byte}
    (h0 : get? h a = some ⟨p, b⟩) (h1 : HasB h (a + 1) p bs) : HasB h a p (b :: bs) := by
  intro i hi
  cases i with
  | zero => simpa using h0
  | succ i =>
    have := h1 i (by simpa using hi)
    rwa [add_one_ofNat] at this
section
variable [G : EngineGS]
omit LY J in
theorem bytesQ_lookup {h : MemF Cell} {dq : DFrac} {p : Perm} :
    ∀ (bs : List Byte) (a : Addr), ⊢ (G.γm ↪●MAP h) -∗ bytesQ a dq p bs -∗ ⌜HasB h a p bs⌝
  | [], a => by iintro _ _; ipureintro; intro i hi; simp at hi
  | b :: bs, a => by
    simp only [bytesQ, ptsC]
    iintro Hauth ⟨H0, Hrest⟩
    ihave %h0 := ghost_map_lookup $$ Hauth H0
    ihave %h1 := bytesQ_lookup bs (a + 1) $$ Hauth Hrest
    ipureintro
    exact HasB.cons h0 h1
end

section
variable [G : EngineGS]
omit LY J in
theorem ptsC_ne {a b : Addr} {dq : DFrac} {c d : Cell} :
    ⊢ (a ↦ₘ c) -∗ (b ↦ₘ{dq} d) -∗ ⌜a ≠ b⌝ := by
  unfold ptsC; exact ghost_map_elem_ne _ _ _ _ _ _
end

section
variable [G : EngineGS]
omit LY J in
/-- Owned bytes are not in the clean set (whose cells are read-only). -/
theorem cleanK_excl {K : MemF Unit} {p : Perm} :
    ∀ (bs : List Byte) (a : Addr),
    ⊢ ([∗map] x ↦ _u ∈ K, (∃ c, x ↦ₘ{.discard} c) ∗ cleanAt x) -∗ bytesAt a p bs -∗
      bytesAt a p bs ∗ ⌜∀ i < bs.length, get? K (a + BitVec.ofNat 64 i) = none⌝
  | [], a => by
    iintro _ H
    iframe H
    ipureintro; intro i hi; simp at hi
  | b :: bs, a => by
    simp only [bytesQ_cons]
    iintro #Hm ⟨H0, Hr⟩
    ihave ⟨Hr, %hr⟩ := cleanK_excl bs (a + 1) $$ Hm Hr
    cases hk : get? K a with
    | some u =>
      ihave ⟨⟨%c, Hc⟩, -⟩ := BigSepM.bigSepM_lookup hk $$ Hm
      ihave %hne := ptsC_ne $$ H0 Hc
      exact (hne rfl).elim
    | none =>
      iframe H0 Hr
      ipureintro
      intro i hi
      cases i with
      | zero => simpa using hk
      | succ i =>
        have := hr i (by simp at hi; omega)
        rwa [add_one_ofNat] at this
end

section
variable [G : EngineGS]
omit LY J in
/-- **Framing the clean set around owned bytes**: whatever happens to the owned
bytes `bs`, the clean set survives a change that keeps the other read-only
clean cells. -/
theorem cleanI_frame {h : MemF Cell} {μ : Mem} {p : Perm} (bs : List Byte) (a : Addr) :
    ⊢ cleanI h μ -∗ bytesAt a p bs -∗ bytesAt a p bs ∗ ∀ (h' : MemF Cell) (μ' : Mem),
      ⌜∀ x c, (∀ i < bs.length, x ≠ a + BitVec.ofNat 64 i) → get? h x = some c →
        c.perm.w = false → μ.dirty x = false → get? h' x = some c ∧ μ'.dirty x = false⌝ -∗
      cleanI h' μ' := by
  unfold cleanI cleanK
  iintro ⟨%K, HK, #Hm, %hK⟩ Hb
  ihave ⟨Hb, %hn⟩ := cleanK_excl bs a $$ Hm Hb
  iframe Hb
  iintro %h' %μ' %H
  iexists K
  iframe HK Hm
  ipureintro
  intro x hx
  obtain ⟨c, hc, hw, hd⟩ := hK x hx
  obtain ⟨hc', hd'⟩ := H x c (fun i hi he => by subst he; rw [hn i hi] at hx; cases hx) hc hw hd
  exact ⟨c, hc', hw, hd'⟩
end

section
variable [G : EngineGS]
omit LY J in
omit G in
theorem not_inRange {a x : Addr} {n : Nat} (hn : n ≤ 2 ^ 64)
    (H : ∀ i < n, x ≠ a + BitVec.ofNat 64 i) : Mem.inRange a n x = false := by
  cases hr : Mem.inRange a n x
  · rfl
  · simp only [Mem.inRange, decide_eq_true_eq] at hr
    exact (H _ hr (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega)).elim
end

section
variable [G : EngineGS]
omit LY J in
/-- A write inside owned, writable bytes keeps the clean set. -/
theorem HasB.cleanI {h h' : MemF Cell} {μ μ' : Mem} {a : Addr} {p : Perm} {bs : List Byte}
    (hh : HasB h a p bs) (hpw : p.w = true)
    (hh' : ∀ x, Mem.inRange a bs.length x = false → get? h' x = get? h x)
    (hd : ∀ x, Mem.inRange a bs.length x = false → μ'.dirty x = μ.dirty x) :
    cleanI h μ ⊢ cleanI h' μ' :=
  cleanI_mono (write_keeps (fun x c hx hc => by
    have hi : (x - a).toNat < bs.length := by simpa [Mem.inRange] using hx
    have e : a + BitVec.ofNat 64 (x - a).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    have := hh _ hi
    rw [e, hc] at this; cases this; exact hpw) hh' hd)
end

section
variable [G : EngineGS]
omit LY J in
/-- Read-only bytes that are clean in memory join the clean set. -/
theorem cleanI_addB {h : MemF Cell} {μ : Mem} {p : Perm} (hpw : p.w = false) :
    ∀ (bs : List Byte) (a : Addr), HasB h a p bs →
    (∀ i < bs.length, μ.dirty (a + BitVec.ofNat 64 i) = false) →
    ⊢ cleanI h μ -∗ bytesQ a .discard p bs ==∗ cleanI h μ ∗ cleanN a bs.length
  | [], _, _, _ => by
    iintro Hc _
    imodintro
    iframe Hc
    simp only [List.length_nil, cleanN]; iempintro
  | b :: bs, a, hh, hd => by
    simp only [bytesQ_cons, List.length_cons, cleanN]
    iintro Hc ⟨#H0, #Hr⟩
    imod cleanI_add (c := ⟨p, b⟩) (by
        have h0 := hh 0 (by simp)
        rw [show a + BitVec.ofNat 64 0 = a by simp] at h0; exact h0) hpw (by simpa using hd 0 (by simp)) $$ Hc H0
      with ⟨Hc, #Ht⟩
    imod cleanI_addB hpw bs (a + 1) (fun i hi => by
        have := hh (i + 1) (by simp; omega); rw [add_one_ofNat]; simpa using this)
      (fun i hi => by rw [add_one_ofNat]; exact hd (i + 1) (by simp; omega)) $$ Hc Hr
      with ⟨Hc, #Hn⟩
    imodintro
    iframe Hc Ht Hn
end

section
variable [G : EngineGS]
omit LY J in
theorem cleanN_add : ∀ (m : Nat) (a : Addr) (n : Nat),
    cleanN a (m + n) ⊢ cleanN a m ∗ cleanN (a + BitVec.ofNat 64 m) n
  | 0, a, n => by
    simp only [Nat.zero_add, cleanN, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    exact emp_sep.2
  | m + 1, a, n => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [cleanN]
    iintro ⟨#H0, #Hr⟩
    ihave ⟨#H1, #H2⟩ := cleanN_add m (a + 1) n $$ Hr
    rw [add_one_ofNat]
    iframe H0 H1 H2
end

section
variable [G : EngineGS]
omit LY J in
theorem cleanN_slice {a b : Addr} {n : Nat} (i m : Nat) (hb : b = a + BitVec.ofNat 64 i)
    (h : i + m ≤ n) : cleanN a n ⊢ cleanN b m := by
  subst hb
  obtain ⟨k, rfl⟩ : ∃ k, n = i + m + k := ⟨n - (i + m), by omega⟩
  rw [Nat.add_assoc]
  exact (cleanN_add i a (m + k)).trans (sep_elim_right.trans ((cleanN_add m _ k).trans sep_elim_left))
end

section
variable [G : EngineGS]
omit LY J in
omit G in
theorem sysStep_exit {nr : BitVec 64} {a : Nat → BitVec 64} {μ : Mem} {os : OS} {c : Byte}
    (h : sysStep nr a μ os (.exit c)) : nr.toNat = Sys.nr_exit_group ∨ nr.toNat = Sys.nr_exit := by
  unfold sysStep at h
  by_cases hx : nr.toNat = Sys.nr_exit_group ∨ nr.toNat = Sys.nr_exit
  · exact hx
  · rw [if_neg hx] at h
    repeat' split at h
    all_goals simp_all
end

section
variable [G : EngineGS]
omit LY J in
omit G in
theorem HasB.take {h : MemF Cell} {a : Addr} {p : Perm} {bs : List Byte} (hh : HasB h a p bs)
    (k : Nat) : HasB h a p (bs.take k) := fun i hi => by
  simp only [List.length_take] at hi
  simpa using hh i (by omega)
end

section
variable [G : EngineGS]
omit LY J in
/-- The outcomes of `write(fd, bs)` to the output stream `s`. -/
def WriteRes (os : OS) (s : Nat) (bs : List Byte) (v : BitVec 64) (os' : OS) : Prop :=
  (Sys.isErr v ∧ os' = os) ∨
  ∃ k, k ≤ bs.length ∧ (0 < k ∨ bs.length = 0) ∧ v = BitVec.ofNat 64 k ∧
    os' = { os with out := os.out ++ [(s, bs.take k)] }
end

omit LY J in
theorem stdoutOf_append (out : List (Nat × List Byte)) (s : Nat) (bs : List Byte) :
    stdoutOf (out ++ [(s, bs)]) = stdoutOf out ++ if s = 1 then bs else [] := by
  unfold stdoutOf
  by_cases h : s = 1 <;> simp [h, List.filter_append, List.flatMap_append]

omit LY J in
/-- Only `write` changes the recorded output. -/
theorem sysStep_out {nr : BitVec 64} {a : Nat → BitVec 64} {μ μ' : Mem} {os os' : OS} {v : BitVec 64}
    (h : sysStep nr a μ os (.ret v μ' os')) (hw : nr.toNat ≠ Sys.nr_write) : os'.out = os.out := by
  unfold sysStep at h
  simp only [if_neg hw, SysOutcome.ret.injEq, reduceCtorEq] at h
  repeat' (split at h)
  all_goals grind

section
variable [G : EngineGS]
omit LY J in
def CloseRes (os : OS) (fd : Nat) (v : BitVec 64) (os' : OS) : Prop :=
  (Sys.isErr v ∧ os' = os) ∨ (v = 0 ∧ os' = { os with fds := Sys.updFd os.fds fd none })
end

section
variable [G : EngineGS]
omit LY J in
def LseekRes (os : OS) (fd : Nat) (whence : Nat) (o : BitVec 64) (v : BitVec 64) (os' : OS) : Prop :=
  (Sys.isErr v ∧ os' = os) ∨
  ∃ cs off, os.fds fd = some (.file cs off) ∧ ∃ base : Int,
    (whence = Sys.SEEK_SET ∧ base = 0 ∨ whence = Sys.SEEK_CUR ∧ base = off ∨
      whence = Sys.SEEK_END ∧ base = cs.length) ∧
    0 ≤ base + o.toInt ∧ v = BitVec.ofInt 64 (base + o.toInt) ∧
    os' = { os with fds := Sys.updFd os.fds fd (some (.file cs (base + o.toInt).toNat)) }
end

section
variable [G : EngineGS]
omit LY J in
omit G in
theorem loadList_succ {μ : Mem} {a : Addr} {n : Nat} {l : List Byte}
    (h : μ.loadList a (n + 1) = some l) :
    ∃ c r, μ a = some c ∧ μ.loadList (a + 1) n = some r ∧ l = c.val :: r := by
  simp only [Mem.loadList] at h
  rcases hc : μ a with _ | c <;> simp [hc] at h
  rcases hr : μ.loadList (a + 1#64) n with _ | r <;> simp [hr] at h
  exact ⟨c, r, rfl, rfl, h.symm⟩
end

section
variable [G : EngineGS]
omit LY J in
def OpenRes (os : OS) (s : List Byte) (v : BitVec 64) (os' : OS) : Prop :=
  (Sys.isErr v ∧ os' = os) ∨
  ∃ cs fd, os.fs s = some cs ∧ os.fds fd = none ∧ fd < 2 ^ 31 ∧ v = BitVec.ofNat 64 fd ∧
    os' = { os with fds := Sys.updFd os.fds fd (some (.file cs 0)) }
end

section
variable [G : EngineGS]
omit LY J in
/-- Overwrite owned bytes (values and protection). -/
theorem bytesQ_update {h : MemF Cell} {p p' : Perm} :
    ∀ (bs bs' : List Byte) (a : Addr), bs'.length = bs.length → bs.length < 2 ^ 64 →
    ⊢ (G.γm ↪●MAP h) -∗ bytesAt a p bs ==∗ ∃ h' : MemF Cell, (G.γm ↪●MAP h') ∗ bytesAt a p' bs' ∗
      ⌜∀ x, get? h' x = if Mem.inRange a bs.length x then
        some ⟨p', bs'.getD (x - a).toNat 0⟩ else get? h x⌝
  | [], [], a, _, _ => by
    iintro Hauth _
    imodintro
    iexists h
    iframe Hauth
    isplit
    · simp only [bytesQ_nil]; iempintro
    · ipureintro; intro x; simp [Mem.inRange]
  | b :: bs, b' :: bs', a, hl, hn => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hn
    simp only [bytesQ, ptsC]
    iintro Hauth ⟨H0, Hrest⟩
    imod (ghost_map_update (H := MemF) ⟨p', b'⟩) $$ Hauth H0 with ⟨Hauth, H0⟩
    imod (bytesQ_update bs bs' (a + 1) hl (by omega)) $$ Hauth Hrest
      with ⟨%h', Hauth, Hrest, %hh'⟩
    imodintro
    iexists h'
    iframe Hauth
    isplitl [H0 Hrest]
    · iframe H0 Hrest
    · ipureintro
      intro x
      rw [hh' x, LawfulPartialMap.get?_insert, List.length_cons]
      exact range_step (by simpa using hn) (fun i => some ⟨p', (b' :: bs').getD i 0⟩) _
end

section
variable [G : EngineGS]
omit LY J in
/-- The outcomes of `read(fd, buf, len)`: `data` is what was read. -/
def ReadRes (os : OS) (fd len : Nat) (v : BitVec 64) (data : List Byte) (os' : OS) : Prop :=
  (Sys.isErr v ∧ data = [] ∧ os' = os) ∨
  (os.fds fd = some .input ∧ data.length ≤ len ∧ v = BitVec.ofNat 64 data.length ∧ os' = os) ∨
  ∃ cs off, os.fds fd = some (.file cs off) ∧ ∃ k, k ≤ len ∧ k ≤ cs.length - off ∧
    (0 < k ∨ len = 0 ∨ cs.length ≤ off) ∧ data = (cs.drop off).take k ∧
    v = BitVec.ofNat 64 k ∧
    os' = { os with fds := Sys.updFd os.fds fd (some (.file cs (off + k))) }
end

section
variable [G : EngineGS]
omit LY J in
omit G in
theorem ReadRes.len {os os' : OS} {fd len : Nat} {v : BitVec 64} {data : List Byte}
    (h : ReadRes os fd len v data os') : data.length ≤ len := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, h, -⟩ | ⟨cs, off, -, k, hk, -, -, rfl, -⟩
  · simp
  · exact h
  · simp; omega
end

section
variable [G : EngineGS]
omit LY J in
/-- A successful `mmap` of `L` bytes at `v`. -/
def MmapOk (v : Addr) (L : Nat) : Prop :=
  Sys.pageAligned v ∧ v.toNat + L ≤ Sys.userTop ∧
  (v.toNat + L ≤ Mem.clintBase ∨ Mem.clintBase + Mem.clintSize ≤ v.toNat)
end

section
variable [G : EngineGS]
omit LY J in
/-- A successful kernel `mmap` of `N` bytes at `v`: page-aligned, below `TASK_SIZE`
and away from the CLINT.  It may reach above `Sys.userTop`. -/
def MmapK (v : Addr) (N : Nat) : Prop :=
  Sys.pageAligned v ∧ v.toNat + N ≤ Sys.taskTop ∧
  (v.toNat + N ≤ Mem.clintBase ∨ Mem.clintBase + Mem.clintSize ≤ v.toNat)
end

section
variable [G : EngineGS]
omit LY J in
/-- The part of `N` bytes at `v` below `Sys.userTop`, the part the proof may own. -/
def lowLen (v : Addr) (N : Nat) : Nat := min N (Sys.userTop - v.toNat)
end


end SafeJIT.Sep
