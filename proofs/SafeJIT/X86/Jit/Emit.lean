import SafeJIT.X86.Jit.Exec
import SafeJIT.X86.Jit.Intf.Model
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges

/-! # Executing emitted x86 code

Rules for running instructions the compile model emits (`SafeJIT.X86.Jit.Exec`) from JIT code
`codeAt B C` at a symbolic address `B`: the instruction's bytes `bs` occur in `C` at offset `n`
(`JSeg C n bs`) and the code fits below the bridges' text limit (`x86JitFits B C.length`).
Instruction fetches are served by `code_fetch`, and the step by the sail-x86 bridge lemmas. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes `bs` occur in the code `C` at offset `n`. -/
def JSeg (C : List Byte) (n : Nat) (bs : List Byte) : Prop :=
  ∃ pre post, C = pre ++ bs ++ post ∧ pre.length = n

theorem JSeg.getD {C : List Byte} {n : Nat} {bs : List Byte} (h : JSeg C n bs) {k : Nat}
    (hk : k < bs.length) : C.getD (n + k) 0 = bs.getD k 0 := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left hk]

theorem JSeg.le {C : List Byte} {n : Nat} {bs : List Byte} (h : JSeg C n bs) :
    n + bs.length ≤ C.length := by
  obtain ⟨pre, post, rfl, rfl⟩ := h; simp

theorem JSeg.left {C : List Byte} {n : Nat} {bs bs' : List Byte} (h : JSeg C n (bs ++ bs')) :
    JSeg C n bs := by
  obtain ⟨pre, post, rfl, rfl⟩ := h; exact ⟨pre, bs' ++ post, by simp, rfl⟩

theorem JSeg.right {C : List Byte} {n : Nat} {bs bs' : List Byte} (h : JSeg C n (bs ++ bs')) :
    JSeg C (n + bs.length) bs' := by
  obtain ⟨pre, post, rfl, rfl⟩ := h; exact ⟨pre ++ bs, post, by simp, by simp⟩

/-- The address of offset `n` of the code at `B`. -/
abbrev jpc (B : Addr) (n : Nat) : Addr := B + BitVec.ofNat 64 n

@[simp] theorem jpc_add (B : Addr) (n k : Nat) : jpc B n + BitVec.ofNat 64 k = jpc B (n + k) := by
  simp only [jpc, BitVec.add_assoc, BitVec.ofNat_add]

/-- Instruction fetch of byte `k` of an emitted instruction. -/
theorem jseg_fetch1 {μ : Mem} {B : Addr} {C : List Byte} {n : Nat} {bs : List Byte}
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n bs) {k : Nat}
    (hk : k < bs.length) :
    μ.load (jpc B (n + k)) 1 = some (bs.getD k 0) ∧ μ.executable (jpc B (n + k)) 1 := by
  have hl := hs.le
  unfold x86JitFits at hfit
  have e : (jpc B (n + k) - B).toNat = n + k := by
    rw [jpc, show ∀ x y : BitVec 64, x + y - x = y from fun x y => by bv_omega, BitVec.toNat_ofNat]
    omega
  refine code_fetch hc (by omega) (by rw [e]; omega) ?_
  rw [e]; simp only [leBytes, Nat.add_zero, hs.getD hk]
  generalize bs.getD k 0 = v; bv_decide

theorem leBytes_congr : ∀ {n : Nat} {f g : Nat → Byte}, (∀ j < n, f j = g j) → leBytes n f = leBytes n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [leBytes]
    rw [leBytes_congr (n := n) (fun j hj => h (j + 1) (by omega)), h 0 (by omega)]

/-- Instruction fetch of bytes `k … k + m - 1` of an emitted instruction. -/
theorem jseg_fetch {μ : Mem} {B : Addr} {C : List Byte} {n : Nat} {bs : List Byte}
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n bs) {k m : Nat}
    (hk : k + m ≤ bs.length) :
    μ.load (jpc B (n + k)) m = some (leBytes m fun j => bs.getD (k + j) 0) ∧
      μ.executable (jpc B (n + k)) m := by
  have hl := hs.le
  unfold x86JitFits at hfit
  have e : (jpc B (n + k) - B).toNat = n + k := by
    rw [jpc, show ∀ x y : BitVec 64, x + y - x = y from fun x y => by bv_omega, BitVec.toNat_ofNat]
    omega
  refine code_fetch hc (by omega) (by rw [e]; omega) ?_
  rw [e]; exact leBytes_congr fun j hj => by rw [Nat.add_assoc, hs.getD (by omega)]

theorem leBytes_le32 (v : BitVec 32) : leBytes 4 (fun j => (le32 v).getD j 0) = v := by
  rw [le32_eq_bytesOf]; exact leBytes_bytesOf4 v

/-- The REX.W and ModRM bytes `emit` produces for `reg` and the memory operand `[rm + …]`
(with `mod = md`) decode back to `reg` and `rm`. -/
theorem rexW_modrm_facts : ∀ reg rm : Fin 16, ∀ md : Fin 3,
    let x := BitVec.ofNat 8 (rexOf 1 reg rm)
    let b := BitVec.ofNat 8 (md.val <<< 6 ||| (reg.val % 8) <<< 3 ||| rm.val % 8)
    x.extractLsb' 3 5 = 0b01001#5 ∧ (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat = rm.val ∧
      (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat = reg.val ∧
      b.extractLsb' 6 2 = BitVec.ofNat 2 md.val ∧ (b.extractLsb' 0 3 = 4#3 ↔ rm.val % 8 = 4) ∧
      (b.extractLsb' 0 3 = 5#3 ↔ rm.val % 8 = 5) ∧ x ≠ 0x0f#8 ∧ rexOf 1 reg rm ≠ 0x40 ∧
      rexOf 1 reg rm < 256 := by
  decide

theorem rexW_ne (reg rm : Nat) (hr : reg < 16) (hb : rm < 16) : rexOf 1 reg rm ≠ 0x40 :=
  (rexW_modrm_facts ⟨reg, hr⟩ ⟨rm, hb⟩ ⟨0, by decide⟩).2.2.2.2.2.2.2.1

/-- The bytes of a REX.W instruction `opc` (one opcode byte) with a memory operand `[rm + disp]`. -/
theorem emitB_mem (opc reg rm : Nat) (disp : Int) (hr : reg < 16) (hb : rm < 16) (ho : opc ≤ 0xff)
    (hb4 : rm % 8 ≠ 4) :
    emitB 0 1 opc reg true rm disp =
      [BitVec.ofNat 8 (rexOf 1 reg rm), BitVec.ofNat 8 opc,
        BitVec.ofNat 8 (modOf rm disp <<< 6 ||| (reg % 8) <<< 3 ||| rm % 8)] ++
      (if modOf rm disp = 1 then [BitVec.ofInt 8 disp] else []) ++
      (if modOf rm disp = 2 then le32 (BitVec.ofInt 32 disp) else []) := by
  have h1 := rexW_ne reg rm hr hb
  have h2 : ¬ 255 < opc := by omega
  have h3 : opc % 256 = opc := by omega
  simp [emitB, memB, h1, h2, h3, RSP, hb4]

theorem modOf_cases (rm : Nat) (disp : Int) :
    (modOf rm disp = 0 ∧ disp = 0 ∧ rm % 8 ≠ 5) ∨
      (modOf rm disp = 1 ∧ -128 ≤ disp ∧ disp < 128) ∨ modOf rm disp = 2 := by
  unfold modOf RBP; split
  · left; omega
  · split
    · right; left; omega
    · right; right; rfl

theorem sext8_ofInt (off : Int) (h1 : -128 ≤ off) (h2 : off < 128) :
    (BitVec.ofInt 8 off).signExtend 64 = BitVec.ofInt 64 off := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

theorem sext32_ofInt (off : Int) (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (BitVec.ofInt 32 off).signExtend 64 = BitVec.ofInt 64 off := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

@[simp] theorem jpc_one (B : Addr) (n : Nat) : jpc B n + 1 = jpc B (n + 1) := by
  simp only [jpc, BitVec.add_assoc, BitVec.ofNat_add]; rfl
@[simp] theorem jpc_2 (B : Addr) (n : Nat) : jpc B n + 2 = jpc B (n + 2) := by
  simp only [jpc, BitVec.add_assoc, BitVec.ofNat_add]; rfl
@[simp] theorem jpc_3 (B : Addr) (n : Nat) : jpc B n + 3 = jpc B (n + 3) := by
  simp only [jpc, BitVec.add_assoc, BitVec.ofNat_add]; rfl
@[simp] theorem jpc_4 (B : Addr) (n : Nat) : jpc B n + 4 = jpc B (n + 4) := by
  simp only [jpc, BitVec.add_assoc, BitVec.ofNat_add]; rfl
@[simp] theorem jpc_5 (B : Addr) (n : Nat) : jpc B n + 5 = jpc B (n + 5) := by
  simp only [jpc, BitVec.add_assoc, BitVec.ofNat_add]; rfl
@[simp] theorem jpc_6 (B : Addr) (n : Nat) : jpc B n + 6 = jpc B (n + 6) := by
  simp only [jpc, BitVec.add_assoc, BitVec.ofNat_add]; rfl
@[simp] theorem jpc_7 (B : Addr) (n : Nat) : jpc B n + 7 = jpc B (n + 7) := by
  simp only [jpc, BitVec.add_assoc, BitVec.ofNat_add]; rfl
@[simp] theorem jpc_8 (B : Addr) (n : Nat) : jpc B n + 8 = jpc B (n + 8) := by
  simp only [jpc, BitVec.add_assoc, BitVec.ofNat_add]; rfl

theorem jpc_textPC {B : Addr} {C : List Byte} {n : Nat} (hfit : x86JitFits B C.length)
    (hn : n < C.length) : TextPC (jpc B n) := by
  unfold TextPC; unfold x86JitFits at hfit
  rw [BitVec.lt_def, jpc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · simp; omega

/-- The registers after `mov r, [base + off]` loaded `w`, continuing at `pc'`. -/
def jldPost (f f' : Regs) (pc' : Addr) (r : Nat) (w : BitVec 64) : Prop :=
  Cfg f' ∧ f' .RIP = pc' ∧ f' .GPR = (f .GPR).set! r w ∧ f' .ZF = f .ZF ∧ f' .SF = f .SF ∧
    f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧ f' .ZMM = f .ZMM

/-- **An emitted `LOAD r, base, off`** (`mov r, [base + off]`), as a cycle obligation. -/
theorem jload_stepS {μ : Mem} {os : OS} {B : Addr} {C : List Byte} {n r base : Nat} {off : Int}
    {f : Regs} {a : Addr} {p : Perm} {w : BitVec 64}
    (hr : r < 16) (hb : base < 16) (hb4 : base % 8 ≠ 4) (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31)
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n (ldB r base off))
    (hcfg : Cfg f) (hrip : f .RIP = jpc B n) (ha : (f .GPR)[base]! + BitVec.ofInt 64 off = a)
    (hpr : p.r = true) (hd : Sep.Holds μ a p (bytesOf 8 w)) (hfd : a.toNat + 8 < 2 ^ 64)
    (hua : UserAddr a) :
    StepS f μ os fun f' μ' => μ' = μ ∧ jldPost f f' (jpc B (n + (ldB r base off).length)) r w := by
  rw [bytesOf_qword] at hd
  have hld : μ.load a 8 = some w := hd.load8 (by simpa [Sep.qword] using hfd)
  have hrd : μ.readable a 8 := by
    simpa using hd.readable (by simpa [Sep.qword] using hfd) hpr (n := 8) (off := 0) (by simp [Sep.qword])
  have hca : Canonical a := hua.canonical
  simp only [ldB] at hs ⊢
  rw [emitB_mem 0x8b r base off hr hb (by decide) hb4] at hs ⊢
  have F := fun k (hk : k < 3) => jseg_fetch1 hc hfit hs (k := k) (by simp; omega)
  have htx : TextPC (jpc B n) := jpc_textPC hfit (by have := hs.le; simp at this; omega)
  rcases modOf_cases base off with ⟨h0, rfl, h5⟩ | ⟨h1, o1, o2⟩ | h2
  · obtain ⟨hx, hm, hrr, hbm, hb4', hb5', hx0, -, -⟩ :=
      rexW_modrm_facts ⟨r, hr⟩ ⟨base, hb⟩ ⟨0, by decide⟩
    simp only [h0] at hbm hb4' hb5' hm hrr F ⊢
    refine stepS_cycle (not_atSyscall_of hrip (by simpa using (F 0 (by omega)).1) hx0)
      (fun orc => cycle_load_r64_m0 f _ orc hcfg hrip htx _ hx _ hbm (mt hb4'.1 hb4) (mt hb5'.1 h5) w
        (by rw [hm]; simpa [← ha] using hca)) ?_
    rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨μ, ?_, rfl, h1, by simpa [jpc_add] using h2, by rw [h3, hrr], h4, h5, h6, h7, h8, h9⟩
    rw [h10, hm]; simp only [jpc_one, jpc_2]
    have ha' : (f .GPR)[base]! = a := by simpa using ha
    exact serves_cons_ifetch (by simpa using (F 0 (by omega)).1) (by simpa using (F 0 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 1 (by omega)).1) (by simpa using (F 1 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 2 (by omega)).1) (by simpa using (F 2 (by omega)).2) <|
      serves_cons_data (by rwa [ha']) (by rwa [ha']) rfl
  · obtain ⟨hx, hm, hrr, hbm, hb4', -, hx0, -, -⟩ :=
      rexW_modrm_facts ⟨r, hr⟩ ⟨base, hb⟩ ⟨1, by decide⟩
    simp only [h1] at hbm hb4' hm hrr hs F ⊢
    have F3 := jseg_fetch1 hc hfit hs (k := 3) (by simp)
    refine stepS_cycle (not_atSyscall_of hrip (by simpa using (F 0 (by omega)).1) hx0)
      (fun orc => cycle_load_r64_d8 f _ orc hcfg hrip htx _ hx _ hbm (mt hb4'.1 hb4) (BitVec.ofInt 8 off) w
        (by rw [hm, sext8_ofInt off o1 o2, ha]; exact hca)) ?_
    rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨μ, ?_, rfl, h1, by simpa [jpc_add] using h2, by rw [h3, hrr], h4, h5, h6, h7, h8, h9⟩
    rw [h10, hm, sext8_ofInt off o1 o2, ha]; simp only [jpc_one, jpc_2, jpc_3]
    exact serves_cons_ifetch (by simpa using (F 0 (by omega)).1) (by simpa using (F 0 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 1 (by omega)).1) (by simpa using (F 1 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 2 (by omega)).1) (by simpa using (F 2 (by omega)).2) <|
      serves_cons_ifetch (by simpa using F3.1) (by simpa using F3.2) <|
      serves_cons_data hld hrd rfl
  · obtain ⟨hx, hm, hrr, hbm, hb4', -, hx0, -, -⟩ :=
      rexW_modrm_facts ⟨r, hr⟩ ⟨base, hb⟩ ⟨2, by decide⟩
    simp only [h2, show ((2 : Nat) = 1) = False by decide, if_false, if_true, List.append_nil]
      at hbm hb4' hm hrr hs F ⊢
    have F3 := jseg_fetch hc hfit hs (k := 3) (m := 4) (by simp [le32])
    have e3 : ∀ o : BitVec 8, (leBytes 4 fun j => ([BitVec.ofNat 8 (rexOf 1 r base), o,
        BitVec.ofNat 8 (2 <<< 6 ||| (r % 8) <<< 3 ||| base % 8)] ++
        le32 (BitVec.ofInt 32 off)).getD (3 + j) 0) = BitVec.ofInt 32 off := by
      intro o; simp only [leBytes, le32]; simp; bv_decide
    rw [e3] at F3
    refine stepS_cycle (not_atSyscall_of hrip (by simpa using (F 0 (by omega)).1) hx0)
      (fun orc => cycle_load_r64_d32 f _ orc hcfg hrip htx _ hx _ hbm (mt hb4'.1 hb4) (BitVec.ofInt 32 off) w
        (by rw [hm, sext32_ofInt off ho1 ho2, ha]; exact hca)) ?_
    rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨μ, ?_, rfl, h1, by simpa [jpc_add, le32] using h2, by rw [h3, hrr], h4, h5, h6, h7, h8, h9⟩
    rw [h10, hm, sext32_ofInt off ho1 ho2, ha]; simp only [jpc_one, jpc_2, jpc_3]
    exact serves_cons_ifetch (by simpa using (F 0 (by omega)).1) (by simpa using (F 0 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 1 (by omega)).1) (by simpa using (F 1 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 2 (by omega)).1) (by simpa using (F 2 (by omega)).2) <|
      serves_cons_ifetch F3.1 F3.2 <|
      serves_cons_data hld hrd rfl

/-- The registers after a store, continuing at `pc'`. -/
def jstPost (f f' : Regs) (pc' : Addr) : Prop :=
  Cfg f' ∧ f' .RIP = pc' ∧ f' .GPR = f .GPR ∧ f' .ZF = f .ZF ∧ f' .SF = f .SF ∧
    f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧ f' .ZMM = f .ZMM

/-- **An emitted `STORE base, off, r`** (`mov [base + off], r`), as a cycle obligation. -/
theorem jstore_stepS {μ : Mem} {os : OS} {B : Addr} {C : List Byte} {n r base : Nat} {off : Int}
    {f : Regs} {a : Addr} {p : Perm} {w : BitVec 64}
    (hr : r < 16) (hb : base < 16) (hb4 : base % 8 ≠ 4) (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31)
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n (stB base off r))
    (hcfg : Cfg f) (hrip : f .RIP = jpc B n) (ha : (f .GPR)[base]! + BitVec.ofInt 64 off = a)
    (hpr : p.r = true) (hpw : p.w = true) (hd : Sep.Holds μ a p (bytesOf 8 w)) (hfd : a.toNat + 8 < 2 ^ 64)
    (hua : UserAddr a) :
    StepS f μ os fun f' μ' => Writes a 8 μ μ' ∧ Sep.Holds μ' a p (bytesOf 8 (f .GPR)[r]!) ∧
      jstPost f f' (jpc B (n + (stB base off r).length)) := by
  have hst := hd.store (n := 8) (by simp) (by decide) (f .GPR)[r]!
  rw [bytesOf_qword] at hd
  have hwr : μ.writable a 8 := by
    simpa using hd.writable (by simpa [Sep.qword] using hfd) hpw (n := 8) (off := 0) (by simp [Sep.qword])
  have hrd : μ.readable a 8 := by
    simpa using hd.readable (by simpa [Sep.qword] using hfd) hpr (n := 8) (off := 0) (by simp [Sep.qword])
  have hca : Canonical a := hua.canonical
  simp only [stB] at hs ⊢
  rw [emitB_mem 0x89 r base off hr hb (by decide) hb4] at hs ⊢
  have F := fun k (hk : k < 3) => jseg_fetch1 hc hfit hs (k := k) (by simp; omega)
  have htx : TextPC (jpc B n) := jpc_textPC hfit (by have := hs.le; simp at this; omega)
  rcases modOf_cases base off with ⟨h0, rfl, h5⟩ | ⟨h1, o1, o2⟩ | h2
  · obtain ⟨hx, hm, hrr, hbm, hb4', hb5', hx0, -, -⟩ :=
      rexW_modrm_facts ⟨r, hr⟩ ⟨base, hb⟩ ⟨0, by decide⟩
    simp only [h0] at hbm hb4' hb5' hm hrr F ⊢
    refine stepS_cycle (not_atSyscall_of hrip (by simpa using (F 0 (by omega)).1) hx0)
      (fun orc => cycle_store_r64_m0 f _ orc hcfg hrip htx _ hx _ hbm (mt hb4'.1 hb4) (mt hb5'.1 h5)
        (by rw [hm]; simpa [← ha] using hca)) ?_
    rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨_, ?_, writes_store _, by rw [hrr] at h10; exact hst, h1, by simpa [jpc_add] using h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [h10, hm, hrr]; simp only [jpc_one, jpc_2]
    have ha' : (f .GPR)[base]! = a := by simpa using ha
    exact serves_cons_ifetch (by simpa using (F 0 (by omega)).1) (by simpa using (F 0 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 1 (by omega)).1) (by simpa using (F 1 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 2 (by omega)).1) (by simpa using (F 2 (by omega)).2) <|
      serves_cons_write (by rwa [ha']) (by rwa [ha']) (by rw [ha']; rfl)
  · obtain ⟨hx, hm, hrr, hbm, hb4', -, hx0, -, -⟩ :=
      rexW_modrm_facts ⟨r, hr⟩ ⟨base, hb⟩ ⟨1, by decide⟩
    simp only [h1] at hbm hb4' hm hrr hs F ⊢
    have F3 := jseg_fetch1 hc hfit hs (k := 3) (by simp)
    refine stepS_cycle (not_atSyscall_of hrip (by simpa using (F 0 (by omega)).1) hx0)
      (fun orc => cycle_store_r64_d8 f _ orc hcfg hrip htx _ hx _ hbm (mt hb4'.1 hb4) (BitVec.ofInt 8 off)
        (by rw [hm, sext8_ofInt off o1 o2, ha]; exact hca)) ?_
    rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨_, ?_, writes_store _, by rw [hrr] at h10; exact hst, h1, by simpa [jpc_add] using h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [h10, hm, hrr, sext8_ofInt off o1 o2, ha]; simp only [jpc_one, jpc_2, jpc_3]
    exact serves_cons_ifetch (by simpa using (F 0 (by omega)).1) (by simpa using (F 0 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 1 (by omega)).1) (by simpa using (F 1 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 2 (by omega)).1) (by simpa using (F 2 (by omega)).2) <|
      serves_cons_ifetch (by simpa using F3.1) (by simpa using F3.2) <|
      serves_cons_write hrd hwr rfl
  · obtain ⟨hx, hm, hrr, hbm, hb4', -, hx0, -, -⟩ :=
      rexW_modrm_facts ⟨r, hr⟩ ⟨base, hb⟩ ⟨2, by decide⟩
    simp only [h2, show ((2 : Nat) = 1) = False by decide, if_false, if_true, List.append_nil]
      at hbm hb4' hm hrr hs F ⊢
    have F3 := jseg_fetch hc hfit hs (k := 3) (m := 4) (by simp [le32])
    have e3 : ∀ o : BitVec 8, (leBytes 4 fun j => ([BitVec.ofNat 8 (rexOf 1 r base), o,
        BitVec.ofNat 8 (2 <<< 6 ||| (r % 8) <<< 3 ||| base % 8)] ++
        le32 (BitVec.ofInt 32 off)).getD (3 + j) 0) = BitVec.ofInt 32 off := by
      intro o; simp only [leBytes, le32]; simp; bv_decide
    rw [e3] at F3
    refine stepS_cycle (not_atSyscall_of hrip (by simpa using (F 0 (by omega)).1) hx0)
      (fun orc => cycle_store_r64_d32 f _ orc hcfg hrip htx _ hx _ hbm (mt hb4'.1 hb4) (BitVec.ofInt 32 off)
        (by rw [hm, sext32_ofInt off ho1 ho2, ha]; exact hca)) ?_
    rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨_, ?_, writes_store _, hst, h1, by simpa [jpc_add, le32] using h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [h10, hm, hrr, sext32_ofInt off ho1 ho2, ha]; simp only [jpc_one, jpc_2, jpc_3]
    exact serves_cons_ifetch (by simpa using (F 0 (by omega)).1) (by simpa using (F 0 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 1 (by omega)).1) (by simpa using (F 1 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 2 (by omega)).1) (by simpa using (F 2 (by omega)).2) <|
      serves_cons_ifetch F3.1 F3.2 <|
      serves_cons_write hrd hwr rfl

variable [G : EngineGS]

/-- **An emitted `LOAD r, base, off`** in JIT code at `B`. -/
theorem wp_jload {E : CoPset} {B : Addr} {C : List Byte} {n r base : Nat} {off : Int} {f : Regs}
    {a : Addr} {dq : DFrac} {p : Perm} {w : BitVec 64} {Φ : Byte → IP}
    (hr : r < 16) (hb : base < 16) (hb4 : base % 8 ≠ 4) (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31)
    (hs : JSeg C n (ldB r base off)) (hfit : x86JitFits B C.length) (hcfg : Cfg f)
    (hrip : f .RIP = jpc B n) (ha : (f .GPR)[base]! + BitVec.ofInt 64 off = a) (hpr : p.r = true) :
    ⊢ codeAt B C -∗ ptsN a dq p 8 w -∗
      ▷ (ptsN a dq p 8 w -∗ ∀ f', ⌜jldPost f f' (jpc B (n + (ldB r base off).length)) r w⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [ptsN_eq_bytes]
  exact wp_step_r fun μ os hc hd hfd hud =>
    jload_stepS hr hb hb4 ho1 ho2 hc hfit hs hcfg hrip ha hpr hd (by simpa using hfd)
      (by simpa using hud 0 (by simp))

/-- **An emitted `STORE base, off, r`** in JIT code at `B`. -/
theorem wp_jstore {E : CoPset} {B : Addr} {C : List Byte} {n r base : Nat} {off : Int} {f : Regs}
    {a : Addr} {p : Perm} {w : BitVec 64} {Φ : Byte → IP}
    (hr : r < 16) (hb : base < 16) (hb4 : base % 8 ≠ 4) (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31)
    (hs : JSeg C n (stB base off r)) (hfit : x86JitFits B C.length) (hcfg : Cfg f)
    (hrip : f .RIP = jpc B n) (ha : (f .GPR)[base]! + BitVec.ofInt 64 off = a) (hpr : p.r = true)
    (hpw : p.w = true) :
    ⊢ codeAt B C -∗ ptsN a (.own 1) p 8 w -∗
      ▷ (ptsN a (.own 1) p 8 (f .GPR)[r]! -∗ ∀ f', ⌜jstPost f f' (jpc B (n + (stB base off r).length))⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [ptsN_eq_bytes, ptsN_eq_bytes]
  exact wp_step_w _ _ (by simp) fun μ os hc hd hfd hud =>
    jstore_stepS hr hb hb4 ho1 ho2 hc hfit hs hcfg hrip ha hpr hpw hd (by simpa using hfd)
      (by simpa using hud 0 (by simp))

end SafeJIT.X86.Jit
