/-
`to_string` (`src/runtime.c`), with `number_to_cstr` inlined.
-/
import JuicySteak.Prog.Value
import JuicySteak.Prog.Str
import JuicySteak.Prog.Snprintf
import JuicySteak.Prog.Strtol

namespace JuicySteak.Image
open JuicySteak.Proc Mem

def toStringAddr : Addr := 0x400084c8#64

theorem loadList_take {μ : Mem} : ∀ (n m : Nat) {a : Addr} {l : List Byte},
    μ.loadList a (n + m) = some l → μ.loadList a n = some (l.take n)
  | 0, _, _, _, _ => rfl
  | n + 1, m, a, l, h => by
    rw [Nat.succ_add] at h
    simp only [loadList] at h ⊢
    cases hc : μ a with
    | none => rw [hc] at h; cases h
    | some c =>
      cases hr : μ.loadList (a + 1) (n + m) with
      | none => rw [hc, hr] at h; cases h
      | some r =>
        rw [hc, hr] at h
        cases h
        rw [loadList_take n m hr]
        rfl

theorem cstring_loadList {μ : Mem} {a : Addr} {s : List Byte} (hs : μ.cstring a s) :
    μ.loadList a s.length = some s :=
  by have := loadList_take s.length 1 hs.2.1; simpa using this

set_option maxHeartbeats 4000000 in
/-- `to_string`'s out-of-memory exits: spill callee-saved registers, then
`fwrite("out of memory\n", 1, 14, stderr); exit(1)`. -/
theorem ts_oom (n : Nat) (pc : Addr) (y g : Nat → BitVec 64) (ν : Mem) (os : OS) (c e : Addr)
    (hx0 : y 0 = 0) (hgp : y 3 = gpAddr) (hW : World ν os c e) (hsp : SpOk 128 (y 2))
    (hup : (y 2).toNat + 256 ≤ stackTop.toNat) (hpc : pc = 0x40008be0#64 ∨ pc = 0x40008c28#64) :
    Wp n ⟨pc, y, g, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  rw [show stackTop.toNat = 0x44030ec0 from rfl] at hup
  suffices H : ∀ (y : Nat → BitVec 64) (ν : Mem), y 0 = 0 → y 3 = gpAddr → World ν os c e → SpOk 128 (y 2) →
      (y 2).toNat + 256 ≤ 0x44030ec0 → Wp n ⟨0x40008c04#64, y, g, ν, os⟩ by
    rcases hpc with rfl | rfl
    · wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
      mem_let ν1
      have hK1 : KeepPerm ν ν1 := by keep_perm
      have hF1 : Frame ν ν1 (InR (y 2) 256) := by stack_frame
      refine H _ ν1 hx0 hgp (hW.frame hF1 hK1 (fun a ha => ?_) rfl) hsp hup
      unfold EngineSafe; right; right; right; left; unfold InR at *
      rw [show stackLo = 0x40030ec0#64 from rfl]; bv_omega
    · wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
      mem_let ν1
      have hK1 : KeepPerm ν ν1 := by keep_perm
      have hF1 : Frame ν ν1 (InR (y 2) 256) := by stack_frame
      wp_step
      refine H _ ν1 hx0 hgp (hW.frame hF1 hK1 (fun a ha => ?_) rfl) hsp hup
      unfold EngineSafe; right; right; right; left; unfold InR at *
      rw [show stackLo = 0x40030ec0#64 from rfl]; bv_omega
  intro y ν hx0 hgp hW hsp hup
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  obtain ⟨po, pe, h1, h2, -⟩ := hW.std
  wp_step
  rotate_left
  · rw [hgp]; rw_pre hD'
  rw [hgp, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, h2, Option.getD_some]
  iterate 4 wp_step
  wps hD'
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (y 2) 256) := by stack_frame
  have hW1 : World ν1 os c e := hW.frame hF1 hK1 (fun a ha => by
    unfold EngineSafe; right; right; right; left; unfold InR at *
    rw [show stackLo = 0x40030ec0#64 from rfl]; bv_omega) rfl
  have h2' : ν1.load stderrAddr 8 = some pe := hF1.load h2 fun i hi h => by
    unfold InR stderrAddr at h; bv_omega
  wp_step
  obtain ⟨bs, hbl, hB⟩ := rodata_bytes hW1.text 0x4000eb58#64 14 (by decide) (by decide)
  have hB1 := hB.1; have hB2 := hB.2.1; rw [hbl] at hB1 hB2
  refine fwrite_std n _ g ν1 os c e (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW1
    (by reg_simp; exact hsp) (by reg_simp; exact .inr h2') 14 (by reg_simp; rfl)
    (by reg_simp; exact hB1) (by reg_simp; exact hB2) ?_
  intro x' μ' os' hc hW' _ _
  reg_simp; simp only [BitVec.reduceNot, BitVec.reduceAnd]
  wp_step; wp_step
  exact libc_exit_spec n _ g μ' os' (by simp [updX]; rw [hc 0 (by decide)]; simp [updX, hx0])
    (by simp [updX]; rw [hc 3 (by decide)]; simp [updX, hgp]) hW'.data hW'.text
    (by simp [updX]; rw [hc 2 (by decide)]; simp [updX]; exact hsp.mono (by omega)) hW'.std.streams

/-- What `to_string` may write: its stack, the allocator's state and free space, and the
engine's and libc's globals in `.bss` (`njoining`, `joining`, `errno`, the printf and
`strtod` scratch). -/
def TFoot (sp : Addr) (d : Nat) (c e : Addr) (a : Addr) : Prop :=
  AFoot sp d c e a ∨ InR 0x4001e2e0#64 0x30 a ∨ InR 0x4001e320#64 0x12ba0 a

theorem World.some_of_data {ν : Mem} {os : OS} {c e a : Addr} (hW : World ν os c e)
    (h1 : 0x40013000 ≤ a.toNat) (h2 : a.toNat < 0x44030ec0) : ∃ b, ν a = some b := by
  obtain ⟨b, hb, -⟩ := hW.data.2.1.2 (a.toNat - 0x40013000) (by unfold dataLen; omega)
  rw [show dataLo + BitVec.ofNat 64 (a.toNat - 0x40013000) = a by unfold dataLo; bv_omega] at hb
  exact ⟨b, hb⟩

/-- A byte unmapped after a `TFoot`-framed step was unmapped before, or allocator space. -/
theorem tfoot_none {μ ν : Mem} {os : OS} {c e sp a : Addr} {D : Nat} (hW : World ν os c e)
    (hF : Frame μ ν (TFoot sp D c e)) (hsp : SpOk D sp) (h : ν a = none) :
    μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  cases hm : μ a with
  | none => exact .inl rfl
  | some cl =>
    by_cases hS : TFoot sp D c e a
    · have hd : ∀ (_ : 0x40013000 ≤ a.toNat) (_ : a.toNat < 0x44030ec0), False := fun h1 h2 => by
        obtain ⟨b, hb⟩ := hW.some_of_data h1 h2; rw [h] at hb; cases hb
      rcases hS with (h1 | h1 | h1) | h1 | h1
      · unfold InR at h1; exact (hd (by bv_omega) (by bv_omega)).elim
      · unfold InR endAddr at h1; exact (hd (by bv_omega) (by bv_omega)).elim
      · exact .inr h1
      · unfold InR at h1; exact (hd (by bv_omega) (by bv_omega)).elim
      · unfold InR at h1; exact (hd (by bv_omega) (by bv_omega)).elim
    · rw [hF a cl hm hS] at h; cases h

/-- The continuation of `to_string`: a string object `cs` is returned. -/
def TsK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat) : Prop :=
  ∀ x' f' μ' os' c' e' G' cs, Clobbers x x' callerSaved → FKeep f f' → World μ' os' c' e' →
    HeapOk μ' c' e' G' → G.le G' → G'.ty (x' 10) = some (.str cs) → Frame μ μ' (TFoot (x 2) D c e) →
    (∀ i < e'.toNat - c'.toNat, μ (c' + BitVec.ofNat 64 i) = none ∨
      (c.toNat ≤ (c' + BitVec.ofNat 64 i).toNat ∧ (c' + BitVec.ofNat 64 i).toNat < e.toNat)) →
    os'.fs = os.fs → os'.fds = os.fds → Wp n ⟨x 1 &&& ~~~1#64, x', f', μ', os'⟩

set_option maxHeartbeats 4000000 in
/-- `to_string`'s common tail at `0x400086a0`: `return str_new(buf, strlen(buf))` (inlined). -/
theorem ts_tail (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS)
    (hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9, 18])) (hy2 : y 2 = x 2 - 256#64)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (hg : FKeep f g)
    (hra : ν.load (x 2 - 256#64 + 248#64) 8 = some (x 1)) (hs0 : ν.load (x 2 - 256#64 + 240#64) 8 = some (x 8))
    (hs1 : ν.load (x 2 - 256#64 + 232#64) 8 = some (x 9)) (hs2 : ν.load (x 2 - 256#64 + 224#64) 8 = some (x 18))
    (hW : World ν os1 c e) (hH : HeapOk ν c e G) (hF : Frame μ ν (TFoot (x 2) D c e))
    (hfs : os1.fs = os.fs) (hfds : os1.fds = os.fds)
    (cs : List Byte) (hs : ν.cstring (y 9) cs) (hcs : cs.length < 64)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨0x400086a0#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  have y0 : y 0 = 0 := by rw [hy 0 (by decide)]; exact hx0
  have y3 : y 3 = gpAddr := by rw [hy 3 (by decide)]; exact hgp
  wp_step; wp_step
  refine strlen_spec n _ g ν os1 (by reg_simp; exact y0) cs (by reg_simp; exact hs) (by
    reg_simp; rw [hy9]; unfold DataRange; right; bv_omega) ?_
  intro x1 hc1 hl1
  rw [clobbers_eq hc1 (by decide)]; simp only [List.foldl]
  pc_simp
  wp_step; wp_step; wp_step
  have hA0 := hW.alloc
  apply malloc_spec n _ g ν os1 (by reg_simp; exact y0) (by reg_simp; exact y3) hW.data hW.text
    (by unfold MallocSp; reg_simp; rw [hy2, show stackLo.toNat = 0x40030ec0 from rfl,
      show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega) c e hA0
  intro x2 ν2 c' e' hc hM
  have hsz : (x1 10 + 9#64).toNat = cs.length + 9 := by rw [hl1]; simp; omega
  reg_simp at hM; rw [hsz, hy2] at hM
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  pc_simp
  have hW2 : World ν2 os1 c' e' := hW.malloc (by
    unfold MallocSp; rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl]
    bv_omega) hM
  wp_step; wp_step
  by_cases hq : x2 10 = 0
  · rw [if_pos hq]
    exact ts_oom n _ _ g ν2 os1 c' e' (by reg_simp; exact y0) (by reg_simp; exact y3) hW2
      (by unfold SpOk; reg_simp; rw [hy2, show stackLo.toNat = 0x40030ec0 from rfl,
        show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega)
      (by reg_simp; rw [hy2, show stackTop.toNat = 0x44030ec0 from rfl]; bv_omega) (.inl rfl)
  rw [if_neg hq]
  have hB := hM.block.resolve_left hq
  have hBR := hB.rw
  have hBr := hB.range; have hBlo := hB.lo; have hBal := hB.al; have hBo := hB.out
  rw [show stackTop.toNat = 0x44030ec0 from rfl] at hBo
  unfold DataRange at hBr
  wps hBR; wps hBR; wp_step; wps hBR
  wp_step; wp_step; wp_step; wp_step
  mem_let ν3
  have hK23 : KeepPerm ν2 ν3 := by keep_perm
  have hF23 : Frame ν2 ν3 (InR (x2 10 - 16) (cs.length + 9 + 16)) := by stack_frame
  have hA : APost ν ν2 (x 2) 304 c e c' e' (cs.length + 9) (x2 10) :=
    APost.of_malloc (hsp.mono (by omega)) (by omega) (by bv_omega) (Frame.refl _ _)
      (fun a h => h) hW.alloc hM hq
  have hout := hW.alloc.out; have hle := hW.alloc.le
  rw [show stackTop.toNat = 0x44030ec0 from rfl] at hout
  have hF13 : Frame ν ν3 (fun a => mallocFoot (x 2 - 256#64) c e a ∨ InR (x2 10 - 16) (cs.length + 9 + 16) a) :=
    (hM.frame.mono fun _ h => .inl h).trans (hF23.mono fun _ h => .inr h)
  have hsrc : ∀ i < cs.length + 1, ¬ (mallocFoot (x 2 - 256#64) c e (y 9 + BitVec.ofNat 64 i) ∨
      InR (x2 10 - 16) (cs.length + 9 + 16) (y 9 + BitVec.ofNat 64 i)) := by
    intro i hi h; rw [hy9] at h; unfold mallocFoot InR endAddr at h; bv_omega
  have hs3 : ν3.loadList (y 9) cs.length = some cs :=
    hF13.loadList (cstring_loadList hs) fun i hi => hsrc i (by omega)
  have hr3 : ν3.readable (y 9) cs.length := can_sub (hF13.can hs.1 hsrc) 0 cs.length (by omega) |>.imp
    (by simp) (by simp)
  have hd3 : RW ν3 (x2 10 + 8#64) cs.length := (hBR.keep hK23).sub (by bv_omega) (by bv_omega)
  have hsr : DataRange (y 9) cs.length := by rw [hy9]; unfold DataRange; right; bv_omega
  refine memcpy_spec n _ g ν3 os1 (by reg_simp; exact y0) cs (by reg_simp; rw [hl1]; simp; omega)
    (by reg_simp; exact hs3) (by reg_simp; exact hsr) (by reg_simp; exact hr3) (by reg_simp; exact hd3) ?_ ?_
  · reg_simp
    refine disjoint_of_ne hd3.1 hsr fun i hi j hj heq => ?_
    have hin : InR (x2 10 - 16) (cs.length + 9 + 16) (y 9 + BitVec.ofNat 64 j) := by
      rw [← heq]; unfold InR; bv_omega
    exact hsrc j (by omega) (.inr hin)
  intro x3 hc3
  rw [clobbers_eq hc3 (by decide)]; simp only [List.foldl]
  pc_simp
  generalize hμ4 : ν3.storeList _ cs = μ4
  have hF34 : Frame ν3 μ4 (InR (x2 10 - 16) (cs.length + 9 + 16)) := by
    rw [← hμ4]; exact frame_storeList _ _ fun a h => by reg_simp at h; unfold InR; bv_omega
  have hK34 : KeepPerm ν3 μ4 := by rw [← hμ4]; exact keepPerm_storeList _ _ _
  have hF24 := hF23.trans hF34
  have hK24 := hK23.trans hK34
  have hW4 : World μ4 os1 c' e' := hW2.frame hF24 hK24 (fun a ha => hB.engineSafe ha) rfl
  have hD4 := hW4.data; unfold dataLo dataLen at hD4
  have hF14 : Frame ν μ4 (fun a => mallocFoot (x 2 - 256#64) c e a ∨ InR (x2 10 - 16) (cs.length + 9 + 16) a) :=
    (hM.frame.mono fun _ h => .inl h).trans (hF24.mono fun _ h => .inr h)
  have stk : ∀ (o : Nat) (v : BitVec 64), 224 ≤ o → o + 8 ≤ 256 → ν.load (x 2 - 256#64 + BitVec.ofNat 64 o) 8 = some v →
      μ4.load (x 2 - 256#64 + BitVec.ofNat 64 o) 8 = some v := fun o v ho ho' h =>
    hF14.load h fun i hi h' => by unfold mallocFoot InR endAddr at h'; bv_omega
  have l1 := stk 248 (x 1) (by omega) (by omega) hra
  have l8 := stk 240 (x 8) (by omega) (by omega) hs0
  have l9 := stk 232 (x 9) (by omega) (by omega) hs1
  have l18 := stk 224 (x 18) (by omega) (by omega) hs2
  rw [← hy2] at l1 l8 l9 l18
  wps hD4; wp_step; wps hD4; wps hD4; wps hD4; wp_step; wp_step
  rw [l1, l8, l9, l18]; simp only [Option.getD_some]
  reg_simp at hμ4
  have hp : x2 10 - 16#64 + 16#64 = x2 10 := by bv_omega
  obtain ⟨hH2, hle1, hown⟩ := hH.alloc (hsp.mono (by omega)) hA (x2 10)
  have hty : (G.claim (x2 10 - 16#64) (cs.length + 9 + 16) (x2 10)).ty (x2 10) = none :=
    hH.ty_fresh (hA.block.fresh' (by unfold InR; bv_omega))
  have hH4 := hH2.write hF24 hK24 (fun a ha => .inl (by
    have := hown (a.toNat - (x2 10 - 16#64).toNat) (by unfold InR at ha; bv_omega)
    rwa [show x2 10 - 16#64 + BitVec.ofNat 64 (a.toNat - (x2 10 - 16#64).toNat) = a by
      unfold InR at ha; bv_omega] at this)) hty
  have hF34' : Frame ν3 μ4 (InR (x2 10 + 8#64) cs.length) := by
    rw [← hμ4]; exact frame_storeList _ _ fun a h => by unfold InR; bv_omega
  have hrange : DataRange (x2 10) (cs.length + 9) := by
    unfold DataRange; rcases hBr with h | h
    · left; bv_omega
    · right; bv_omega
  have hStr : StrAt μ4 (G.claim (x2 10 - 16#64) (cs.length + 9 + 16) (x2 10)) (x2 10) cs := by
    refine ⟨hBal, by unfold maxStrLen; omega, hrange, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · have := hown (16 + i) (by omega)
      rwa [show x2 10 - 16#64 + BitVec.ofNat 64 (16 + i) = x2 10 + BitVec.ofNat 64 i by bv_omega] at this
    · exact hF34'.load (by simp only [ν3]; mem_simp hBR; rfl) fun i hi h => by unfold InR at h; bv_omega
    · exact hF34'.load (by simp only [ν3]; mem_simp hBR; exact congrArg some (by
        apply BitVec.eq_of_toNat_eq; rw [hl1]; simp [BitVec.extractLsb'_toNat]))
        fun i hi h => by unfold InR at h; bv_omega
    · rw [← hμ4]; exact loadList_storeList hd3.2.1 (by omega)
    · exact hF34'.load (by simp only [ν3]; mem_simp hBR; rfl) fun i hi h => by unfold InR at h; bv_omega
  have hH5 := hH4.mono_ty (k := .str cs) hty hStr
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  refine k _ g μ4 os1 c' e' _ cs ?_ hg hW4 hH5 (hle1.trans (Ghost.le_setTy _ hty)) ?_
    (hF.trans ((hA.frame_block hF24).mono fun a h => .inl ?_)) (fun i hi => ?_) hfs hfds
  · intro j hj
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    by_cases a2 : j = 2
    · subst a2; reg_simp; rw [hy2]; bv_omega
    by_cases a8 : j = 8
    · subst a8; reg_simp
    by_cases a9 : j = 9
    · subst a9; reg_simp
    by_cases a18 : j = 18
    · subst a18; reg_simp
    by_cases a1 : j = 1
    · subst a1; reg_simp
    simp [updX, a1, a2, a8, a9, a18, hj]
    exact hy j (by simp [callerSaved]; omega)
  · reg_simp; exact Ghost.setTy_self _ _ _
  · unfold AFoot at h ⊢
    rcases h with h | h | h
    · left; unfold InR at *; bv_omega
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rcases hA.shrink i hi with h | h
    · exact tfoot_none hW hF hsp h
    · exact .inr h

end JuicySteak.Image
