import SafeJIT.X86.Jit.XG.BinopIntBase

/-! `gen_binop_int`: the inlined `patch_here` loops of `MUL` (`0x410c04`), `DIV` (`0x410cee`) and
`MOD` (`0x410f00`): byte `i` of `edi` to `buf[a + i]` (`ecx = 8 i`, `rax = a + i`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The buffer after the first `i` bytes of the patch. -/
def xbiPB (bs : List Byte) (a : Nat) (v : BitVec 32) : Nat → List Byte
  | 0 => bs
  | i + 1 => (xbiPB bs a v i).set (a + i) (v.extractLsb' (8 * i) 8)

theorem xbiPB_length (bs : List Byte) (a : Nat) (v : BitVec 32) (i : Nat) :
    (xbiPB bs a v i).length = bs.length := by
  induction i with
  | zero => rfl
  | succ i ih => simp [xbiPB, ih]

/-- The heads of the three patch loops. -/
def xbiPH : List Addr := [0x410c04#64, 0x410cee#64, 0x410f00#64]

/-- The registers at the head of iteration `i` of the patch loop at `h` (after it: `h + 24`). -/
def xbiPL (h : Addr) (V : Vector (BitVec 64) 16) (v : BitVec 32) (a i : Nat) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = (if i < 4 then h else h + 24#64) ∧ (f .GPR)[1]! = BitVec.ofNat 64 (8 * i) ∧
    (f .GPR)[0]! = BitVec.ofNat 64 (a + i) ∧ gpr32 f 7 = v ∧ ∀ k ∈ [3, 4, 13], (f .GPR)[k]! = V[k]!

theorem xbi_pbyte (v : BitVec 32) (i : Nat) (hi : i < 4) :
    ((v >>> BitVec.ofNat 8 (8 * i)).setWidth 64).setWidth 8 = v.extractLsb' (8 * i) 8 := by
  obtain _ | _ | _ | _ | i := i
  all_goals first | omega | (apply BitVec.eq_of_getElem_eq; intro k hk; simp <;> omega)

set_option maxHeartbeats 32000000 in
/-- One iteration of a patch loop. -/
theorem xbi_pi {h : Addr} {f : Regs} {j b : Addr} {cap : Nat} {bs : List Byte} {V : Vector (BitVec 64) 16}
    {v : BitVec 32} {a i : Nat} {E : CoPset} {Φ : Byte → IP} (hh : h ∈ xbiPH)
    (hi : i < 4) (hn : a + i < bs.length) (hc : bs.length ≤ cap) (hL : xbiPL h V v a i f) (h3 : V[3]! = j) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ f', ⌜xbiPL h V v a (i + 1) f'⌝ -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        gbuf b cap (bs.set (a + i) (v.extractLsb' (8 * i) 8)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h1, h0, h7, hk⟩ := hL
  rw [if_pos hi] at hrip
  simp only [gpr32] at h7
  have h3' : (f .GPR)[3]! = j := by rw [hk 3 (by simp), h3]
  generalize hG : f .GPR = G0 at *
  iintro #Hc Hpb Bc K
  ihave ⟨%w, %⟨ha1, ha2, ha3⟩, Hb, Kb⟩ := gbuf_set (p := b) (a + i) 1 (by omega) (by omega) hc $$ Bc
  have hsh : (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * i)) &&& 31#8) = BitVec.ofNat 8 (8 * i) := by
    obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  have hx1 : gpr32 f 1 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hG, h1]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  simp only [xbiPH, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hh
  rcases hh with hh | hh | hh <;> (
  rw [hh] at hrip
  -- mov 0x8(%rbx),%rdx
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try mside
  -- mov %edi,%esi
  have hx7 : gpr32 f 7 = v := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  xstep Hc
  rw [hx7] at hgpr
  -- shr %cl,%esi
  have hx6 : gpr32 f 6 = v := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx6] at hgpr
  rw [h1, hsh] at hgpr
  -- add $0x8,%ecx
  have hx1b : gpr32 f 1 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h1]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hx1b] at hgpr
  -- mov %sil,(%rdx,%rax,1)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 (a + i)) w]
  xstep Hc with Hb writes (bytesOf 1 (v.extractLsb' (8 * i) 8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h0])
  all_goals try (exact xbi_pbyte v i hi)
  all_goals try pside
  all_goals try (rw [xbi_pbyte v i hi]; pside)
  -- add $0x1,%rax; cmp $0x20,%ecx; jne
  xstep Hc
  have hx1' : gpr32 f 1 = BitVec.ofNat 32 (8 * (i + 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hx1'] at hzf
  xstep Hc
  have hr' : f .RIP = if i + 1 < 4 then h else h + 24#64 := by
    rw [hrip, hh]; obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kb $$ Hb
  iapply K $$ %f %⟨hcfg, hr', ?_, ?_, ?_, ?_⟩ Hpb [Bc]
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  · simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  · intro k hk'
    rw [hgpr, ← hk k hk']
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk'
    rcases hk' with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  · rw [xg_set1 bs (a + i) hn]
    iexact Bc)

/-- A patch loop from iteration `i` (`k = 4 - i` left) to its exit. -/
theorem xbi_ploop {h : Addr} {j b : Addr} {cap : Nat} {bs : List Byte} {V : Vector (BitVec 64) 16}
    {v : BitVec 32} {a : Nat} {E : CoPset} {Φ : Byte → IP} (hh : h ∈ xbiPH)
    (hn : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) (h3 : V[3]! = j) :
    ∀ (k i : Nat) (f : Regs), i + k = 4 → xbiPL h V v a i f →
      ⊢ codeAt 0x410900#64 xbinCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xbiPB bs a v i) -∗
        (∀ f', ⌜xbiPL h V v a 4 f'⌝ -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xbiPB bs a v 4) -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i f hik hL
    obtain rfl : i = 4 := by omega
    iintro #Hc Hpb Bc K
    iapply K $$ %f %hL Hpb Bc
  | succ k ih =>
    intro i f hik hL
    iintro #Hc Hpb Bc K
    iapply xbi_pi (bs := xbiPB bs a v i) hh (by omega) (by rw [xbiPB_length]; omega)
      (by rw [xbiPB_length]; omega) hL h3 $$ Hc Hpb Bc
    iintro %f' %hL' Hpb Bc
    rw [show (xbiPB bs a v i).set (a + i) (v.extractLsb' (8 * i) 8) = xbiPB bs a v (i + 1) from rfl]
    iapply ih (i + 1) f' (by omega) hL' $$ Hc Hpb Bc K

/-- `xbiPB … 4` is `patchTo a` with `rel = v`. -/
theorem xbiPB_four (bs : List Byte) (a : Nat) (v : BitVec 32) :
    xbiPB bs a v 4 = (((bs.set a (v.extractLsb' 0 8)).set (a + 1) (v.extractLsb' 8 8)).set (a + 2)
      (v.extractLsb' 16 8)).set (a + 3) (v.extractLsb' 24 8) := rfl

/-- `xbi_cs` keeping the result `r` of the callee. -/
theorem xbi_csR {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {k : Nat} {s : Jit.JS}
    {m : Jit.JM α} {r : α → Regs → Prop} {a t c : Addr} (ha : (a, t) ∈ xbiCS) (hcfg : Cfg f)
    (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = c) (h8 : 8 ≤ c.toNat)
    (S : ∀ f', Cfg f' → f' .RIP = t → f' .GPR = (f .GPR).set! 4 (c - 8) → ⊢ XGSpec e Φ E k f' s m r) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (k + 1) c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = a + 5#64 ∧ (f' .GPR)[4]! = c ∧ (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          r (Jit.jexec m e.i s).1 f'⌝ -∗
        xgW e (k + 1) c (Jit.jexec m e.i s).2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  iapply (xbi_call (e := e) (Φ := Φ) (E := E) (k := k) (s := s) ha hcfg hrip h4) $$ Hc HW
  iintro %f1 %⟨hc1, hr1, hg1⟩ HW Hr
  ihave HS := S f1 hc1 hr1 hg1
  iapply (xgspec_call (ra := a + 5#64) (by rw [hg1]; simp (disch := decide) only [vector_set!_getElem!_self]) h8)
    $$ HS HP HW Hr
  iintro %f' %⟨⟨hc', hr', h4', hk'⟩, hres⟩ HW
  iapply K $$ %f' %⟨hc', hr', by rw [h4']; bv_omega, fun i hi => by
    rw [hk' i hi, hg1]
    have : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    simp (disch := omega) only [vector_set!_getElem!_ne], hres⟩ HW

theorem xbi_patchHere (nz : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.patchHere nz) i s).2 =
      { s with buf := xbiPB s.buf nz (Jit.relTo nz s.buf.length) 4 } := rfl

set_option maxHeartbeats 16000000 in
/-- A patch loop with `edi = relTo nz |buf|`, `rax = nz`, `ecx = 0`: `patchHere nz`. -/
theorem xbi_patch {h : Addr} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs}
    {s : Jit.JS} {c : Addr} {d : Int} {nz : Nat} (hh : h ∈ xbiPH)
    (hcfg : Cfg f) (hrip : f .RIP = h) (h4 : (f .GPR)[4]! = c) (hR : XbiR e d (f .GPR))
    (h1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * 0)) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 (nz + 0))
    (h7 : gpr32 f 7 = Jit.relTo nz s.buf.length) (hnz : nz + 4 ≤ s.buf.length) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ xgW e N c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = h + 24#64 ∧ (f' .GPR)[4]! = c ∧ XbiR e d (f' .GPR)⌝ -∗
        xgW e N c (Jit.jexec (Jit.patchHere nz) e.i s).2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW K
  ihave ⟨Hs, Hos, HB, Cl⟩ := xgW_buf0 $$ HW
  unfold xjBuf
  icases HB with ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩
  ihave ⟨%rest, %hr, Bo⟩ := (show gbuf b cap s.buf ⊢ iprop(∃ rest : List Byte,
    ⌜s.buf.length ≤ cap ∧ cap ≤ s.buf.length + rest.length⌝ ∗ oldBlk b (s.buf ++ rest)) by
      unfold gbuf; exact .rfl) $$ Bc
  ihave Bc : gbuf b cap s.buf $$ [Bo]
  · unfold gbuf; iexists rest; isplitr; · ipureintro; exact hr
    iexact Bo
  have hP := xbi_ploop (E := E) (Φ := Φ) (b := b) (v := Jit.relTo nz s.buf.length) hh hnz hr.1 hR.r3 4 0 f rfl
    ⟨hcfg, by rw [if_pos (by decide)]; exact hrip, h1, h0, h7, fun _ _ => rfl⟩
  rw [show xbiPB s.buf nz (Jit.relTo nz s.buf.length) 0 = s.buf from rfl] at hP
  iapply hP $$ Hc Hpb Bc
  iintro %f' %⟨hcfg', hrip', -, -, -, hk'⟩ Hpb Bc
  rw [xbi_patchHere]
  iapply K $$ %f' %⟨hcfg', by simpa using hrip', by rw [hk' 4 (by simp)]; exact h4,
    ⟨by rw [hk' 3 (by simp)]; exact hR.r3, by rw [hk' 13 (by simp)]; exact hR.r13⟩⟩ [Cl Hs Hos Hpb Hlen Hcap Bc]
  iapply Cl $$ %_ %(by rw [xbiPB_length]; exact Nat.le_refl _) Hs Hos
  iexists b, cap
  rw [xbiPB_length]
  isplitr
  · ipureintro; exact ⟨hc1, hc2⟩
  iframe Hpb Hlen Hcap Bc

end SafeJIT.X86.Sep
