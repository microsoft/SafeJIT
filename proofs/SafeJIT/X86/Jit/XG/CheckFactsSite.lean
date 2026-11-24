import SafeJIT.X86.Jit.XG.CheckFactsLoop

/-! `check_facts` (`src/x86_64/jit.c`): the four `put8` sites after an `emit` (the `cmp` against
the capacity, the grow path, and the reload of the buffer), and the final `put8` + `deopt_if`
of the boolean and array checks. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds deopt_if_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

/-- The `put8` sites: the `cmp` at `C`, the grow path's store of the capacity at `M` (return
address `R` of its `xrealloc`), and the fast path at `T`. -/
def xcfSite (C M R T : Addr) : Prop :=
  (C = 0x40e8cf#64 ∧ M = 0x40e9d9#64 ∧ R = 0x40e9e5#64 ∧ T = 0x40e8dc#64) ∨
  (C = 0x40e90d#64 ∧ M = 0x40ea29#64 ∧ R = 0x40ea35#64 ∧ T = 0x40e91a#64) ∨
  (C = 0x40e96b#64 ∧ M = 0x40ea01#64 ∧ R = 0x40ea0d#64 ∧ T = 0x40e978#64) ∨
  (C = 0x40e861#64 ∧ M = 0x40e9a1#64 ∧ R = 0x40e9ad#64 ∧ T = 0x40e86e#64)

/-- The continuation at the fast path `T` of a `put8` (`rax` the buffer, `rdx` its length). -/
abbrev xcfSK (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (sp : Addr) (G0 : Vector (BitVec 64) 16)
    (T : Addr) (s : Jit.JS) : IP :=
  iprop(∀ f' b cap, ⌜Cfg f' ∧ f' .RIP = T ∧ (f' .GPR)[4]! = sp - 72 ∧
      (∀ i ∈ calleeSaved, (f' .GPR)[i]! = G0[i]!) ∧ (f' .GPR)[0]! = b ∧
      (f' .GPR)[2]! = BitVec.ofNat 64 s.buf.length ∧ s.buf.length < cap ∧
      cap ≤ max 4096 (2 * s.buf.length)⌝ -∗
    slots (sp - 224) 19 -∗ xjOs e.os -∗ ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
    ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
    ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 64000000 in
/-- The grow path of a `put8` site from `M` (`edx = esi = nc` the new capacity). -/
theorem xcf_sg {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {f : Regs} {s : Jit.JS}
    {G0 : Vector (BitVec 64) 16} {sp : Addr} {b : Addr} {nc : Nat} {wc : BitVec 32} {C M R T : Addr}
    (hM : xcfSite C M R T) (hcfg : Cfg f) (hrip : f .RIP = M) (h4 : (f .GPR)[4]! = sp - 72)
    (h3 : (f .GPR)[3]! = e.j) (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 230 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ slots (sp - 224) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xcfSK e Φ E sp G0 T s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := sp - 80) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (e.j + 8#64) b, show sp - 80 = sp - 72 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 72 - 8) w1]
  have hcs' := hcs
  generalize hG : f .GPR = G1 at *
  rcases hM with ⟨-, rfl, hR, rfl⟩ | ⟨-, rfl, hR, rfl⟩ | ⟨-, rfl, hR, rfl⟩ | ⟨-, rfl, hR, rfl⟩
  all_goals
    -- mov %edx,0x14(%rbx)
    xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
    all_goals try (rw [h3])
    all_goals try (rw [hx2])
    all_goals try pside
    -- mov 0x8(%rbx),%rdi
    xstep Hc with Hpb (v := b)
    all_goals try (rw [h3])
    all_goals try mside
    have e1 := hgpr
    generalize hG1 : f .GPR = G2 at *
    -- call xrealloc
    xstep Hc with H0 writes (bytesOf 8 R)
    all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [h4])
    all_goals try (subst hR; mside)
    rw [bytesOf_qword R]
    have h4c : (f .GPR)[4]! = sp - 72 - 8 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    have h7c : (f .GPR)[7]! = b := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
    have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G1[i]! := fun i hi => by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne])
    have M := xg8_xrealloc (ra := R) (os := e.os) (E := E) (Φ := Φ) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
      (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
    rw [h4c, h7c, show sp - 72 - 8 - 144 = sp - 224 by bv_omega] at M
    iapply M $$ HR HΦ Hs Hos Bc H0
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
    subst hR
    ihave H0 := xeb_slot $$ H0
    ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
    clear hgpr e1 hcfg hrip
    generalize hG2 : f2 .GPR = G3 at *
    have h32 : G3[3]! = e.j := by rw [hk2 3 (by decide), hk1 3 (by decide), h3]
    -- movslq 0x10(%rbx),%rdx
    rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
    xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
    all_goals try (rw [h32])
    all_goals try pside
    -- mov %rax,0x8(%rbx)
    obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G3[0]! := ⟨_, rfl⟩
    xstep Hc with Hpb writes (bytesOf 8 b2)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    all_goals try (rw [h32])
    all_goals try (subst hb2; mside)
    -- jmp T
    xstep Hc
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave Hcap := ptsN_of_bytes $$ Hcap
    ihave Hlen := ptsN_of_bytes $$ Hlen
    subst hb2
    iapply K $$ %f2 %(G3[0]!) %nc %⟨hcfg, hrip,
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          rw [h42]; bv_omega),
      (fun i hi => by
        rw [← hcs' i hi, ← hk1 i hi, ← hk2 i hi, hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]),
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]),
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          exact cs_sext_ofNat (by omega)), hlt, hcap⟩ Hs Hos Hpb Hlen Hcap Bc

set_option maxHeartbeats 64000000 in
/-- A `put8` site from the `cmp` at `C` (`rdx` the length): the fast path, or the grow path. -/
theorem xcf_site {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {G0 : Vector (BitVec 64) 16} {sp : Addr} {C M R T : Addr}
    (hC : xcfSite C M R T) (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = C) (h4 : (f .GPR)[4]! = sp - 72)
    (h3 : (f .GPR)[3]! = e.j) (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length) (hl : s.buf.length + 230 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗
      (vsb_xgaCl e n sp s -∗ xcfSK e Φ E sp G0 T s) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := n - 9) (by omega) $$ HW
  rw [show sp - 72 - 152 = sp - 224 by bv_omega]
  ihave K := K $$ Cl
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  have hcs' := hcs
  generalize hG : f .GPR = G1 at *
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hG, h2]; apply BitVec.eq_of_toNat_eq; simp
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  have hC0 := hC
  rcases hC with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    -- cmp 0x14(%rbx),%edx
    xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
    all_goals try (first | rw [h3] | (xreg; rw [h3]))
    all_goals try pside
    rw [hx2] at hzf
    -- je
    xstep Hc
    have hk4 : (f .GPR)[4]! = sp - 72 := by rw [hgpr]; exact h4
    have hk3 : (f .GPR)[3]! = e.j := by rw [hgpr]; exact h3
    have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by rw [hgpr]; exact h2
    have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by rw [hgpr]; exact hcs
    clear hgpr
    ihave Hcap := ptsN_of_bytes $$ Hcap
    by_cases hc : s.buf.length = cap
    · subst hc
      rw [if_pos (by simp)] at hrip
      have hx : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
        simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- test %edx,%edx; je
      xstep Hc
      rw [hx] at hzf
      xstep Hc
      by_cases hz : s.buf.length = 0
      · rw [if_pos (by rw [hz]; decide)] at hrip
        -- mov $0x1000,%esi; mov $0x1000,%edx; jmp M
        xstep Hc
        xstep Hc
        xstep Hc
        iapply xcf_sg (G0 := G0) (sp := sp) (b := b) (nc := 4096) (s := s)
          hC0
          hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3)
          (by intro i hi; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (xreg; exact hkc _ (by decide)))
          (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) (by omega) (by omega) (by omega)
          $$ Hc HP Hs Hos Hpb Hlen Hcap Bc K
      · rw [if_neg (by
          have : BitVec.ofNat 32 s.buf.length ≠ 0 := by
            intro h; have := congrArg BitVec.toNat h; simp at this; omega
          have h' : (BitVec.ofNat 32 s.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
          rw [h']; decide)] at hrip
        have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
          simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
        -- add %edx,%edx; movslq %edx,%rsi
        xstep Hc
        rw [hx2] at hgpr
        have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
          simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
          apply BitVec.eq_of_toNat_eq; simp <;> omega
        xstep Hc
        rw [hy] at hgpr
        iapply xcf_sg (G0 := G0) (sp := sp) (b := b) (nc := 2 * s.buf.length) (s := s)
          hC0
          hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3)
          (by intro i hi; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (xreg; exact hkc _ (by decide)))
          (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
          (by xreg; exact cs_sext_ofNat (by omega)) (by omega) (by omega) (by omega)
          $$ Hc HP Hs Hos Hpb Hlen Hcap Bc K
    · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; apply hc
        have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
      rw [if_neg (by rw [hne2]; decide)] at hrip
      -- mov 0x8(%rbx),%rax
      rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
      xstep Hc with Hpb (v := b)
      all_goals try (rw [hk3])
      all_goals try mside
      ihave Hpb := ptsN_of_bytes $$ Hpb
      iapply K $$ %f %b %cap %⟨hcfg, hrip, (by xreg; exact hk4),
        (by intro i hi; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (xreg; exact hkc _ (by decide))),
        (by xreg), (by xreg; exact hk2), (by omega), hc1⟩ Hs Hos Hpb Hlen Hcap Bc

/-- The final `put8` + `deopt_if` of the boolean (`c = 2`, `cc = 3`) and array (`c = 1`, `cc = 5`)
checks. -/
def xcfDt (A R : Addr) (c : Byte) (cc : Nat) : Prop :=
  (A = 0x40e978#64 ∧ R = 0x40e98f#64 ∧ c = 1#8 ∧ cc = 5) ∨
  (A = 0x40e86e#64 ∧ R = 0x40e885#64 ∧ c = 2#8 ∧ cc = 3)

set_option maxHeartbeats 64000000 in
/-- From `A` (`rax` the buffer, `rdx` its length): `put8 c; deopt_if cc`, then the join `0x40e786`. -/
theorem xcf_dt {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp b : Addr} {cap : Nat} {fv : BitVec 64} {l t : Nat} {A R : Addr} {c : Byte} {cc : Nat}
    (hA : xcfDt A R c cc) (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = A) (h4 : (f .GPR)[4]! = sp - 72)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[14]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length) (hlt : s.buf.length < cap)
    (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 160 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ slots (sp - 224) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      vsb_xgaCl e n sp s -∗ slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40e786#64)
        (Jit.jexec (Jit.deoptIf (some cc)) e.i { s with buf := s.buf ++ [c] }).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl Sc K
  have hms := e.hms
  generalize hG : f .GPR = G0 at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rcases hA with ⟨rfl, hR, hcv, hcc⟩ | ⟨rfl, hR, hcv, hcc⟩
  all_goals
    -- lea 0x1(%rdx),%ecx; mov $cc,%esi; mov %rbx,%rdi
    xstep Hc
    xstep Hc
    xstep Hc
    obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
    have hl : gpr32 f 1 = l1 := by
      rw [hl1]; simp only [gpr32, hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    -- mov %ecx,0x10(%rbx)
    rw [ptsN_eq_bytes 4 (e.j + 16#64) _]
    xstep Hc with Hlen writes (bytesOf 4 l1)
    all_goals try (first | rw [h3] | (xreg; rw [h3]))
    all_goals try (rw [hl])
    all_goals try pside
    -- movb $c,(%rax,%rdx)
    rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
    xstep Hc with Hb writes (bytesOf 1 c)
    all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
    all_goals try (subst hcv; pside)
    ihave Hlen := ptsN_of_bytes $$ Hlen
    ihave Hb := ptsN_of_bytes $$ Hb
    ihave Bc := Kc $$ Hb
    rw [← xg8_byte]
    subst hl1
    ihave Hbuf := xg8_close_buf (j := e.j) (b := b) (bs := s.buf ++ [c]) (cap := cap)
      (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
    · rw [List.length_append, List.length_singleton]; iexact Hlen
    ihave HW := Cl $$ %(s.buf ++ [c]) %(by simp) Hs Hos Hbuf
    -- call deopt_if
    rw [show n - 9 = n - 10 + 1 by omega]
    ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 72 - 8) w0]
    xstep Hc with Q0 writes (bytesOf 8 R)
    all_goals try (first | rw [h4] | (xreg; rw [h4]))
    all_goals try (subst hR; mside)
    rw [bytesOf_qword R]
    have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [h4]
    have hce : XGC e f &deopt_if#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
    ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f)
      (s := { s with buf := s.buf ++ [c] }) (cc := some cc) hce (by omega) (by subst hcc; xreg; rfl)
      (by intro c' hc'; simp only [Option.some.injEq] at hc'; omega) (by simp; omega)
    iapply (xgspec_call (ra := R) h4d (by bv_omega)) $$ HS HP HW Q0
    iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
    have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h3
    have g12 : (f2 .GPR)[12]! = fv := by rw [hk2 12 (by decide)]; xreg; exact h12
    have g13 : (f2 .GPR)[14]! = BitVec.ofNat 64 l := by rw [hk2 14 (by decide)]; xreg; exact h13
    have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 t := by rw [hk2 5 (by decide)]; xreg; exact h5
    replace h42 : (f2 .GPR)[4]! = sp - 72 := by rw [h42]; bv_omega
    clear hgpr hk2 hcfg hrip hce h4d
    subst hR
    rw [show n - 10 + 1 = n - 9 by omega]
    generalize hG2 : f2 .GPR = G2 at *
    -- jmp 0x40e786
    xstep Hc
    iapply K $$ %f2 %⟨hcfg, hrip, (by rw [hgpr]; exact h42), (by rw [hgpr]; exact g3),
      (by rw [hgpr]; exact g12), (by rw [hgpr]; exact g13), (by rw [hgpr]; exact g5)⟩ HW Sc

end SafeJIT.X86.Sep
