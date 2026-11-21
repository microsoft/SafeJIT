import SafeJITX86.Jit.XG.GetLocalA

/-! `gen_get_local` (`src/x86_64/jit.c`), part B: the ModRM byte of the `STORE` (`5b`, `disp8`, or `9b`,
`disp32`) at site C and the shared grow path `G` at `0x40dbca`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The continuation after a site, for any `r13`. -/
abbrev xglKA (E : CoPset) (Φ : Byte → IP) (e : XGEnv) (n : Nat) (Gr : Vector (BitVec 64) 16) (sp : Addr)
    (D : Nat) (r12v : BitVec 64) (rip : BitVec 64) (s : Jit.JS) : IP :=
  iprop(∀ f' m, ⌜Cfg f' ∧ f' .RIP = rip ∧ xglV e Gr sp D r12v m (f' .GPR)⌝ -∗ xgW e (n - 7) (sp - 56) s -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The shared grow path from `0x40dbd3` (`eax = esi = nc` the new capacity, `rdi` the buffer,
`r14b = v`, `r13 = fl` the site): `xrealloc`, `buf[len++] = v`, and back to the site `fl`. -/
theorem xgl_gm {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v : BitVec 64} {b : Addr} {nc fl : Nat}
    {v : Byte} {wc : BitVec 32} {rip' : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dbd3#64) (hV : xglV e Gr sp D r12v (BitVec.ofNat 64 fl) (f .GPR))
    (hx0 : gpr32 f 0 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc) (h7 : (f .GPR)[7]! = b)
    (h14 : (f .GPR)[15]!.setWidth 8 = v) (hfl : fl = 1 ∨ fl = 2)
    (hr : rip' = if fl = 1 then 0x40db22#64 else 0x40dad5#64)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ gP e Φ -∗ slots (sp - 208) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xglCl e n sp s -∗ xglKA E Φ e n Gr sp D r12v rip' (xglP s v) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h4 := hV.1
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := sp - 64) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, show sp - 64 = sp - 56 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 56 - 8) w1]
  -- mov %eax,0x14(%rbx)
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx0])
  all_goals try pside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  -- call xrealloc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40dbdb#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [h4] | rw [e1, h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 56 - 8 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := w7_xrealloc (os := e.os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
    (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 56 - 8 - 144 = sp - 208 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hV2 : xglV e Gr sp D r12v (BitVec.ofNat 64 fl) G2 := by
    obtain ⟨v4, v3, v5, v12, v13, v15⟩ := hV
    refine ⟨by rw [h42]; bv_omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hk2 3 (by decide), hk1 3 (by decide)]; assumption)
      | (rw [hk2 5 (by decide), hk1 5 (by decide)]; assumption)
      | (rw [hk2 13 (by decide), hk1 13 (by decide)]; assumption)
      | (rw [hk2 14 (by decide), hk1 14 (by decide)]; assumption)
      | (rw [hk2 12 (by decide), hk1 12 (by decide)]; assumption)
  have h142 : G2[15]!.setWidth 8 = v := by rw [hk2 15 (by decide), hk1 15 (by decide)]; exact h14
  clear hV
  have h32 : G2[3]! = e.j := hV2.2.1
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := G2[0]!) 1 (by omega) (by omega) $$ Bc
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h32])
  all_goals try pside
  -- mov %rax,0x8(%rbx)
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb writes (bytesOf 8 G2[0]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try mside
  -- lea 0x1(%rdx),%ecx
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f2 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov %ecx,0x10(%rbx)
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h32] | (xreg; rw [h32]))
  all_goals try (rw [hl])
  all_goals try pside
  -- mov %r14b,(%rax,%rdx)
  have h2 : (f2 .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by xreg; exact cs_sext_ofNat (by omega)
  have h0 : (f2 .GPR)[0]! = G2[0]! := by xreg
  have h14' : (f2 .GPR)[15]!.setWidth 8 = v := by xreg; exact h142
  rw [ptsN_eq_bytes 1 (G2[0]! + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 v)
  all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
  all_goals try (first | rw [h14'] | rw [h142])
  all_goals try (rw [cs_sext_ofNat (by omega)])
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← w7_byte]
  subst hl1
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hbuf := w7_close_buf (j := e.j) (b := G2[0]!) (bs := s.buf ++ [v]) (cap := nc)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [List.length_append, List.length_singleton]; iexact Hlen
  ihave HW := Cl $$ %_ %(by simp) Hs Hos Hbuf
  have hV3 : xglV e Gr sp D r12v (BitVec.ofNat 64 fl) (f2 .GPR) := by xglv
  have e13 : gpr32 f2 14 = BitVec.ofNat 32 fl := by
    unfold gpr32; rw [hV3.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  have e13f : ∀ g : Regs, g .GPR = G3 → gpr32 g 14 = BitVec.ofNat 32 fl := by
    intro g hg; rw [← e13]; unfold gpr32; rw [hg, hG3]
  -- cmp $0x1,%r13d; je
  xstep Hc
  rw [e13] at hzf
  xstep Hc
  rcases hfl with rfl | rfl
  · rw [if_pos (by decide)] at hrip
    iapply K $$ %f2 %(BitVec.ofNat 64 1) %⟨hcfg, by rw [hrip, hr]; rfl, by rw [hgpr]; exact hV3⟩ HW
  · rw [if_neg (by decide)] at hrip
    xstep Hc
    rw [e13f _ (by assumption)] at hzf
    xstep Hc
    rw [if_neg (by decide)] at hrip
    xstep Hc
    iapply K $$ %f2 %(BitVec.ofNat 64 2) %⟨hcfg, by rw [hrip, hr]; rfl, by rw [hgpr]; exact hV3⟩ HW

set_option maxHeartbeats 16000000 in
/-- The shared grow path `G` from `0x40dbca` (`eax` the full capacity `= len`). -/
theorem xgl_g {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v : BitVec 64} {b : Addr} {fl : Nat}
    {v : Byte} {rip' : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dbca#64) (hV : xglV e Gr sp D r12v (BitVec.ofNat 64 fl) (f .GPR))
    (hx0 : gpr32 f 0 = BitVec.ofNat 32 s.buf.length) (h7 : (f .GPR)[7]! = b)
    (h14 : (f .GPR)[15]!.setWidth 8 = v) (hfl : fl = 1 ∨ fl = 2)
    (hr : rip' = if fl = 1 then 0x40db22#64 else 0x40dad5#64) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ gP e Φ -∗ slots (sp - 208) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ gbuf b s.buf.length s.buf -∗
      xglCl e n sp s -∗ xglKA E Φ e n Gr sp D r12v rip' (xglP s v) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  have hx0G : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 s.buf.length := hx0
  generalize hG : f .GPR = G0 at *
  -- test %eax,%eax; je
  xstep Hc
  rw [hx0] at hzf
  xstep Hc
  by_cases hz : s.buf.length = 0
  · rw [if_pos (by rw [hz]; decide)] at hrip
    -- mov $0x1000,%esi; mov $0x1000,%eax; jmp
    xstep Hc
    xstep Hc
    xstep Hc
    iapply xgl_gm (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096) (fl := fl)
      hcfg hrip (by xglv) (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) (by xreg; exact h7)
      (by xreg; exact h14) hfl hr (by omega) (by omega) hl
      $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · rw [if_neg (by
      have : BitVec.ofNat 32 s.buf.length ≠ 0 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have h' : (BitVec.ofNat 32 s.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
      rw [h']; decide)] at hrip
    have hx0' : gpr32 f 0 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hgpr]; exact hx0G
    -- add %eax,%eax; movslq %eax,%rsi
    xstep Hc
    rw [hx0'] at hgpr
    have hy : gpr32 f 0 = BitVec.ofNat 32 (2 * s.buf.length) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp; omega
    xstep Hc
    rw [hy] at hgpr
    iapply xgl_gm (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
      (fl := fl) hcfg hrip (by xglv) (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega) (by xreg; exact cs_sext_ofNat (by omega))
      (by xreg; exact h7) (by xreg; exact h14) hfl hr (by omega) (by omega) hl
      $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- Site C, fast paths from `0x40db18` (`5b`) and `0x40dacb` (`9b`) (`rdi` the buffer, `rdx` its
length): `buf[len++] = v`. -/
theorem xgl_tC {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m : BitVec 64} {b : Addr} {cap : Nat}
    {v : Byte} {r0 r1 : BitVec 64}
    (hw : (r0 = 0x40db18#64 ∧ v = 0x5b#8 ∧ r1 = 0x40db22#64) ∨ (r0 = 0x40dacb#64 ∧ v = 0x9b#8 ∧ r1 = 0x40dad5#64))
    (hcfg : Cfg f) (hrip : f .RIP = r0) (hV : xglV e Gr sp D r12v m (f .GPR))
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ slots (sp - 208) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xglCl e n sp s -∗ xglKA E Φ e n Gr sp D r12v r1 (xglP s v) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  obtain ⟨rfl, hv, rfl⟩ | ⟨rfl, hv, rfl⟩ := hw <;> (
  -- lea 0x1(%rdx),%eax
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov %eax,0x10(%rbx)
  rw [ptsN_eq_bytes 4 (e.j + 16#64) _]
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try (rw [hl])
  all_goals try pside
  -- movb $v,(%rdi,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 v)
  all_goals try (first | rw [h7, h2] | (xreg; rw [h7, h2]))
  all_goals try (rw [hv])
  all_goals try pside
  subst hv
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← w7_byte]
  subst hl1
  ihave Hbuf := w7_close_buf (j := e.j) (b := b) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [List.length_append, List.length_singleton]; iexact Hlen
  ihave HW := Cl $$ %_ %(by simp) Hs Hos Hbuf
  have hV' : xglV e Gr sp D r12v m (f .GPR) := by xglv
  iapply K $$ %f %m %⟨hcfg, hrip, hV'⟩ HW)

theorem xgl_jbe {o : Nat} (ho : o < 2 ^ 31) :
    (BitVec.ofBool ((BitVec.ofNat 32 (o + 128)).usubOverflow 255#32) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 (o + 128) - 255#32 == 0) = 1#1) ↔ o < 128 := by
  have h1 : ∀ b : Bool, (BitVec.ofBool b = 1#1) ↔ b = true := by decide
  simp only [h1, BitVec.usubOverflow, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · simp [Nat.mod_eq_of_lt (show o + 128 < 2 ^ 32 by omega)] at h; omega
    · have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
  · intro h
    by_cases h7 : o = 127
    · right; subst h7; decide
    · left; simp [Nat.mod_eq_of_lt (show o + 128 < 2 ^ 32 by omega)]; omega

set_option maxHeartbeats 16000000 in
/-- Site C from `0x40da58` (`r12 = o` the displacement, `r13 = k ≠ 0`): the ModRM byte, `5b` for
a `disp8` (`o < 128`), else `9b`. -/
theorem xgl_sC {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40da58#64)
    (hV : xglV e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 k) (f .GPR))
    (hn : 26 ≤ n) (hk : 1 ≤ k) (hk' : k < 2 ^ 31) (ho : o < 2 ^ 31) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xglKA E Φ e n Gr sp D (BitVec.ofNat 64 o) (if o < 128 then 0x40db22#64 else 0x40dad5#64)
        (xglP s (if o < 128 then 0x5b#8 else 0x9b#8)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  ihave ⟨Hs, Hos, HB, Cl⟩ := w7_open (c := sp - 56) (by omega) $$ HW
  rw [show sp - 56 - 152 = sp - 208 by bv_omega]
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := w7_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := w7_gbuf_len $$ Bc
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h3])
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  -- mov 0x14(%rbx),%eax
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hcap := ptsN_of_bytes $$ Hcap
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hk0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 cap := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hV1 : xglV e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 k) (f .GPR) := by xglv
  have hk13 : gpr32 f 14 = BitVec.ofNat 32 k := by
    unfold gpr32; rw [hV1.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp
  clear hgpr hV
  generalize hG1 : f .GPR = G1 at *
  -- test %r13d,%r13d; jne
  xstep Hc
  rw [hk13] at hzf
  xstep Hc
  rw [if_pos (by
    have : BitVec.ofNat 32 k ≠ 0 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have h' : (BitVec.ofNat 32 k == 0) = false := beq_eq_false_iff_ne.mpr this
    rw [h']; decide)] at hrip
  -- lea 0x80(%r12),%ecx
  xstep Hc
  have hk1 : gpr32 f 1 = BitVec.ofNat 32 (o + 128) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hV1.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov 0x8(%rbx),%rdi
  have h3 := hV1.2.1
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try mside
  ihave Hpb := ptsN_of_bytes $$ Hpb
  -- cmp $0xff,%ecx; jbe
  have hk1' : gpr32 f 1 = BitVec.ofNat 32 (o + 128) := by
    simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hV1.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  xstep Hc
  rw [hk1'] at hzf hcf
  xstep Hc
  by_cases h8 : o < 128
  · rw [if_pos ((xgl_jbe ho).2 h8)] at hrip
    have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [hk2]; apply BitVec.eq_of_toNat_eq; simp
    have hx0 : gpr32 f 0 = BitVec.ofNat 32 cap := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact hk0
    have h7 : (f .GPR)[7]! = b := by xreg
    have hx0G : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 cap := hx0
    have h2G : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by xreg; exact hk2
    have hV2 : xglV e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 k) (f .GPR) := by xglv
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    -- cmp %eax,%edx; je
    xstep Hc
    rw [hx2, hx0] at hzf
    xstep Hc
    by_cases hc : s.buf.length = cap
    · subst hc
      rw [if_pos (by simp)] at hrip
      -- mov $V,%r14d; mov $1,%r13d; jmp
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xgl_g (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (fl := 1)
        (v := if o < 128 then 0x5b#8 else 0x9b#8) hcfg hrip
        (by obtain ⟨_v4, _v3, _v5, _v12, _v13, _v15⟩ := hV2
            exact ⟨by xreg; exact _v4, by xreg; exact _v3, by xreg; exact _v5, by xreg; exact _v12,
              by (xreg; try rfl), by xreg; exact _v15⟩)
        (by simp only [gpr32]; xreg; exact hx0G) (by xreg; exact h7) (by xreg; (try simp [h8]); try rfl) (by decide)
        (by simp [h8]) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; apply hc
        have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
      rw [if_neg (by rw [hne2]; decide)] at hrip
      iapply xgl_tC (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap)
        (v := if o < 128 then 0x5b#8 else 0x9b#8) (r1 := if o < 128 then 0x40db22#64 else 0x40dad5#64)
        (Or.inl ⟨rfl, by simp [h8], by simp [h8]⟩) hcfg hrip (by rw [hgpr]; exact hV2) (by rw [hgpr]; exact h7) (by rw [hgpr]; exact h2G) (by omega) hc1 hl
        $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  · rw [if_neg (fun h => h8 ((xgl_jbe ho).1 h))] at hrip
    have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [hk2]; apply BitVec.eq_of_toNat_eq; simp
    have hx0 : gpr32 f 0 = BitVec.ofNat 32 cap := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact hk0
    have h7 : (f .GPR)[7]! = b := by xreg
    have hx0G : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 cap := hx0
    have h2G : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by xreg; exact hk2
    have hV2 : xglV e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 k) (f .GPR) := by xglv
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    -- cmp %eax,%edx; je
    xstep Hc
    rw [hx2, hx0] at hzf
    xstep Hc
    by_cases hc : s.buf.length = cap
    · subst hc
      rw [if_pos (by simp)] at hrip
      -- mov $V,%r14d; mov $2,%r13d; jmp
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xgl_g (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (fl := 2)
        (v := if o < 128 then 0x5b#8 else 0x9b#8) hcfg hrip
        (by obtain ⟨_v4, _v3, _v5, _v12, _v13, _v15⟩ := hV2
            exact ⟨by xreg; exact _v4, by xreg; exact _v3, by xreg; exact _v5, by xreg; exact _v12,
              by (xreg; try rfl), by xreg; exact _v15⟩)
        (by simp only [gpr32]; xreg; exact hx0G) (by xreg; exact h7) (by xreg; (try simp [h8]); try rfl) (by decide)
        (by simp [h8]) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; apply hc
        have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
      rw [if_neg (by rw [hne2]; decide)] at hrip
      iapply xgl_tC (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap)
        (v := if o < 128 then 0x5b#8 else 0x9b#8) (r1 := if o < 128 then 0x40db22#64 else 0x40dad5#64)
        (Or.inr ⟨rfl, by simp [h8], by simp [h8]⟩) hcfg hrip (by rw [hgpr]; exact hV2) (by rw [hgpr]; exact h7) (by rw [hgpr]; exact h2G) (by omega) hc1 hl
        $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

end SafeJIT.X86.Sep
