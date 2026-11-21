import SafeJITX86.Jit.XG.Dup2A

/-! `gen_dup2` (`src/x86_64/jit.c`), part B: the ModRM byte of the `STORE` (`5b`, `disp8`, or `9b`,
`disp32`) at site C and the shared grow path at `0x40d4eb`, which keeps the byte in the pad word
`0xc(%rsp)` across the call to `xrealloc`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Cut a word into two. -/
theorem xd2_wsplit {dq : DFrac} {p : Perm} (m k : Nat) (a : Addr) (w : BitVec (8 * (m + k))) :
    ptsN a dq p (m + k) w ⊢
      ∃ (x : BitVec (8 * m)) (y : BitVec (8 * k)), ptsN a dq p m x ∗ ptsN (a + BitVec.ofNat 64 m) dq p k y := by
  obtain ⟨x, hx⟩ := bytesOf_surj (n := m) (bs := (bytesOf (m + k) w).take m) (by simp)
  obtain ⟨y, hy⟩ := bytesOf_surj (n := k) (bs := (bytesOf (m + k) w).drop m) (by simp)
  iintro H
  rw [ptsN_eq_bytes]
  ihave ⟨H1, H2⟩ := (bytesQ_split _ m a).1 $$ H
  iexists x, y
  rw [ptsN_eq_bytes, ptsN_eq_bytes, hx, hy, show min m (bytesOf (m + k) w).length = m by simp]
  iframe

/-- Join two words. -/
theorem xd2_wjoin {dq : DFrac} {p : Perm} (m k : Nat) (a : Addr) (x : BitVec (8 * m)) (y : BitVec (8 * k)) :
    ptsN a dq p m x ∗ ptsN (a + BitVec.ofNat 64 m) dq p k y ⊢ ∃ w : BitVec (8 * (m + k)), ptsN a dq p (m + k) w := by
  obtain ⟨w, hw⟩ := bytesOf_surj (n := m + k) (bs := bytesOf m x ++ bytesOf k y) (by simp)
  iintro ⟨H1, H2⟩
  iexists w
  rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, hw]
  iapply (bytesQ_append _ _ a).2
  rw [bytesOf_length]
  iframe

/-- The two slots at `rsp = sp - 72`, with the pad word `0xc(%rsp)` cut out. -/
theorem xd2_pad4_open {sp : Addr} :
    slots (sp - 72) 2 ⊢ ∃ (w : BitVec (8 * 8)) (x y : BitVec (8 * 4)), ptsN (sp - 72) (.own 1) rwPerm 8 w ∗
      ptsN (sp - 72 + 8) (.own 1) rwPerm 4 x ∗ ptsN (sp - 72 + 12#64) (.own 1) rwPerm 4 y := by
  iintro Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs
  ihave ⟨%x, %y, H3a, H3b⟩ := xd2_wsplit 4 4 _ w3 $$ H3
  rw [show sp - 72 + 8 + BitVec.ofNat 64 4 = sp - 72 + 12#64 by bv_omega]
  iexists w2, x, y
  iframe

theorem xd2_pad4_close {sp : Addr} {w : BitVec (8 * 8)} {x y : BitVec (8 * 4)} :
    ⊢ ptsN (sp - 72) (.own 1) rwPerm 8 w -∗ ptsN (sp - 72 + 8) (.own 1) rwPerm 4 x -∗
      ptsN (sp - 72 + 12#64) (.own 1) rwPerm 4 y -∗ slots (sp - 72) 2 := by
  iintro H2 H3a H3b
  rw [show sp - 72 + 12#64 = sp - 72 + 8 + BitVec.ofNat 64 4 by bv_omega]
  ihave ⟨%w3, H3⟩ := xd2_wjoin 4 4 _ x y $$ [H3a H3b]
  · iframe
  iapply slots_succ.2
  isplitl [H2]
  · iexists w; iexact H2
  iapply slots_succ.2
  isplitl [H3]
  · iexists w3; iexact H3
  iapply slots_zero

/-- The two slots at `rsp = sp - 72`, with the pad byte `0xc(%rsp)` cut out. -/
theorem xd2_pad1_open {sp : Addr} :
    slots (sp - 72) 2 ⊢ ∃ (w : BitVec (8 * 8)) (x : BitVec (8 * 4)) (y : BitVec (8 * 1)) (z : BitVec (8 * 3)),
      ptsN (sp - 72) (.own 1) rwPerm 8 w ∗ ptsN (sp - 72 + 8) (.own 1) rwPerm 4 x ∗
      ptsN (sp - 72 + 12#64) (.own 1) rwPerm 1 y ∗ ptsN (sp - 72 + 12#64 + 1#64) (.own 1) rwPerm 3 z := by
  iintro Hs
  ihave ⟨%w, %x, %y, H2, H3a, H3b⟩ := xd2_pad4_open $$ Hs
  ihave ⟨%y1, %z, H4a, H4b⟩ := xd2_wsplit 1 3 _ y $$ H3b
  iexists w, x, y1, z
  iframe

theorem xd2_pad1_close {sp : Addr} {w : BitVec (8 * 8)} {x : BitVec (8 * 4)} {y : BitVec (8 * 1)}
    {z : BitVec (8 * 3)} :
    ⊢ ptsN (sp - 72) (.own 1) rwPerm 8 w -∗ ptsN (sp - 72 + 8) (.own 1) rwPerm 4 x -∗
      ptsN (sp - 72 + 12#64) (.own 1) rwPerm 1 y -∗ ptsN (sp - 72 + 12#64 + 1#64) (.own 1) rwPerm 3 z -∗
      slots (sp - 72) 2 := by
  iintro H2 H3a H4a H4b
  ihave ⟨%y4, H3b⟩ := xd2_wjoin 1 3 _ y z $$ [H4a H4b]
  · iframe
  iapply xd2_pad4_close $$ H2 H3a H3b

/-- The continuation after a site, for any `r15`. -/
abbrev xd2KA (E : CoPset) (Φ : Byte → IP) (e : XGEnv) (n : Nat) (Gr : Vector (BitVec 64) 16) (sp : Addr)
    (D : Nat) (o : BitVec 64) (rip : BitVec 64) (s : Jit.JS) : IP :=
  iprop(∀ f' m, ⌜Cfg f' ∧ f' .RIP = rip ∧ xd2V e Gr sp D o m (f' .GPR)⌝ -∗ xgW e (n - 7) (sp - 56) s -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The shared grow path from `0x40d4f4` (`eax = esi = nc` the new capacity, `rdi` the buffer,
`cl = v`, `r15 = fl` the site): `xrealloc` (with `v` saved at `0xc(%rsp)`), `buf[len++] = v`, and
on to the site `fl`. -/
theorem xd2_gm {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o : BitVec 64} {b : Addr} {nc fl : Nat}
    {v : Byte} {wc : BitVec 32} {rip' : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d4f4#64) (hV : xd2V e Gr sp D o (BitVec.ofNat 64 fl) (f .GPR))
    (hx0 : gpr32 f 0 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc) (h7 : (f .GPR)[7]! = b)
    (h1 : (f .GPR)[1]!.setWidth 8 = v) (hfl : fl = 1 ∨ fl = 2)
    (hr : rip' = if fl = 1 then 0x40d434#64 else 0x40d492#64)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xd2Cl e n sp s -∗ xd2KA E Φ e n Gr sp D o rip' (xdpP s v) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h4 := hV.1
  ihave ⟨Hs, ⟨%w1, H0⟩, Hs2⟩ := xd2_split $$ Hs
  ihave ⟨%w2, %x3, %x4, %y4, H2, H3a, H4a, H4b⟩ := xd2_pad1_open $$ Hs2
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, show sp - 80 = sp - 72 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 72 - 8) w1, ptsN_eq_bytes 1 (sp - 72 + 12#64) x4]
  -- mov %eax,0x14(%rbx)
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx0])
  all_goals try pside
  -- mov %cl,0xc(%rsp)
  xstep Hc with H4a writes (bytesOf 1 v)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (first | rw [h1] | (xreg; rw [h1]))
  all_goals try pside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  -- call xrealloc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d500#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [h4] | rw [e1, h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 72 - 8 := by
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
  rw [h4c, h7c, show sp - 72 - 8 - 144 = sp - 224 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hV2 : xd2V e Gr sp D o (BitVec.ofNat 64 fl) G2 :=
    xd2V_cs hV (by rw [h42]; bv_omega) (fun i hi => (hk2 i hi).trans (hk1 i hi))
  clear hV
  have h32 : G2[3]! = e.j := hV2.2.1
  have h42' : G2[4]! = sp - 72 := hV2.1
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := G2[0]!) 1 (by omega) (by omega) $$ Bc
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h32])
  all_goals try pside
  -- movzbl 0xc(%rsp),%ecx
  xstep Hc with H4a (v := v)
  all_goals try (first | rw [h42'] | (xreg; rw [h42']))
  all_goals try pside
  ihave H4a := ptsN_of_bytes $$ H4a
  -- mov %rax,0x8(%rbx)
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb writes (bytesOf 8 G2[0]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try mside
  -- lea 0x1(%rdx),%esi
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f2 6 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov %esi,0x10(%rbx)
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h32] | (xreg; rw [h32]))
  all_goals try (rw [hl])
  all_goals try pside
  -- mov %cl,(%rax,%rdx)
  have h2 : (f2 .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by xreg; exact cs_sext_ofNat (by omega)
  have h0 : (f2 .GPR)[0]! = G2[0]! := by xreg
  have h1' : (f2 .GPR)[1]!.setWidth 8 = v := by
    xreg; apply BitVec.eq_of_toNat_eq; simp
  rw [ptsN_eq_bytes 1 (G2[0]! + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 v)
  all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
  all_goals try (first | rw [h1'] | (xreg; rw [h1']))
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
  ihave H0 := xeb_slot $$ H0
  ihave Hs2 := xd2_pad1_close $$ H2 H3a H4a H4b
  ihave Hs := xd2_cat $$ Hs H0 Hs2
  ihave HW := Cl $$ %_ %(by simp) Hs Hos Hbuf
  have hV3 : xd2V e Gr sp D o (BitVec.ofNat 64 fl) (f2 .GPR) := by xd2v
  have e15 : gpr32 f2 15 = BitVec.ofNat 32 fl := by
    unfold gpr32; rw [hV3.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  have e15f : ∀ g : Regs, g .GPR = G3 → gpr32 g 15 = BitVec.ofNat 32 fl := by
    intro g hg; rw [← e15]; unfold gpr32; rw [hg, hG3]
  -- cmp $0x1,%r15d; je
  xstep Hc
  rw [e15] at hzf
  xstep Hc
  rcases hfl with rfl | rfl
  · rw [if_pos (by decide)] at hrip
    iapply K $$ %f2 %(BitVec.ofNat 64 1) %⟨hcfg, by rw [hrip, hr]; rfl, by rw [hgpr]; exact hV3⟩ HW
  · rw [if_neg (by decide)] at hrip
    xstep Hc
    rw [e15f _ (by assumption)] at hzf
    xstep Hc
    rw [if_neg (by decide)] at hrip
    xstep Hc
    iapply K $$ %f2 %(BitVec.ofNat 64 2) %⟨hcfg, by rw [hrip, hr]; rfl, by rw [hgpr]; exact hV3⟩ HW

set_option maxHeartbeats 16000000 in
/-- The shared grow path from `0x40d4e0` (`5b`, site `1`) or `0x40d530` (`9b`, site `2`) (`eax`
the full capacity `= len`, `rdi` the buffer): the new capacity, then `xd2_gm`. -/
theorem xd2_g {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o m : BitVec 64} {b : Addr} {fl : Nat}
    {v : Byte} {r0 rip' : BitVec 64}
    (hw : (r0 = 0x40d4e0#64 ∧ fl = 1 ∧ v = 0x5b#8) ∨ (r0 = 0x40d530#64 ∧ fl = 2 ∧ v = 0x9b#8))
    (hcfg : Cfg f) (hrip : f .RIP = r0) (hV : xd2V e Gr sp D o m (f .GPR))
    (hx0 : gpr32 f 0 = BitVec.ofNat 32 s.buf.length) (h7 : (f .GPR)[7]! = b)
    (hr : rip' = if fl = 1 then 0x40d434#64 else 0x40d492#64) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ gbuf b s.buf.length s.buf -∗
      xd2Cl e n sp s -∗ xd2KA E Φ e n Gr sp D o rip' (xdpP s v) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  have hx0G : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 s.buf.length := hx0
  generalize hG : f .GPR = G0 at *
  obtain ⟨rfl, hfl, hv⟩ | ⟨rfl, hfl, hv⟩ := hw
  all_goals (
  -- mov $V,%ecx; mov $fl,%r15d
  xstep Hc
  xstep Hc
  have hV1 : xd2V e Gr sp D o (BitVec.ofNat 64 fl) (f .GPR) := by
    obtain ⟨_v4, _v3, _v5, _v14, _v15, _v12, _v13⟩ := hV
    exact ⟨by xreg; exact _v4, by xreg; exact _v3, by xreg; exact _v5, by xreg; exact _v14,
      by (xreg; subst hfl; try rfl), by xreg; exact _v12, by xreg; exact _v13⟩
  have h1 : (f .GPR)[1]!.setWidth 8 = v := by xreg; subst hv; rfl
  have h7' : (f .GPR)[7]! = b := by xreg; exact h7
  have hx0' : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 s.buf.length := by xreg; exact hx0G
  clear hgpr hV
  generalize hG1 : f .GPR = G1 at *
  have hxe : gpr32 f 0 = BitVec.ofNat 32 s.buf.length := by simp only [gpr32, hG1]; exact hx0'
  -- test %eax,%eax; je/jne
  xstep Hc
  rw [hxe] at hzf
  xstep Hc
  subst hfl hv)
  · by_cases hz : s.buf.length = 0
    · rw [if_pos (by rw [hz]; decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%eax; jmp
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xd2_gm (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096) (fl := 1)
        hcfg hrip (by xd2v) (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) (by xreg; exact h7')
        (by xreg; exact h1) (by decide) hr (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · rw [if_neg (by
        have : BitVec.ofNat 32 s.buf.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 s.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      -- add %eax,%eax; movslq %eax,%rsi
      have hx0'' : gpr32 f 0 = BitVec.ofNat 32 s.buf.length := by
        first | (simp only [gpr32, hgpr]; exact hx0') | (simp only [gpr32]; xreg; exact hx0')
      xstep Hc
      rw [hx0''] at hgpr
      have hy : gpr32 f 0 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      iapply xd2_gm (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        (fl := 1) hcfg hrip (by xd2v) (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by xreg; exact h7') (by xreg; exact h1) (by decide) hr
        (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · by_cases hz : s.buf.length = 0
    · rw [if_neg (by rw [hz]; decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%eax; jmp
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xd2_gm (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096) (fl := 2)
        hcfg hrip (by xd2v) (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) (by xreg; exact h7')
        (by xreg; exact h1) (by decide) hr (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · rw [if_pos (by
        have : BitVec.ofNat 32 s.buf.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 s.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      -- add %eax,%eax; movslq %eax,%rsi
      have hx0'' : gpr32 f 0 = BitVec.ofNat 32 s.buf.length := by
        first | (simp only [gpr32, hgpr]; exact hx0') | (simp only [gpr32]; xreg; exact hx0')
      xstep Hc
      rw [hx0''] at hgpr
      have hy : gpr32 f 0 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      iapply xd2_gm (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        (fl := 2) hcfg hrip (by xd2v) (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by xreg; exact h7') (by xreg; exact h1) (by decide) hr
        (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- Site C, fast paths from `0x40d42a` (`5b`) and `0x40d488` (`9b`) (`rdi` the buffer, `rdx` its
length): `buf[len++] = v`. -/
theorem xd2_tC {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o m : BitVec 64} {b : Addr} {cap : Nat}
    {v : Byte} {r0 r1 : BitVec 64}
    (hw : (r0 = 0x40d42a#64 ∧ v = 0x5b#8 ∧ r1 = 0x40d434#64) ∨ (r0 = 0x40d488#64 ∧ v = 0x9b#8 ∧ r1 = 0x40d492#64))
    (hcfg : Cfg f) (hrip : f .RIP = r0) (hV : xd2V e Gr sp D o m (f .GPR))
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xd2Cl e n sp s -∗ xd2KA E Φ e n Gr sp D o r1 (xdpP s v) -∗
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
  have hV' : xd2V e Gr sp D o m (f .GPR) := by xd2v
  iapply K $$ %f %m %⟨hcfg, hrip, hV'⟩ HW)

theorem xd2_ja {o : Nat} (ho : o < 2 ^ 31) :
    (BitVec.ofBool ((BitVec.ofNat 32 (o + 128)).usubOverflow 255#32) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 (o + 128) - 255#32 == 0) = 0#1) ↔ ¬ o < 128 := by
  have h : ∀ b : Bool, (BitVec.ofBool b = 0#1) ↔ ¬ (BitVec.ofBool b = 1#1) := by decide
  rw [h, h, ← not_or, xdp_jbe ho]

set_option maxHeartbeats 16000000 in
/-- Site C from `0x40d3a5` (`r14 = o` the displacement, `r15 = k ≠ 0`): the ModRM byte, `5b` for
a `disp8` (`o < 128`), else `9b`. -/
theorem xd2_sC {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d3a5#64)
    (hV : xd2V e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 k) (f .GPR))
    (hn : 28 ≤ n) (hk : 1 ≤ k) (hk' : k < 2 ^ 31) (ho : o < 2 ^ 31) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xd2KA E Φ e n Gr sp D (BitVec.ofNat 64 o) (if o < 128 then 0x40d434#64 else 0x40d492#64)
        (xdpP s (if o < 128 then 0x5b#8 else 0x9b#8)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG : f .GPR = G0 at *
  have hk15 : gpr32 f 15 = BitVec.ofNat 32 k := by
    unfold gpr32; rw [hG, hV.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp
  -- test %r15d,%r15d; jne
  xstep Hc
  rw [hk15] at hzf
  xstep Hc
  rw [if_pos (by
    have : BitVec.ofNat 32 k ≠ 0 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have h' : (BitVec.ofNat 32 k == 0) = false := beq_eq_false_iff_ne.mpr this
    rw [h']; decide)] at hrip
  -- lea 0x80(%r14),%ecx
  xstep Hc
  have hk1 : gpr32 f 1 = BitVec.ofNat 32 (o + 128) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hV.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hk1G : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 (o + 128) := hk1
  have hV1 : xd2V e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 k) (f .GPR) := by xd2v
  clear hgpr hV
  generalize hG1 : f .GPR = G1 at *
  have h3 := hV1.2.1
  ihave ⟨Hs, Hos, HB, Cl⟩ := xd2_open (c := sp - 56) (by omega) $$ HW
  rw [show sp - 56 - 168 = sp - 224 by bv_omega]
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := w7_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := w7_gbuf_len $$ Bc
  -- mov 0x8(%rbx),%rdi
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try mside
  ihave Hpb := ptsN_of_bytes $$ Hpb
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  -- mov 0x14(%rbx),%eax
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hcap := ptsN_of_bytes $$ Hcap
  have hk1' : gpr32 f 1 = BitVec.ofNat 32 (o + 128) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact hk1G
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 cap := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have h7 : (f .GPR)[7]! = b := by xreg
  have h2G : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by xreg; exact cs_sext_ofNat (by omega)
  have hV2 : xd2V e Gr sp D (BitVec.ofNat 64 o) (BitVec.ofNat 64 k) (f .GPR) := by xd2v
  have hx2G : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 s.buf.length := hx2
  have hx0G : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 cap := hx0
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  -- cmp $0xff,%ecx; ja
  xstep Hc
  rw [hk1'] at hzf hcf
  xstep Hc
  by_cases h8 : o < 128
  · rw [if_neg (fun h => (xd2_ja ho).1 h h8)] at hrip
    have hx2' : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      first | (simp only [gpr32, hgpr]; exact hx2G) | (simp only [gpr32]; xreg; exact hx2G)
    have hx0' : gpr32 f 0 = BitVec.ofNat 32 cap := by
      first | (simp only [gpr32, hgpr]; exact hx0G) | (simp only [gpr32]; xreg; exact hx0G)
    -- cmp %eax,%edx; je
    xstep Hc
    rw [hx2', hx0'] at hzf
    xstep Hc
    by_cases hc : s.buf.length = cap
    · subst hc
      rw [if_pos (by simp)] at hrip
      simp only [h8, if_true]
      iapply xd2_g (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (fl := 1) (v := 0x5b#8)
        (Or.inl ⟨rfl, rfl, rfl⟩) hcfg hrip (by rw [hgpr]; exact hV2)
        (by simp only [gpr32, hgpr]; exact hx0G) (by rw [hgpr]; exact h7) (by simp) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; apply hc
        have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
      rw [if_neg (by rw [hne2]; decide)] at hrip
      iapply xd2_tC (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap)
        (v := if o < 128 then 0x5b#8 else 0x9b#8) (r1 := if o < 128 then 0x40d434#64 else 0x40d492#64)
        (Or.inl ⟨rfl, by simp [h8], by simp [h8]⟩) hcfg hrip (by rw [hgpr]; exact hV2) (by rw [hgpr]; exact h7)
        (by rw [hgpr]; exact h2G) (by omega) hc1 hl
        $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  · rw [if_pos ((xd2_ja ho).2 h8)] at hrip
    have hx2' : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      first | (simp only [gpr32, hgpr]; exact hx2G) | (simp only [gpr32]; xreg; exact hx2G)
    have hx0' : gpr32 f 0 = BitVec.ofNat 32 cap := by
      first | (simp only [gpr32, hgpr]; exact hx0G) | (simp only [gpr32]; xreg; exact hx0G)
    -- cmp %eax,%edx; je
    xstep Hc
    rw [hx2', hx0'] at hzf
    xstep Hc
    by_cases hc : s.buf.length = cap
    · subst hc
      rw [if_pos (by simp)] at hrip
      simp only [h8, if_false]
      iapply xd2_g (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (fl := 2) (v := 0x9b#8)
        (Or.inr ⟨rfl, rfl, rfl⟩) hcfg hrip (by rw [hgpr]; exact hV2)
        (by simp only [gpr32, hgpr]; exact hx0G) (by rw [hgpr]; exact h7) (by simp) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; apply hc
        have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
      rw [if_neg (by rw [hne2]; decide)] at hrip
      iapply xd2_tC (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap)
        (v := if o < 128 then 0x5b#8 else 0x9b#8) (r1 := if o < 128 then 0x40d434#64 else 0x40d492#64)
        (Or.inr ⟨rfl, by simp [h8], by simp [h8]⟩) hcfg hrip (by rw [hgpr]; exact hV2) (by rw [hgpr]; exact h7)
        (by rw [hgpr]; exact h2G) (by omega) hc1 hl
        $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

end SafeJIT.X86.Sep
