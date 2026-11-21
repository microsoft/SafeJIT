import SafeJITX86.Jit.XG.CheckFactsCode

/-! `check_facts` (`src/x86_64/jit.c`): the `put32` loop of the tag check (`v` in `r14`, the shift
in `r15`), as `GuardArrayLoop` (`xcf_loop`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The registers at the head of iteration `i` of the loop (after the loop: `0x40f64a`). -/
def xcfL (c j a5 a12 a13 : Addr) (v i : Nat) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = (if i < 4 then 0x40fb32#64 else 0x40fb5c#64) ∧ (f .GPR)[4]! = c ∧
    (f .GPR)[3]! = j ∧ (f .GPR)[5]! = a5 ∧ (f .GPR)[12]! = a12 ∧ (f .GPR)[13]! = a13 ∧
    (f .GPR)[15]! = BitVec.ofNat 64 (8 * i) ∧ (f .GPR)[14]! = BitVec.ofNat 64 v

/-- The continuation of one iteration. -/
abbrev xcfLK (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (m : Nat) (c a5 a12 a13 : Addr) (v i : Nat) (s : Jit.JS) : IP :=
  iprop(∀ f', ⌜xcfL c e.j a5 a12 a13 v (i + 1) f'⌝ -∗ xgW e m c { s with buf := s.buf ++ [xcfBy v i] } -∗
    slots (c + 8) 1 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 16000000 in
/-- The fast path of the `put8` from `0x40f637` (`rdi` the buffer, `rdx` its length). -/
theorem xcf_st {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c a5 a12 a13 b : Addr} {v : Nat} {cap i : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fb49#64) (h4 : (f .GPR)[4]! = c) (h3 : (f .GPR)[3]! = e.j)
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (h5 : (f .GPR)[5]! = a5) (h12 : (f .GPR)[12]! = a12) (h13 : (f .GPR)[13]! = a13)
    (h14 : (f .GPR)[15]! = BitVec.ofNat 64 (8 * i))
    (h1 : (f .GPR)[1]!.setWidth 8 = xcfBy v i) (h15 : (f .GPR)[14]! = BitVec.ofNat 64 v) (hi : i < 4)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40fa70#64 xcfCode -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      (∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
        xgW e m c { s with buf := bs }) -∗
      slots (c + 8) 1 -∗ xcfLK e Φ E m c a5 a12 a13 v i s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl Sp K
  generalize hG : f .GPR = G0 at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%eax; add $8,%r14d
  xstep Hc
  have hr14 : gpr32 f 15 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [h14]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hr14] at hgpr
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
  -- mov %cl,(%rdi,%rdx,1)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (G0[1]!.setWidth 8))
  all_goals try (first | rw [h7, h2] | (xreg; rw [h7, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  rw [show G0[1]!.setWidth 8 = xcfBy v i from h1]
  ihave Bc := Kc $$ Hb
  rw [← xg8_byte]
  subst hl1
  ihave Hbuf := xg8_close_buf (j := e.j) (b := b) (bs := s.buf ++ [xcfBy v i]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [xcfBy v i]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [xcfBy v i]) %(by simp) Hs Hos Hbuf
  -- cmp $0x20,%r14d; jne
  have hr14b : gpr32 f 15 = BitVec.ofNat 32 (8 * (i + 1)) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  xstep Hc
  rw [hr14b] at hrip
  have hr : f .RIP = if i + 1 < 4 then 0x40fb32#64 else 0x40fb5c#64 := by
    rw [hrip]; obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  iapply K $$ %f %⟨hcfg, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ HW Sp
  all_goals rw [hgpr]
  all_goals simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try assumption
  apply BitVec.eq_of_toNat_eq; simp <;> omega

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The grow path of the `put8` from `0x40f66d` (`edx = esi = nc` the new capacity, `rdi` the
old buffer): store the capacity, spill `ecx`, `xrealloc`, reload, and back to `xcf_st`. -/
theorem xcf_grow {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c a5 a12 a13 b : Addr} {v : Nat} {nc i : Nat} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fbc1#64) (h4 : (f .GPR)[4]! = c) (h3 : (f .GPR)[3]! = e.j)
    (h7 : (f .GPR)[7]! = b)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h5 : (f .GPR)[5]! = a5) (h12 : (f .GPR)[12]! = a12) (h13 : (f .GPR)[13]! = a13)
    (h14 : (f .GPR)[15]! = BitVec.ofNat 64 (8 * i))
    (h1 : (f .GPR)[1]!.setWidth 8 = xcfBy v i) (h15 : (f .GPR)[14]! = BitVec.ofNat 64 v) (hi : i < 4)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40fa70#64 xcfCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      (∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
        xgW e m c { s with buf := bs }) -∗
      slots (c + 8) 1 -∗ xcfLK e Φ E m c a5 a12 a13 v i s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl Sp K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := c - 8) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  ihave ⟨%lo, %hw, Sl, Sh⟩ := xga_spill_open $$ Sp
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (c - 8) w1,
    show c + 8 + 4#64 = c + 12#64 by bv_omega]
  -- mov %edx,0x14(%rbx)
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx2])
  all_goals try pside
  -- mov %ecx,0xc(%rsp)
  obtain ⟨v1, hv0⟩ : ∃ v : BitVec 32, v = gpr32 f 1 := ⟨_, rfl⟩
  have hv1 : v1 = G0[1]!.setWidth 32 := by rw [hv0]; simp only [gpr32]; congr 1; first | rw [hgpr] | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  xstep Hc with Sh writes (bytesOf 4 v1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hv0; pside)
  all_goals try pside
  -- call xrealloc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fbcd#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [hgpr]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = c - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := xg8_xrealloc (os := e.os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
    (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show c - 8 - 144 = c - 152 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hkk : ∀ i ∈ calleeSaved, G2[i]! = G0[i]! := fun i hi => by rw [hk2 i hi, hk1 i hi]
  have h32 : G2[3]! = e.j := by rw [hkk 3 (by decide), h3]
  have h42' : G2[4]! = c := by rw [h42]; bv_omega
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h32])
  all_goals try pside
  -- mov 0xc(%rsp),%ecx
  xstep Hc with Sh (v := v1)
  all_goals try (first | rw [h42'] | (xreg; rw [h42']))
  all_goals try pside
  -- mov %rax,0x8(%rbx)
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  -- mov %rax,%rdi; jmp 0x40f637
  xstep Hc
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Sp := xga_spill_close (a := c + 8) $$ [Sl Sh]
  · rw [show c + 8 + 4#64 = c + 12#64 by bv_omega]; iframe Sl; iexact Sh
  subst hb2
  iapply xcf_st (e := e) (m := m) (s := s) (b := G2[0]!) (cap := nc) (i := i)
    hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h42')
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h32)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 5 (by decide)]; exact h5)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 12 (by decide)]; exact h12)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 13 (by decide)]; exact h13)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 15 (by decide)]; exact h14)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [← h1, hv1]; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 14 (by decide)]; exact h15)
    hi hlt hcap hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl Sp K

set_option maxHeartbeats 16000000 in
/-- One iteration of the loop from `0x40f620`: `put8(j, v >> 8i)`. -/
theorem xcf_it {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c a5 a12 a13 : Addr} {v : Nat} {i : Nat} (hm : 19 ≤ m) (hv : v = 0xfff9 ∨ v = 0xfffc) (hi : i < 4) (hL : xcfL c e.j a5 a12 a13 v i f)
    (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40fa70#64 xcfCode -∗ gP e Φ -∗ xgW e m c s -∗ slots (c + 8) 1 -∗
      xcfLK e Φ E m c a5 a12 a13 v i s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Sp K
  obtain ⟨hcfg, hrip, h4, h3, h5, h12, h13, h14, h15⟩ := hL
  rw [if_pos hi] at hrip
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := m) hm $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  -- mov %r14d,%ecx; mov %r15d,%eax
  have hr14 : gpr32 f 15 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hG, h14]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hr14] at hgpr
  have hr15 : gpr32 f 14 = BitVec.ofNat 32 v := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [h15]; rcases hv with rfl | rfl <;> rfl
  xstep Hc
  rw [hr15] at hgpr
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  -- mov 0x8(%rbx),%rdi
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try mside
  -- shr %cl,%eax
  have hr0 : gpr32 f 0 = BitVec.ofNat 32 v := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rcases hv with rfl | rfl <;> rfl
  xstep Hc
  rw [hr0] at hgpr
  -- mov %eax,%ecx
  have hr0' : gpr32 f 0 = BitVec.ofNat 32 (v >>> (8 * i)) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rcases hv with rfl | rfl <;> obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  xstep Hc
  rw [hr0'] at hgpr
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  -- cmp 0x14(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  rw [hx2] at hzf
  -- je
  xstep Hc
  have hk4 : (f .GPR)[4]! = c := by xreg; exact h4
  have hk3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have hk7 : (f .GPR)[7]! = b := by xreg
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hk5 : (f .GPR)[5]! = a5 := by xreg; exact h5
  have hk12 : (f .GPR)[12]! = a12 := by xreg; exact h12
  have hk13 : (f .GPR)[13]! = a13 := by xreg; exact h13
  have hk14 : (f .GPR)[15]! = BitVec.ofNat 64 (8 * i) := by xreg; exact h14
  have hk15 : (f .GPR)[14]! = BitVec.ofNat 64 v := by xreg; exact h15
  have hk1 : (f .GPR)[1]!.setWidth 8 = xcfBy v i := by
    xreg; rcases hv with rfl | rfl <;> obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  clear hgpr
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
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
      -- mov $0x1000,%esi; mov $0x1000,%edx; jmp
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xcf_grow (e := e) (m := m) (s := s) (b := b) (nc := 4096) (i := i)
        hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3) (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; rfl) (by xreg)
        (by xreg; exact hk5) (by xreg; exact hk12) (by xreg; exact hk13) (by xreg; exact hk14)
        (by xreg; exact hk1) (by xreg; exact hk15) hi (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sp K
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
      iapply xcf_grow (e := e) (m := m) (s := s) (b := b) (nc := 2 * s.buf.length) (i := i)
        hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3) (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by xreg; exact cs_sext_ofNat (by omega))
        (by xreg; exact hk5) (by xreg; exact hk12) (by xreg; exact hk13) (by xreg; exact hk14)
        (by xreg; exact hk1) (by xreg; exact hk15) hi (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sp K
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    iapply xcf_st (e := e) (m := m) (s := s) (b := b) (cap := cap) (i := i)
      hcfg hrip hk4 hk3 hk7 hk2 hk5 hk12 hk13 hk14 hk1 hk15 hi (by omega) hc1 hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl Sp K

/-- The loop, from iteration `i` (`k = 4 - i` iterations left) to `0x40f64a`. -/
theorem xcf_loop {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {c a5 a12 a13 : Addr} {v : Nat} (hm : 19 ≤ m)
    (hv : v = 0xfff9 ∨ v = 0xfffc) :
    ∀ (k i : Nat) (s : Jit.JS) (f : Regs), i + k = 4 → xcfL c e.j a5 a12 a13 v i f →
      s.buf.length + k < 2 ^ 29 →
      ⊢ codeAt 0x40fa70#64 xcfCode -∗ gP e Φ -∗ xgW e m c s -∗ slots (c + 8) 1 -∗
        (∀ f', ⌜xcfL c e.j a5 a12 a13 v 4 f'⌝ -∗ xgW e m c { s with buf := s.buf ++ xcfBs v i } -∗
          slots (c + 8) 1 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i s f hik hL _
    obtain rfl : i = 4 := by omega
    iintro #Hc #HP HW Sp K
    have h0 : s.buf ++ xcfBs v 4 = s.buf := by simp [xcfBs]
    rw [h0]
    iapply K $$ %f %hL HW Sp
  | succ k ih =>
    intro i s f hik hL hl
    have hi : i < 4 := by omega
    iintro #Hc #HP HW Sp K
    iapply xcf_it (s := s) hm hv hi hL (by omega) $$ Hc HP HW Sp
    iintro %f' %hL' HW Sp
    iapply ih (i + 1) { s with buf := s.buf ++ [xcfBy v i] } f' (by omega) hL' (by simp; omega) $$ Hc HP HW Sp
    iintro %f'' %hL'' HW Sp
    have h1 : s.buf ++ xcfBs v i = s.buf ++ [xcfBy v i] ++ xcfBs v (i + 1) := by rw [xcfBs_succ hi]; simp
    rw [h1]
    iapply K $$ %f'' %hL'' HW Sp

end SafeJIT.X86.Sep
