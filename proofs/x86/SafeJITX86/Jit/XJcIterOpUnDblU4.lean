import SafeJITX86.Jit.XJcIterOpUnDblU3

/-! # `xji_case`, unary operators with double feedback, `TONUM`: `put32(j, 0xfff9)` (`0x41068d`), then
`deopt_if(j, CC_A)` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xjo15_sx (n : Nat) (h : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have h0 : ∀ b : BitVec 32, b < 0x80000000#32 → BitVec.signExtend 64 b = BitVec.setWidth 64 b := by
    intro b hb; bv_decide
  rw [h0 _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- Opening `xjo14Fr8` with the second spill slot at `S + 16`, closing it with any spill. -/
theorem xjo15_fr8_open16' {S : Addr} {f : Regs} {p : Addr} {v : BitVec 32} (m : Nat) (hm : m ≤ 257) :
    xjo14Fr8 S f p v ⊢ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) ∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 v) ∗
      slots (S + 16#64) 1 ∗ slots (S - BitVec.ofNat 64 (8 * m)) m ∗
      (∀ v' : BitVec 32, bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 v') -∗
        slots (S + 16#64) 1 -∗ slots (S - BitVec.ofNat 64 (8 * m)) m -∗ xjo14Fr8 S f p v') := by
  have e := slots_split_top (a := S - 2056#64) (b := S - BitVec.ofNat 64 (8 * m)) (k := 257) m hm
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega)
  have e3 := slots_split (a := S + 16#64) (b := S + 24#64) 1 9 (by bv_omega)
  unfold xjo14Fr8 xjcFr1
  iintro ⟨H8, Hy, H16, Hs, Hp, Hr⟩
  ihave ⟨Hs1, Hs2⟩ := e.1 $$ Hs
  ihave ⟨Ha2, Ha3⟩ := e3.1 $$ H16
  rw [ptsN_eq_bytes]
  iframe Hs2 Hp H8 Ha2
  iintro %v' Hp H8 Ha2 Hs2
  iframe H8 Hy
  isplitl [Ha2 Ha3]
  · iapply e3.2; iframe
  isplitl [Hs1 Hs2]
  · iapply e.2; iframe
  iframe

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x41068d` (after `emit(j, 0, 0, 0x81, 7, 0, 11, 0)`, `rsp = S - 32`): `put32(j, 0xfff9)`, then
`deopt_if(j, CC_A)`. -/
theorem xjo15_tC {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op : Nat} {v : BitVec 32} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x41068d#64) (h4 : (g .GPR)[4]! = S - 32#64) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op)) (hnx : pc + opSize op < 2 ^ 32)
    (h0 : 0 < s.buf.length) (hl : s.buf.length + 100 < 2 ^ 29) (hn : s.guards.length < 64) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op v s
      (0, (Jit.jexec (Jit.deoptIf (some 7)) (xjcIn fi fb)
        { s with buf := s.buf ++ [0xf9#8, 0xff#8, 0#8, 0#8] }).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb HS K
  ihave #Hc := (rtCtx_text.trans xjo15_tn_code) $$ HR
  ihave #Hd := (rtCtx_text.trans xjo15_db_code) $$ HR
  ihave ⟨Hp, H8, H16, Hs, Kfr⟩ := xjo15_fr8_open16' 19 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 19) = 152#64 from rfl]
  ihave ⟨%w16, H16⟩ := xjo5_cell $$ H16
  ihave ⟨HB, HGd, HF, Hback⟩ := xld_xjGF $$ HS
  ihave ⟨%b, %cap, %hcap, Hpb, Hlen, Hcp, Bc⟩ := xp_open $$ HB
  rw [ptsN_eq_bytes 4 (S + 96#64 + 16#64) (BitVec.ofNat 32 s.buf.length),
    ptsN_eq_bytes 8 (S + 96#64 + 8#64) b]
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h4, show S - 32#64 + 144#64 = S + 96#64 + 16#64 by bv_omega])
  all_goals try pside
  all_goals try (exact hdat.load4 hfit)
  have e1 := hgpr
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h4, show S - 32#64 + 136#64 = S + 96#64 + 8#64 by bv_omega])
  all_goals try pside
  all_goals try (exact hdat.load8 hfit)
  xstep Hc
  xstep Hc
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  have hr13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h13]
  have eA := hgpr
  generalize hG1 : f .GPR = G1 at *
  have hlen : BitVec.signExtend 64 (BitVec.ofNat 32 s.buf.length) = BitVec.ofNat 64 s.buf.length :=
    xjo15_sx _ (by omega)
  have a7 : G1[7]! = b := by rw [eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have a5 : G1[5]! = BitVec.ofNat 64 s.buf.length := by
    rw [eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hlen]
  have a12 : G1[12]! = BitVec.ofNat 64 (pc + opSize op) := by
    rw [eA]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
  have a14 : G1[14]! = p := by rw [eA]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  have a1 : G1[1]! = 0#64 := by rw [eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have a3 : G1[3]! = BitVec.ofNat 64 (pc + 1) := by rw [eA]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  clear eA
  xstep Hc with H16 writes (bytesOf 8 (BitVec.ofNat 64 pc))
  all_goals try (rw [hsp])
  all_goals try (rw [hr13])
  all_goals try pside
  xstep Hc
  have g12 : gpr32 f 12 = BitVec.ofNat 32 (pc + opSize op) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, a12]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have g1 : gpr32 f 1 = 0#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, a1]; rfl
  xstep Hc
  have hLP : xjo15LPost (f .GPR) S b s.buf.length 0 f := by
    refine ⟨hcfg, by rw [hrip]; rfl, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩ <;>
      rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp, a7, a5, g1, g12]
    rfl
  have k5 : (f .GPR)[5]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a14]
  have k14 : (f .GPR)[14]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a3]
  have k13 : (f .GPR)[13]! = BitVec.ofNat 64 (pc + opSize op) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g12]
    apply BitVec.eq_of_toNat_eq; simp; omega
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HBA : xjBufAt (S + 0x60#64) b s.buf $$ [Hpb Hlen Hcp Bc]
  · unfold xjBufAt; iexists cap; iframe; ipureintro; exact hcap
  ihave H8 : (∃ w : BitVec 32, bytesAt (S + 8#64) rwPerm (bytesOf 4 w)) $$ [H8]
  · iexists v; iexact H8
  iapply xjo15_tLoop (Gr := f .GPR) 4 0 s.buf b f (by omega) hLP h0 (by omega) $$ Hc Hd HR HΦ Hs Hos H8 HBA
  iintro %f1 %b1 %hp1 Hs Hos ⟨%w8, H8⟩ HBA
  obtain ⟨hcfg1, hrip1, h41, -, -, -, h31, hk1⟩ := hp1
  simp only [if_pos] at hrip1
  have m5 := hk1 5 (by omega)
  have m13 := hk1 13 (by omega)
  have m14 := hk1 14 (by omega)
  rw [k5] at m5; rw [k13] at m13; rw [k14] at m14
  clear hcfg hrip hgpr hLP
  unfold xjGuards
  icases HGd with ⟨%vs, %hgv, Gv, Gn, Gt⟩
  rw [ptsN_eq_bytes 4 (S + 96#64 + 312#64) (BitVec.ofNat 32 s.guards.length)]
  generalize hG3 : f1 .GPR = G3 at *
  xstep Hc
  xstep Hc
  xstep Hc with Gn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [h41, show S + 408#64 = S + 96#64 + 312#64 by bv_omega])
  all_goals try pside
  all_goals try (exact hdat.load4 hfit)
  have n13 : gpr32 f 13 = BitVec.ofNat 32 (pc + opSize op) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, m13]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  xstep Hc with H16 (v := BitVec.ofNat 64 pc)
  all_goals try (rw [e5]; simp (disch := decide) only [vector_set!_getElem!_ne, e4, h41])
  all_goals try (rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne, h41])
  all_goals try (rw [h41])
  all_goals try pside
  all_goals try (exact hdat.load8 hfit)
  have hgl := xjo15_sx s.guards.length (by omega)
  have r4 : (f .GPR)[4]! = S := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h41]
  have r14 : (f .GPR)[14]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, m5]
  have r13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have r3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, m14]
  have r12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, n13]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have r5 : (f .GPR)[5]! = BitVec.ofNat 64 s.guards.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hgl]
  rw [xjo15_sb4]
  ihave HB : xjBuf (S + 96#64) (s.buf ++ [0xf9#8, 0xff#8, 0#8, 0#8]) $$ [HBA]
  · unfold xjBuf; unfold xjBufAt; icases HBA with ⟨%c, H⟩; iexists b1, c; iexact H
  ihave Gn := ptsN_of_bytes $$ Gn
  ihave HS := Hback $$ %(s.buf ++ [0xf9#8, 0xff#8, 0#8, 0#8]) %s.guards %s.nguardsTotal %s.failed HB [Gv Gn Gt] HF
  · iexists vs; iframe; ipureintro; exact hgv
  ihave H16 := xjo5_uncell $$ H16
  ihave Hfr := Kfr $$ %w8 Hp H8 H16 Hs
  have T := xjo15_tD (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (op := op)
    (S := S) (p := p) (pc := pc) (fi := fi) (v := w8)
    (s := { s with buf := s.buf ++ [0xf9#8, 0xff#8, 0#8, 0#8] }) hS hsl hcfg hrip r4 r14 r13 r3 r12 r5
    (by simp; omega) hn
  unfold xjoGoal8 at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb HS K

end

end SafeJIT.X86.Sep
