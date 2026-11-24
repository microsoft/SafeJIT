/-
The formatting sink of `src/libc/fmt.c` in separation logic: `out`, `field` and `fmt_int`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.Fmt
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `out`, `0x408a60`–`0x408ad5`. -/
def outCode : List Byte :=
  [0x55, 0x48, 0x89, 0xd5, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0x48, 0x8b, 0x3f, 0x48,
   0x85, 0xff, 0x74, 0x1c, 0xe8, 0xd7, 0x19, 0x00, 0x00, 0x48, 0x8b, 0x4b, 0x18, 0x48, 0x01, 0xcd,
   0x48, 0x89, 0x6b, 0x18, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x8b, 0x4b, 0x18, 0x31, 0xc0, 0x48, 0x85, 0xd2, 0x74, 0xe2, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x8d, 0x14, 0x08, 0x48, 0x8d, 0x7a, 0x01, 0x48, 0x3b, 0x7b, 0x10, 0x73, 0x10, 0x48, 0x8b,
   0x4b, 0x08, 0x0f, 0xb6, 0x3c, 0x06, 0x40, 0x88, 0x3c, 0x11, 0x48, 0x8b, 0x4b, 0x18, 0x48, 0x83,
   0xc0, 0x01, 0x48, 0x39, 0xc5, 0x75, 0xd9, 0x48, 0x01, 0xcd, 0x48, 0x89, 0x6b, 0x18, 0x48, 0x83,
   0xc4, 0x08, 0x5b, 0x5d, 0xc3]

variable [G : EngineGS]

theorem out_code : textCode ⊢ codeAt 0x408a60#64 outCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds SafeJIT.X86.Sep.stdio_write_spec.Stmt]

section out
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 4000000 in
/-- `out`'s exit (`0x408a7d`, duplicated at `0x408ac7`): `len += n`, restore RBX and RBP,
return. -/
theorem out_exit (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x408a7d#64 ∨ f .RIP = 0x408ac7#64) {o len n b c : BitVec 64}
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = o) (h1 : (f .GPR)[1]! = len)
    (h5 : (f .GPR)[5]! = n) :
    ⊢ codeAt 0x408a60#64 outCode -∗ ptsN (sp - 16) (.own 1) rwPerm 8 b -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 c -∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 len -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = sp + 8 ∧ (f' .GPR)[3]! = b ∧
          (f' .GPR)[5]! = c ∧ ∀ i, i ≠ 3 → i ≠ 4 → i ≠ 5 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        ptsN (sp - 16) (.own 1) rwPerm 8 b -∗ ptsN (sp - 8) (.own 1) rwPerm 8 c -∗
        ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (len + n) -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  rw [ptsN_eq_bytes 8 (sp - 16), ptsN_eq_bytes 8 (sp - 8), ptsN_eq_bytes 8 (o + 8 + 8 + 8)]
  iintro #Hc Hb Hc' Hl Hr K
  have ea : Gr[3]! + 24#64 = o + 8 + 8 + 8 := by rw [h3]; bv_omega
  rcases hrip with hrip | hrip <;>
  · xstep Hc
    xstep Hc with Hl writes (bytesOf 8 (n + len))
    all_goals try rw [ea]
    all_goals try (rw [h5, h1]; mside)
    all_goals try mside
    xstep Hc
    xstep Hc with Hb (v := b)
    all_goals try (rw [h4, show (sp - 24 + 8#64 : BitVec 64) = sp - 16 by bv_omega])
    all_goals try mside
    xstep Hc with Hc' (v := c)
    all_goals try (rw [h4, show (sp - 24 + 8#64 + 8 : BitVec 64) = sp - 8 by bv_omega])
    all_goals try mside
    xstep Hc with Hr (v := ra)
    all_goals try (rw [h4, show (sp - 24 + 8#64 + 8 + 8 : BitVec 64) = sp by bv_omega])
    all_goals try exact hdat.load8 hfit
    all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
    ihave Hl := ptsN_of_bytes $$ Hl
    rw [show n + len = len + n from BitVec.add_comm _ _]
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_, ?_⟩ Hb Hc' Hl Hr
    all_goals rw [hgpr]
    · simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · intro i h3' h4' h5'
      simp only [vector_set!_getElem!_ne _ _ _ _ h4'.symm, vector_set!_getElem!_ne _ _ _ _ h5'.symm,
        vector_set!_getElem!_ne _ _ _ _ h3'.symm]

/-- The continuation of `out`'s buffer loop: on return, the saved registers, the
updated length and the filled buffer. -/
abbrev outK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (G0 : Vector (BitVec 64) 16) (o len n q : BitVec 64) (dq : DFrac) (pp : Perm) (bs acc : List Byte)
    (r : Nat) : IP :=
  iprop(∀ f', ⌜XRet G0 sp ra f'⌝ -∗ ptsN (sp - 16) (.own 1) rwPerm 8 G0[3]! -∗
    ptsN (sp - 8) (.own 1) rwPerm 8 G0[5]! -∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (len + n) -∗
    sinkBuf o (acc ++ bs) (r - bs.length) -∗ bytesQ q dq pp bs -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- `out`'s buffer loop at `pc` (`0x408aa0` or `0x408abe`), at byte `i`, with `k` bytes
copied. -/
def outLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (G0 : Vector (BitVec 64) 16) (o len n q buf cap : BitVec 64) (dq : DFrac) (pp : Perm)
    (bs acc : List Byte) (r : Nat) (pc : BitVec 64) (i k : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = pc → (f .GPR)[0]! = BitVec.ofNat 64 i →
    (f .GPR)[1]! = len → (f .GPR)[3]! = o → (f .GPR)[4]! = sp - 24 → (f .GPR)[5]! = n →
    (f .GPR)[6]! = q → (∀ j ∈ calleeSaved, j ≠ 3 → j ≠ 5 → (f .GPR)[j]! = G0[j]!) →
    ∀ ws : List Byte, ws.length = min (acc.length + r) (cap.toNat - 1) →
    (∀ j, j < acc.length + k → j < cap.toNat - 1 → ws.getD j 0 = (acc ++ bs).getD j 0) →
    ⊢ codeAt 0x408a60#64 outCode -∗ ptsN (sp - 16) (.own 1) rwPerm 8 G0[3]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 G0[5]! -∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 len -∗
      ptsN (o + 8) sinkQ rwPerm 8 buf -∗ ptsN (o + 8 + 8) sinkQ rwPerm 8 cap -∗
      bytesAt buf rwPerm ws -∗ bytesQ q dq pp bs -∗ bytesQ sp dq' pm' (qword ra) -∗
      outK E Φ sp ra dq' pm' G0 o len n q dq pp bs acc r -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

omit G in
/-- The buffer facts after the loop of `out` has copied all of `bs`. -/
theorem sinkBuf_fin {acc bs ws : List Byte} {r cap : Nat} (hr : bs.length ≤ r)
    (hlr : acc.length + r + 1 < 2 ^ 64) (hws : ws.length = min (acc.length + r) (cap - 1))
    (hpre : ∀ j, j < acc.length + bs.length → j < cap - 1 → ws.getD j 0 = (acc ++ bs).getD j 0) :
    (acc ++ bs).length + (r - bs.length) + 1 < 2 ^ 64 ∧
      ws.length = min ((acc ++ bs).length + (r - bs.length)) (cap - 1) ∧
      ∀ j, j < (acc ++ bs).length → j < cap - 1 → ws.getD j 0 = (acc ++ bs).getD j 0 := by
  simp only [List.length_append]
  exact ⟨by omega, by rw [hws]; congr 1; omega, hpre⟩

set_option maxHeartbeats 4000000 in
/-- The tail of `out`'s buffer loop (`0x408abe`): `i++`, then loop or exit. -/
theorem out_tail {G0 : Vector (BitVec 64) 16} {o len n q buf cap : BitVec 64} {dq : DFrac} {pp : Perm}
    {bs acc : List Byte} {r : Nat} (hpr' : pm'.r = true)
    (hn : n.toNat = bs.length) (hlr : acc.length + r + 1 < 2 ^ 64) (hr : bs.length ≤ r)
    (i : Nat) (hi : i < bs.length)
    (hnext : i + 1 < bs.length →
      outLoop E Φ sp ra dq' pm' G0 o len n q buf cap dq pp bs acc r 0x408aa0#64 (i + 1) (i + 1)) :
    outLoop E Φ sp ra dq' pm' G0 o len n q buf cap dq pp bs acc r 0x408abe#64 i (i + 1) := by
  intro f hcfg hrip h0 h1 h3 h4 h5 h6 hcs ws hws hpre
  generalize hG : f .GPR = Gr at *
  have hlt : bs.length < 2 ^ 64 := hn ▸ n.isLt
  iintro #Hc Hb Hc' Hl Hbuf Hcap Hws HS Hr K
  xstep Hc
  xstep Hc
  xstep Hc
  have hn' : n = BitVec.ofNat 64 bs.length := by rw [← hn]; simp
  have hi1 : Gr[0]! + 1#64 = BitVec.ofNat 64 (i + 1) := by
    rw [h0, show BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1#64 from BitVec.ofNat_add ..]
  rw [h5, hn', hi1] at hrip
  have g0 : (f .GPR)[0]! = BitVec.ofNat 64 (i + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact hi1
  have g : ∀ j, j ≠ 0 → (f .GPR)[j]! = Gr[j]! := by
    intro j hj; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ hj.symm]
  by_cases hl : i + 1 = bs.length
  · rw [if_neg fun h => (ofBool_sub_eq_zero (a := bs.length) (b := i + 1) hlt (by omega)).1 h
      (by omega)] at hrip
    iapply (out_exit (o := o) (len := len) (n := n) (b := G0[3]!) (c := G0[5]!) hpr' hcfg (.inr hrip)
      (by rw [g 4 (by decide), h4]) (by rw [g 3 (by decide), h3]) (by rw [g 1 (by decide), h1])
      (by rw [g 5 (by decide), h5])) $$ Hc Hb Hc' Hl Hr
    iintro %f' %⟨hc', hr', h4', h3', h5', hoth⟩ Hb Hc' Hl Hr
    iapply K $$ %f' %⟨hc', hr', h4', ?_⟩ Hb Hc' Hl [Hbuf Hcap Hws] HS Hr
    · intro j hj
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3'
      · exact h5'
      all_goals rw [hoth _ (by decide) (by decide) (by decide), g _ (by decide)]
      all_goals exact hcs _ (by decide) (by decide) (by decide)
    · iexists buf, cap, ws
      iframe Hbuf Hcap Hws
      ipureintro
      exact sinkBuf_fin hr hlr hws (by rw [← hl]; exact hpre)
  · rw [if_pos ((ofBool_sub_eq_zero (a := bs.length) (b := i + 1) hlt (by omega)).2 (by omega))] at hrip
    iapply (hnext (by omega) f hcfg hrip g0 (by rw [g 1 (by decide), h1]) (by rw [g 3 (by decide), h3])
      (by rw [g 4 (by decide), h4]) (by rw [g 5 (by decide), h5]) (by rw [g 6 (by decide), h6])
      (fun j hj h3 h5 => by
        rw [g j (by simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj; omega)]
        exact hcs j hj h3 h5) ws hws hpre) $$ Hc Hb Hc' Hl Hbuf Hcap Hws HS Hr K

set_option maxHeartbeats 4000000 in
theorem out_iter {G0 : Vector (BitVec 64) 16} {o len n q buf cap : BitVec 64} {dq : DFrac} {pp : Perm}
    {bs acc : List Byte} {r : Nat} (hpr' : pm'.r = true) (hpp : pp.r = true)
    (hn : n.toNat = bs.length) (hl : len = BitVec.ofNat 64 acc.length)
    (hlr : acc.length + r + 1 < 2 ^ 64) (hr : bs.length ≤ r) (i : Nat) (hi : i < bs.length)
    (hnext : i + 1 < bs.length →
      outLoop E Φ sp ra dq' pm' G0 o len n q buf cap dq pp bs acc r 0x408aa0#64 (i + 1) (i + 1)) :
    outLoop E Φ sp ra dq' pm' G0 o len n q buf cap dq pp bs acc r 0x408aa0#64 i i := by
  intro f hcfg hrip h0 h1 h3 h4 h5 h6 hcs ws hws hpre
  generalize hG : f .GPR = Gr at *
  rw [ptsN_eq_bytes 8 (o + 8 + 8), ptsN_eq_bytes 8 (o + 8), ptsN_eq_bytes 8 (o + 8 + 8 + 8)]
  have hlt : len.toNat = acc.length := by rw [hl, BitVec.toNat_ofNat]; omega
  have hi64 : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (BitVec.ofNat 64 i + len + 1#64).toNat = i + acc.length + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hi64, hlt]; simp; omega
  iintro #Hc Hb Hc' Hl Hbuf Hcap Hws HS Hr K
  xstep Hc
  xstep Hc
  xstep Hc with Hcap (v := cap)
  all_goals try rw [h3, show o + 16#64 = o + 8 + 8 by bv_omega]
  all_goals try mside
  xstep Hc
  rw [h0, h1] at hrip hgpr
  by_cases hc : (BitVec.ofNat 64 i + len + 1#64).toNat < cap.toNat
  · rw [if_neg (by simp only [BitVec.usubOverflow, hc]; decide)] at hrip
    xstep Hc with Hbuf (v := buf)
    all_goals try rw [h3, show o + 8#64 = o + 8 by bv_omega]
    all_goals try mside
    xstep Hc with HS (v := bs.getD i 0)
    all_goals try rw [h6, h0]
    · exact (huser i (by omega)).canonical
    · exact hdat.load1 (by omega)
    · exact hdat.readable hfit hpp (by omega)
    have hwi : acc.length + i < ws.length := by rw [hws]; rw [hsum] at hc; omega
    have ea : buf + (BitVec.ofNat 64 i + len) = buf + BitVec.ofNat 64 (acc.length + i) := by
      congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hi64, hlt]; simp; omega
    xstep Hc with Hws writes (ws.set (acc.length + i) (bs.getD i 0))
    all_goals try rw [ea]
    all_goals try exact (huser _ hwi).canonical
    all_goals try exact hdat.readable hfit rfl (by omega)
    all_goals try exact hdat.writable hfit rfl (by omega)
    all_goals try exact writes_store1 hwi _
    all_goals try exact hdat.store1 (by omega) hwi _
    xstep Hc with Hl (v := len)
    all_goals try rw [h3, show o + 24#64 = o + 8 + 8 + 8 by bv_omega]
    all_goals try mside
    have g : ∀ j, j ≠ 1 → j ≠ 2 → j ≠ 7 → (f .GPR)[j]! = Gr[j]! := by
      intro j j1 j2 j7; rw [hgpr]
      simp only [vector_set!_getElem!_ne _ _ _ _ j1.symm, vector_set!_getElem!_ne _ _ _ _ j2.symm,
        vector_set!_getElem!_ne _ _ _ _ j7.symm]
    have hpre' := getD_set_ext (b := bs.getD i 0) (Q := fun j => j < cap.toNat - 1) hwi
      (L := acc ++ bs) (fun j h1 h2 => hpre j (by omega) h2)
      (by rw [getD_append_r (by omega)]; congr 1; omega)
    ihave Hbuf : ptsN (o + 8) sinkQ rwPerm 8 buf $$ [Hbuf]
    · rw [ptsN_eq_bytes]; iexact Hbuf
    ihave Hcap : ptsN (o + 8 + 8) sinkQ rwPerm 8 cap $$ [Hcap]
    · rw [ptsN_eq_bytes]; iexact Hcap
    ihave Hl := ptsN_of_bytes $$ Hl
    iapply (out_tail hpr' hn hlr hr i hi hnext f hcfg hrip
      (by rw [g 0 (by decide) (by decide) (by decide), h0])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [g 3 (by decide) (by decide) (by decide), h3])
      (by rw [g 4 (by decide) (by decide) (by decide), h4])
      (by rw [g 5 (by decide) (by decide) (by decide), h5])
      (by rw [g 6 (by decide) (by decide) (by decide), h6])
      (fun j hj h3 h5 => by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        rw [g j (by omega) (by omega) (by omega)]
        exact hcs j (by simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false]; omega) h3 h5)
      _ (by rw [List.length_set]; exact hws) (fun j h1 h2 => hpre' j (by omega) h2))
      $$ Hc Hb Hc' Hl Hbuf Hcap Hws HS Hr K
  · rw [if_pos (by simp only [BitVec.usubOverflow, hc]; decide)] at hrip
    have g : ∀ j, j ≠ 2 → j ≠ 7 → (f .GPR)[j]! = Gr[j]! := by
      intro j j2 j7; rw [hgpr]
      simp only [vector_set!_getElem!_ne _ _ _ _ j2.symm, vector_set!_getElem!_ne _ _ _ _ j7.symm]
    have hpre' : ∀ j, j < acc.length + (i + 1) → j < cap.toNat - 1 →
        ws.getD j 0 = (acc ++ bs).getD j 0 := by
      rw [hsum] at hc; intro j h1 h2; exact hpre j (by omega) h2
    ihave Hcap : ptsN (o + 8 + 8) sinkQ rwPerm 8 cap $$ [Hcap]
    · rw [ptsN_eq_bytes]; iexact Hcap
    ihave Hbuf : ptsN (o + 8) sinkQ rwPerm 8 buf $$ [Hbuf]
    · rw [ptsN_eq_bytes]; iexact Hbuf
    iapply (out_tail hpr' hn hlr hr i hi hnext f hcfg hrip
      (by rw [g 0 (by decide) (by decide), h0]) (by rw [g 1 (by decide) (by decide), h1])
      (by rw [g 3 (by decide) (by decide), h3]) (by rw [g 4 (by decide) (by decide), h4])
      (by rw [g 5 (by decide) (by decide), h5]) (by rw [g 6 (by decide) (by decide), h6])
      (fun j hj h3 h5 => by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        rw [g j (by omega) (by omega)]
        exact hcs j (by simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false]; omega) h3 h5)
      ws hws hpre') $$ Hc Hb Hc' [Hl] Hbuf Hcap Hws HS Hr K
    iapply ptsN_of_bytes; iexact Hl

theorem out_loop {G0 : Vector (BitVec 64) 16} {o len n q buf cap : BitVec 64} {dq : DFrac} {pp : Perm}
    {bs acc : List Byte} {r : Nat} (hpr' : pm'.r = true) (hpp : pp.r = true)
    (hn : n.toNat = bs.length) (hl : len = BitVec.ofNat 64 acc.length)
    (hlr : acc.length + r + 1 < 2 ^ 64) (hr : bs.length ≤ r) :
    ∀ k i, i + k + 1 = bs.length →
      outLoop E Φ sp ra dq' pm' G0 o len n q buf cap dq pp bs acc r 0x408aa0#64 i i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact out_iter hpr' hpp hn hl hlr hr i (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i hi
    exact out_iter hpr' hpp hn hl hlr hr i (by omega) fun _ => ih (i + 1) (by omega)

theorem sinkAt_open {os : OS} {o : Addr} {acc : List Byte} {r : Nat} :
    sinkAt os o acc r ⊢ iprop(⌜o.toNat % 8 = 0 ∧ o.toNat + 32 < 2 ^ 64⌝ ∗ ∃ fp : BitVec 64,
      ptsN o sinkQ rwPerm 8 fp ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
      ((⌜fp = 0⌝ ∗ sinkBuf o acc r) ∨ (⌜fp ≠ 0⌝ ∗ sinkFile os o fp))) := by
  unfold sinkAt; exact .rfl

/-- `out`'s return: give back the frame and the sink to the caller's continuation. -/
theorem out_fin {Gr : Vector (BitVec 64) 16} {os os' : OS} {o q : Addr} {acc bs : List Byte} {r : Nat}
    {dq : DFrac} {pp : Perm} (hs : SameFds os os') (f' : Regs) (hx : XRet Gr sp ra f') :
    ⊢ slots (sp - 112) 10 -∗ word8 (sp - 32) -∗ word8 (sp - 24) -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ osIs os' -∗
      sinkAt os' o (acc ++ bs) (r - bs.length) -∗ bytesQ q dq pp bs -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(∃ os', ⌜SameFds os os'⌝ ∗ slots (sp - 112) 14 ∗
        osIs os' ∗ sinkAt os' o (acc ++ bs) (r - bs.length) ∗ bytesQ q dq pp bs)) -∗
      WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hs H10 H11 Hb Hc Hos Hsk HS Hr K
  ihave Hb := slots_of_ptsN $$ Hb
  ihave Hc := slots_of_ptsN $$ Hc
  ihave H10 := slots_of_word $$ H10
  ihave H11 := slots_of_word $$ H11
  ihave Hs := slots_cat 10 1 (by bv_omega) $$ Hs H10
  ihave Hs := slots_cat 11 1 (by bv_omega) $$ Hs H11
  ihave Hs := slots_cat 12 1 (by bv_omega) $$ Hs Hb
  ihave Hs := slots_cat 13 1 (by bv_omega) $$ Hs Hc
  iapply K $$ %f' %hx [Hs Hos Hsk HS] Hr
  iexists os'
  iframe Hs Hos Hsk HS
  ipureintro; exact hs

set_option maxHeartbeats 8000000 in
spec_holds out_spec := by
  replace hrip : f .RIP = 0x408a60#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht Hs Hos HK HS Hr K
  ihave #Hc := out_code $$ Ht
  ihave ⟨%ho, %fp, Hfp, Hlen, HT⟩ := sinkAt_open $$ HK
  ihave ⟨Hs, ⟨%w13, H13⟩, -⟩ := slots_pick (b := sp - 8) 13 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w12, H12⟩, -⟩ := slots_pick (b := sp - 16) 12 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H11, -⟩ := slots_pick (b := sp - 24) 11 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H10, -⟩ := slots_pick (b := sp - 32) 10 0 rfl (by bv_omega) rfl $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 8) w13, ptsN_eq_bytes 8 (sp - 16) w12, ptsN_eq_bytes 8 Gr[7]! fp]
  -- push %rbp
  xstep Hc with H13 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- mov %rdx,%rbp; push %rbx
  xstep Hc
  have e1 := hgpr
  xstep Hc with H12 writes (bytesOf 8 Gr[3]!)
  all_goals try rw [hsp, show sp - 8 - 8 = sp - 16 by bv_omega]
  all_goals try mside
  -- mov %rdi,%rbx; sub $8,%rsp; mov (%rdi),%rdi
  xstep Hc; xstep Hc
  have e2 := hgpr
  xstep Hc with Hfp (v := fp)
  all_goals try (rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne,
    vector_set!_getElem!_self])
  all_goals try mside
  -- test %rdi,%rdi; je 40e430
  xstep Hc; xstep Hc
  have g : ∀ j, j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 7 → (f .GPR)[j]! = Gr[j]! := by
    intro j j3 j4 j5 j7; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j3.symm, vector_set!_getElem!_ne _ _ _ _ j4.symm,
      vector_set!_getElem!_ne _ _ _ _ j5.symm, vector_set!_getElem!_ne _ _ _ _ j7.symm]
  have g3 : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hsp]; bv_omega
  have g5 : (f .GPR)[5]! = Gr[2]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g7 : (f .GPR)[7]! = fp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  clear hgpr e1 e2
  generalize hG1 : f .GPR = G1 at *
  have hcs : ∀ j ∈ calleeSaved, j ≠ 3 → j ≠ 5 → G1[j]! = Gr[j]! := by
    intro j hj j3 j5
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    exact g j j3 (by omega) j5 (by omega)
  ihave Hfp : ptsN Gr[7]! sinkQ rwPerm 8 fp $$ [Hfp]
  · rw [ptsN_eq_bytes]; iexact Hfp
  have hlb : bs.length < 2 ^ 64 := hlen ▸ Gr[2]!.isLt
  have he : BitVec.ofNat 64 acc.length + Gr[2]! = BitVec.ofNat 64 (acc ++ bs).length := by
    rw [show Gr[2]! = BitVec.ofNat 64 bs.length by rw [hlen]; simp, List.length_append,
      BitVec.ofNat_add]
  by_cases hf : fp = 0
  · subst hf
    rw [if_pos (by decide)] at hrip
    icases HT with (⟨%-, HB⟩ | ⟨%hne, -⟩)
    rotate_left
    · exact absurd rfl hne
    ihave Hlen : bytesQ (Gr[7]! + 8 + 8 + 8) (.own 1) rwPerm (bytesOf 8 (BitVec.ofNat 64 acc.length))
      $$ [Hlen]
    · rw [← ptsN_eq_bytes]; iexact Hlen
    xstep Hc with Hlen (v := BitVec.ofNat 64 acc.length)
    all_goals try rw [g3, show Gr[7]! + 24#64 = Gr[7]! + 8 + 8 + 8 by bv_omega]
    all_goals try mside
    xstep Hc; xstep Hc; xstep Hc
    have h2 : G1[2]! = Gr[2]! := g 2 (by decide) (by decide) (by decide) (by decide)
    icases HB with ⟨%buf, %cap, %ws, Hbuf, Hcap, %⟨hlr, hws, hpre⟩, Hws⟩
    ihave H12 := ptsN_of_bytes $$ H12
    ihave H13 := ptsN_of_bytes $$ H13
    ihave Hlen := ptsN_of_bytes $$ Hlen
    by_cases hz : Gr[2]! = 0
    · rw [h2, hz, if_pos (by decide)] at hrip
      have hb0 : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hz]; rfl)
      subst hb0
      have k1 : (f .GPR)[1]! = BitVec.ofNat 64 acc.length := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      have k : ∀ j, j ≠ 0 → j ≠ 1 → (f .GPR)[j]! = G1[j]! := by
        intro j j0 j1; rw [hgpr]
        simp only [vector_set!_getElem!_ne _ _ _ _ j0.symm, vector_set!_getElem!_ne _ _ _ _ j1.symm]
      iapply (out_exit (o := Gr[7]!) (len := BitVec.ofNat 64 acc.length) (n := Gr[2]!) (b := Gr[3]!)
        (c := Gr[5]!) hpr' hcfg (.inl hrip) (by rw [k 4 (by decide) (by decide), g4])
        (by rw [k 3 (by decide) (by decide), g3]) k1 (by rw [k 5 (by decide) (by decide), g5]))
        $$ Hc H12 H13 Hlen Hr
      iintro %f' %⟨hc', hr', h4', h3', h5', hoth⟩ Hb Hc' Hl Hr
      iapply (out_fin (o := Gr[7]!) (q := Gr[6]!) (acc := acc) (bs := []) (r := r) (dq := dq) (pp := p)
        (SameFds.refl os) f' ⟨hc', hr', h4', ?_⟩) $$ Hs H10 H11 Hb Hc' Hos [Hfp Hl Hbuf Hcap Hws] HS Hr K
      · intro j hj
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h3'
        · exact h5'
        all_goals rw [hoth _ (by decide) (by decide) (by decide), k _ (by decide) (by decide)]
        all_goals exact hcs _ (by decide) (by decide) (by decide)
      · unfold sinkAt
        isplitr; · ipureintro; exact ho
        iexists 0
        rw [he]
        iframe Hfp Hl
        ileft
        isplitr; · ipureintro; rfl
        iexists buf, cap, ws
        iframe Hbuf Hcap Hws
        ipureintro
        simp only [List.append_nil, List.length_nil, Nat.sub_zero]
        exact ⟨hlr, hws, fun j h1 h2 => by rw [hpre j h1 h2]⟩
    · rw [h2, if_neg (by rw [show (Gr[2]! == 0) = false by simpa using hz]; decide)] at hrip
      xstep Hc
      have k1 : (f .GPR)[1]! = BitVec.ofNat 64 acc.length := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      have k : ∀ j, j ≠ 0 → j ≠ 1 → (f .GPR)[j]! = G1[j]! := by
        intro j j0 j1; rw [hgpr]
        simp only [vector_set!_getElem!_ne _ _ _ _ j0.symm, vector_set!_getElem!_ne _ _ _ _ j1.symm]
      have hn0 : 0 < bs.length := by
        rw [hlen]; have : Gr[2]!.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      have hr' : bs.length ≤ r := hr
      iapply (out_loop (G0 := Gr) (o := Gr[7]!) (n := Gr[2]!) (q := Gr[6]!) (buf := buf) (cap := cap)
        (dq := dq) (pp := p) (acc := acc) hpr' hpr hlen.symm rfl hlr hr' (bs.length - 1) 0 (by omega)
        f hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]) k1
        (by rw [k 3 (by decide) (by decide), g3]) (by rw [k 4 (by decide) (by decide), g4])
        (by rw [k 5 (by decide) (by decide), g5])
        (by rw [k 6 (by decide) (by decide), g 6 (by decide) (by decide) (by decide) (by decide)])
        (fun j hj j3 j5 => by
          simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
          rw [k j (by omega) (by omega)]
          exact hcs j (by simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false]; omega) j3 j5)
        ws hws (fun j h1 h2 => by rw [hpre j (by omega) h2, getD_append_l (by omega)]))
        $$ Hc H12 H13 Hlen Hbuf Hcap Hws HS Hr
      iintro %f' %hx Hb Hc' Hl Hsb HS Hr
      iapply (out_fin (o := Gr[7]!) (q := Gr[6]!) (acc := acc) (bs := bs) (r := r) (dq := dq) (pp := p)
        (SameFds.refl os) f' hx) $$ Hs H10 H11 Hb Hc' Hos [Hfp Hl Hsb] HS Hr K
      unfold sinkAt
      isplitr; · ipureintro; exact ho
      iexists 0
      rw [he]
      iframe Hfp Hl
      ileft
      isplitr; · ipureintro; rfl
      iexact Hsb
  · rw [if_neg (by rw [show (fp == 0) = false by simpa using hf]; decide)] at hrip
    icases HT with (⟨%h, -⟩ | ⟨%hne, Hw1, Hw2, %fd, %u, %af, %pos, %hout, HF⟩)
    · exact absurd h hf
    icases H10 with ⟨%w10, H10⟩
    rw [ptsN_eq_bytes 8 (sp - 32) w10]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408a79#64 := ⟨_, rfl⟩
    xstep Hc with H10 writes (bytesOf 8 ra1)
    all_goals try rw [g4, show sp - 24 - 8 = sp - 32 by bv_omega]
    all_goals try (subst hra1; mside)
    have c4 : (f .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [g4]; bv_omega
    have c : ∀ j, j ≠ 4 → (f .GPR)[j]! = G1[j]! := by
      intro j j4; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ j4.symm]
    have hl' : bs.length = (f .GPR)[2]!.toNat := by
      rw [c 2 (by decide), g 2 (by decide) (by decide) (by decide) (by decide), hlen]
    have M := stdio_write_spec (E := E) (Φ := Φ) (os := os) (fd := fd) (u := u) (af := af) (pos := pos)
      (dq := dq) (p := p) (bs := bs) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hout hl' hpr
    rw [c4, c 7 (by decide), g7, c 6 (by decide), g 6 (by decide) (by decide) (by decide) (by decide)] at M
    ihave H10 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [H10]
    · rw [← bytesOf_qword]; iexact H10
    ihave Hs := slots_mv (b := sp - 32 - 80) (by bv_omega) $$ Hs
    iapply M $$ Ht Hs Hos HF HS H10
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%os', %pos', %hs', Hs, Hos, HF, HS⟩ H10
    rw [hra1] at hrip2
    have k3 : (f2 .GPR)[3]! = Gr[7]! := by
      rw [hk2 3 (by decide), c 3 (by decide), g3]
    have k5 : (f2 .GPR)[5]! = Gr[2]! := by
      rw [hk2 5 (by decide), c 5 (by decide), g5]
    have kcs : ∀ j ∈ calleeSaved, j ≠ 3 → j ≠ 5 → (f2 .GPR)[j]! = Gr[j]! := by
      intro j hj j3 j5
      rw [hk2 j hj, c j (by simp only [calleeSaved, List.mem_cons, List.not_mem_nil,
        _root_.or_false] at hj; omega)]
      exact hcs j hj j3 j5
    clear M hgpr
    generalize hG2 : f2 .GPR = G2 at *
    ihave Hlen : bytesQ (Gr[7]! + 8 + 8 + 8) (.own 1) rwPerm (bytesOf 8 (BitVec.ofNat 64 acc.length))
      $$ [Hlen]
    · rw [← ptsN_eq_bytes]; iexact Hlen
    xstep Hc with Hlen (v := BitVec.ofNat 64 acc.length)
    all_goals try rw [k3, show Gr[7]! + 24#64 = Gr[7]! + 8 + 8 + 8 by bv_omega]
    all_goals try mside
    have k : ∀ j, j ≠ 1 → (f2 .GPR)[j]! = G2[j]! := by
      intro j j1; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ j1.symm]
    have k1 : (f2 .GPR)[1]! = BitVec.ofNat 64 acc.length := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    ihave H12 := ptsN_of_bytes $$ H12
    ihave H13 := ptsN_of_bytes $$ H13
    ihave Hlen := ptsN_of_bytes $$ Hlen
    iapply (out_exit (o := Gr[7]!) (len := BitVec.ofNat 64 acc.length) (n := Gr[2]!) (b := Gr[3]!)
      (c := Gr[5]!) hpr' hcfg (.inl hrip) (by rw [k 4 (by decide), h42]; bv_omega)
      (by rw [k 3 (by decide), k3]) k1 (by rw [k 5 (by decide), k5])) $$ Hc H12 H13 Hlen Hr
    iintro %f' %⟨hc', hr', h4', h3', h5', hoth⟩ Hb Hc' Hl Hr
    ihave H10 : word8 (sp - 32) $$ [H10]
    · iexists ra1; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H10
    ihave Hs := slots_mv (b := sp - 112) (by bv_omega) $$ Hs
    iapply (out_fin (o := Gr[7]!) (q := Gr[6]!) (acc := acc) (bs := bs) (r := r) (dq := dq) (pp := p)
      hs' f' ⟨hc', hr', h4', ?_⟩) $$ Hs H10 H11 Hb Hc' Hos [Hfp Hl Hw1 Hw2 HF] HS Hr K
    · intro j hj
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3'
      · exact h5'
      all_goals rw [hoth _ (by decide) (by decide) (by decide), k _ (by decide)]
      all_goals exact kcs _ (by decide) (by decide) (by decide)
    · unfold sinkAt
      isplitr; · ipureintro; exact ho
      iexists fp
      rw [he]
      iframe Hfp Hl
      iright
      isplitr; · ipureintro; exact hf
      unfold sinkFile
      isplitl [Hw1]; · iexact Hw1
      isplitl [Hw2]; · iexact Hw2
      iexists fd, u, af, pos'
      iframe HF
      ipureintro; exact hout.of_same hs'
end out

end SafeJIT.X86.Sep
