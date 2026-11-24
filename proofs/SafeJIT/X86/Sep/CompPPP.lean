/-
`primary_postfix` (`0x402620`): the postfix operators' emitted code (as on RV64), and the calls
of `load_lv` and `prop_name` from the body.
-/
import SafeJIT.X86.Sep.CompPPO

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

/-! ## Emitted code -/

theorem ppp_lvLoad_ok {e0 e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i : Nat}
    (h : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    (hm : (lvLoad e kd i).maxSp ≤ 30000) (hL : (lvLoad e kd i).len ≤ 65535) :
    ExprOk e0 (lvLoad e kd i) opn 1 := by
  obtain ⟨hi, hk, hl, hg⟩ := hlv
  obtain ⟨u1, u2, -, -⟩ := eff_u16 i
  have hu := u16l_u16b i (by omega)
  rcases hk with k | k | k | k | k <;> subst k
  · exact h
  · simp only [lvLoad, if_true] at hm hL ⊢
    have := oins_ok (k := 0) h (by decide) (by decide) rfl u1 (Nat.zero_le _) hm hL (by onop)
      (fun _ => by rw [hu]; exact hl rfl) (by onop)
    simpa using this
  · simp only [lvLoad, show ((2#32 : BitVec 32) = 1#32) = False by decide, if_false, if_true] at hm hL ⊢
    have := oins_ok (k := 0) h (by decide) (by decide) rfl u2 (Nat.zero_le _) hm hL (by onop) (by onop)
      (fun _ => by rw [hu]; exact hg rfl)
    simpa using this
  · simp only [lvLoad, show ((3#32 : BitVec 32) = 1#32) = False by decide,
      show ((3#32 : BitVec 32) = 2#32) = False by decide, if_false, if_true] at hm hL ⊢
    have := oins_ok (k := 2) h (by decide) (by decide) rfl (by decide) (by decide) hm hL (by onop)
      (by onop) (by onop)
    simpa using this
  · obtain ⟨p1, p2, -⟩ := eff_prop e.nics
    simp only [lvLoad, show ((4#32 : BitVec 32) = 1#32) = False by decide,
      show ((4#32 : BitVec 32) = 2#32) = False by decide, show ((4#32 : BitVec 32) = 3#32) = False by decide,
      if_false, if_true] at hm hL ⊢
    split
    · simp only [ee_ins, *, if_true] at hm hL ⊢
      have := oins_ok (k := lvW 4#32) h (by decide) (by decide) rfl p1 (by decide) hm hL (by onop)
        (by onop) (by onop)
      simpa [lvW] using this
    · simp only [*, if_false] at hm hL ⊢
      have := oins_ok (k := lvW 4#32) h.bump (by decide) (by decide) rfl p2 (by decide) hm hL
        (by onop) (by onop) (by onop) (hp := fun _ => Nat.lt_succ_of_le (u16l_le _))
      simpa [lvW, Op.GET_PROP] using this

theorem ppp_eff_call : ∀ m : Fin 256, effOf 36 [BitVec.ofNat 8 m.val] = (m.val + 1, 1) := by
  decide +kernel

theorem ppp_pn_lt {n : Nat} : propName n ⊢ ⌜n < 4096⌝ := by
  unfold propName
  iintro ⟨%a, %ha, -⟩; ipureintro; exact ha

theorem ppp_lvPN_prop {i : Nat} : propName i ⊢ lvPN 4#32 i := by
  unfold lvPN; iintro H; iright; iexact H

theorem ppp_lvPN_ne {kd : BitVec 32} {i : Nat} (h : kd ≠ 4#32) : ⊢ lvPN kd i := by
  unfold lvPN; ileft; ipureintro; exact h

/-- The lvalue argument `((i << 32) | (kd & 7))` of `load_lv`. -/
theorem ppp_pack {kd : BitVec 32} {i : Nat} (hk : kd = 0#32 ∨ kd = 1#32 ∨ kd = 2#32 ∨ kd = 3#32 ∨ kd = 4#32)
    (hi : i < 2 ^ 16) (r5 r12 : BitVec 64) (h5 : r5.setWidth 32 = BitVec.ofNat 32 i)
    (h12 : r12.setWidth 32 = kd) :
    let v := ((r12.setWidth 32 &&& 7#32).setWidth 64 ||| r5 <<< 32)
    v.extractLsb' 0 32 = kd ∧ v.extractLsb' 32 32 = BitVec.ofNat 32 i := by
  intro v
  constructor
  · have : r12.setWidth 32 &&& 7#32 = r12.setWidth 32 := by
      rw [h12]; rcases hk with h | h | h | h | h <;> subst h <;> decide
    simp only [v]; rw [← h12, ← this]; bv_decide
  · simp only [v]; rw [← h5]; bv_decide

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

section llv
variable [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `load_lv(c, lv)` from the body. -/
theorem pp_llv {e : Em} {kd : BitVec 32} {i : Nat} (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x4023e0#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!)
    (hk : (f .GPR)[6]!.extractLsb' 0 32 = kd)
    (hi : (f .GPR)[6]!.extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hok : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ ppLo G0 n -∗
      rtWorld -∗ cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗
      (∀ f2, ⌜ppRet f f2 a G0 ∧ ExprOk e0 (lvLoad e kd i) opn 1⌝ -∗ ppLo G0 n -∗ rtWorld -∗
        cpVarsF fa -∗ pStX G0[7]! src bs s (lvLoad e kd i) ls -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hpn Lo HW HV HPs K
  have hm : 241 ≤ ppS n - 32 := by unfold ppS at *; omega
  have hG := pp_G hn hsl
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 241 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := load_lv_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e) (kd := kd) (i := i)
    hcfg' hrip' rfl (by rw [h4']; bv_omega) (by rw [h4']; bv_omega)
    (by rw [hk' 6 (by decide)]; exact hk) (by rw [hk' 6 (by decide)]; exact hi) hlv.1
    (fun h => by have := hok.2.2.1; subst h; simp [lvW] at this; omega)
    (fun h => by have := hok.2.2.1; subst h; simp [lvW] at this; omega)
  rw [h4', hk' 7 (by decide), h7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1928) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ Hpn Hcs HV Hsp HW Hfs HE Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨Hsp, HW, HV, Hfs, HE, Hcs⟩ Hr
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 241)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨⟨hcfg2, hrip2, ?_, ?_⟩, ppp_lvLoad_ok hok hlv hb1.2 hb1.1⟩ Lo HW HV
    [HT Hfs HE Hcs Hlc]
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]
  · rw [lvLoad_nl]; isplitl [HT]; · iexact HT
    isplitl [Hfs]; · iexact Hfs
    isplitl [HE]; · iexact HE
    isplitl [Hcs]; · iexact Hcs
    iexact Hlc

end llv

section pn
variable [SafeJIT.Holds SafeJIT.X86.Sep.prop_name_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `prop_name(c)` from the body. -/
theorem pp_pn (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {a : Addr}
    (hc : (a, 0x401d70#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ppLo G0 n -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ cTkX G0[7]! src bs -∗
      (∀ f2 idx, ⌜ppRet f f2 a G0 ∧ (f2 .GPR)[0]! = BitVec.ofNat 64 idx ∧ idx < 4096⌝ -∗
        □ propName idx -∗ ppLo G0 n -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ cTkX G0[7]! src bs -∗
        WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc Lo HW HGl HV HT K
  have hm : 246 ≤ ppS n - 32 := by unfold ppS at *; omega
  have hG := pp_G hn hsl
  ihave ⟨HPo, HGc⟩ := ol_props $$ HGl
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 246 hm hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := prop_name_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs)
    hcfg' hrip' rfl (by rw [h4']; bv_omega) (by rw [h4']; bv_omega) hbs hsrc
  rw [h4', hk' 7 (by decide), h7] at M
  ihave Hsp := slots_mv (b := G0[4]! - 128 - 1968) (by bv_omega) $$ Hsp
  iapply M $$ HC HΦ Hsrc Hsp HW HPo HV HT Hr
  iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%idx, %hidx, #Hpn, Hsp, HW, HPo, HV, HT⟩ Hr
  ihave %hlt := ppp_pn_lt $$ Hpn
  ihave HGl := HGc $$ HPo
  ihave Hsp := slots_mv (b := G0[4]! - 128 - BitVec.ofNat 64 (8 * 246)) (by bv_omega) $$ Hsp
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %idx %⟨⟨hcfg2, hrip2, ?_, ?_⟩, hidx, hlt⟩ Hpn Lo HW HGl HV HT
  · rw [hsp2]; bv_omega
  · intro j hj
    rw [hcs2 j hj, hk' j (by rintro rfl; simp at hj)]

end pn

end

end SafeJIT.X86.Sep
