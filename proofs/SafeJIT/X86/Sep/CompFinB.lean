/-
`finish_function`: the heap object built from the frozen `FnState`.
-/
import SafeJIT.X86.Sep.CompFinLemmas

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The function `finish_function` publishes, with feedback buffer `b`. -/
abbrev xffFi (e : Em) (np : Nat) (cs : List (BitVec 64)) (pc pk pd pt ip : Addr) (ns : List Nat)
    (b : Addr) : FnInfo := ⟨e.fc, np, cs, e.tgt, pc, pk, pd, pt, b, ip, ns⟩

set_option maxHeartbeats 4000000 in
/-- The fields of the function object, frozen, give its `objRest` and `objBody` (given the
feedback buffer). -/
theorem xff_wands {p nm : Addr} {pn : Perm} {sn : List Byte} {np : Nat} {e : Em}
    {cs : List (BitVec 64)} {pc pk pd pt ip : Addr} {ns : List Nat} {icap : Nat}
    (hwf : e.fc.CodeWF ∧ e.fc.WalkWF ∧ e.fc.TgtWF e.tgt) (hnp : np ≤ e.nlocals)
    (hn : e.nconsts = cs.length) (hcs : cs.length ≤ 65535) (htl : e.tgt.length = e.code.length)
    (hpk : pk.toNat % 8 = 0) (hpd : pd.toNat % 2 = 0) (hns : ns.length < 2 ^ 16)
    (hip : ip.toNat % 8 = 0)
    (hics : ∀ q, 0 ≤ e.fc.depthAt q → (e.fc.byte q = Op.GET_PROP ∨ e.fc.byte q = Op.SET_PROP) →
      e.fc.u16 (q + 1) < ns.length)
    (hsn : pn.r = true ∧ nm ≠ 0 ∧ sn.length < 2 ^ 32) :
    ⊢ ptsN (p + 8#64) .discard rwPerm 8 nm -∗ □ cstrQ nm .discard pn sn -∗
      ptsN (p + 16#64) .discard rwPerm 4 (BitVec.ofNat 32 np) -∗
      ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.nlocals) -∗
      ptsN (p + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 (e.maxSp + 1)) -∗
      ptsN (p + 32#64) .discard rwPerm 8 pc -∗
      ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 e.code.length) -∗
      ptsN (p + 48#64) .discard rwPerm 8 pk -∗
      ptsN (p + 56#64) .discard rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      ptsN (p + 64#64) .discard rwPerm 8 pd -∗
      ptsN (p + 72#64) .discard rwPerm 8 pt -∗
      ptsN (p + 120#64) .discard rwPerm 8 ip -∗
      ptsN (p + 128#64) .discard rwPerm 4 (BitVec.ofNat 32 ns.length) -∗
      bytesQ pc .discard rwPerm e.code -∗ bytesQ pk .discard rwPerm (wordsBytes cs) -∗
      bytesQ pd .discard rwPerm (halfsBytes e.depth) -∗ bytesQ pt .discard rwPerm e.tgt -∗
      □ ([∗list] n ∈ ns, propName n) -∗ □ ([∗list] c ∈ cs, valOk c) -∗
      (∃ w : BitVec 32, ptsN (p + 88#64) (.own 1) rwPerm 4 w) -∗
      (∃ w : BitVec 32, ptsN (p + 92#64) (.own 1) rwPerm 4 w) -∗
      (∃ w : BitVec 32, ptsN (p + 96#64) (.own 1) rwPerm 4 w) -∗
      ptsN (p + 104#64) (.own 1) rwPerm 8 0#64 -∗
      (∃ w : BitVec 8, ptsN (p + 112#64) (.own 1) rwPerm 1 w) -∗
      gbuf ip (24 * icap) (icsBytes ns) -∗
      (∀ b, ptsN (p + 80#64) .discard rwPerm 8 b -∗
          objRest p (.fn (xffFi e np cs pc pk pd pt ip ns b))) ∗
        (∀ b, bytesQ b (.own 1) rwPerm (List.replicate e.code.length 0) -∗
          objBody p (.fn (xffFi e np cs pc pk pd pt ip ns b))) := by
  iintro #P8 #Hsn #P16 #P20 #P24 #P32 #P40 #P48 #P56 #P64 #P72 #P120 #P128 #Bc #Bk #Bd #Bt
    #Hpn #Hvs ⟨%t88, P88⟩ ⟨%t92, P92⟩ ⟨%t96, P96⟩ P104 ⟨%t112, P112⟩ Bi
  isplitl []
  · iintro %b #P80
    simp only [objRest]
    isplitl []
    · unfold nameAt; iexists nm, pn, sn; iframe P8 Hsn; ipureintro; exact hsn
    isplitl []
    · unfold fnRo
      isplitl []
      · ipureintro
        exact ⟨hwf.1, hnp, hn.symm, htl, hpk, hpd, hwf.2.1, hwf.2.2, Nat.le_add_left _ _,
          by show e.nconsts ≤ 65535; omega⟩
      simp only [Em.fc, FnCode.len, hn]
      iframe P16 P20 P24 P32 P40 P48 P56 P64 P72 P80 Bc Bk Bd Bt P120
    · unfold fnIcRo
      isplitl []
      · ipureintro; exact ⟨hns, hip, hics⟩
      iframe P120 P128; imodintro; iexact Hpn
  · iintro %b HB
    simp only [objBody, fnBody]
    isplitr [Bi]
    rotate_left
    · iapply fnIcs_of_cells; iapply xff_gbuf_ics $$ Bi
    iexists (List.replicate e.code.length 0), t88, t92, t96, 0#64, t112
    isplitl []
    · ipureintro; simp [Em.fc, FnCode.len]
    iframe HB P88 P92 P96 P104
    isplitl []
    · unfold jitOk; ileft; ipureintro; rfl
    iframe P112
    imodintro; iexact Hvs

end main

end SafeJIT.X86.Sep
