/-
Shared lemmas of the emitter proofs (`xrealloc` on a growing buffer, `emitB`'s length),
and `emit_spec` from `emit_os_spec`. (`ALUI.part.0` of the old binary is inlined in the current one.)
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Jit.Intf.Emitter
import SafeJIT.X86.Sep.CompState
import SafeJIT.X86.Jit.XG.PutBuf

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section grow
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

/-- `xrealloc_gbuf` with the components of the world `xrealloc` uses instead of `rtWorld`. -/
theorem xa8_xrealloc_os {f : Regs} {os : OS} {pm : Perm} {cap n : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &xrealloc#64) (hpr' : pm'.r = true)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 n) (hn : bs.length ≤ n) (hn0 : 0 < n) (hn1 : n < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 144) 18 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ gbuf (f .GPR)[7]! cap bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        slots ((f .GPR)[4]! - 144) 18 ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗
        gbuf (f' .GPR)[0]! n bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos HS He HA Hg Hb K
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #HI, -⟩
  ihave #Hro := roImg_rt $$ HI
  ihave ⟨%rest, %hr, Ho⟩ := (show gbuf (f .GPR)[7]! cap bs ⊢ iprop(∃ rest : List Byte,
    ⌜bs.length ≤ cap ∧ cap ≤ bs.length + rest.length⌝ ∗ oldBlk (f .GPR)[7]! (bs ++ rest)) by
      unfold gbuf; exact .rfl) $$ Hg
  iapply xrealloc_spec (f := f) (os := os) (Φ := Φ) (pm := pm) (bs := bs ++ rest) hcfg hrip hpr' hpm
    $$ Ht Hro HΦ Hs Hos HS He HA Ho Hb
  iintro %f' %hc ⟨Hm, HA, Hs, Hos, HS, He⟩ Hr
  have hsz : xmSize (f .GPR)[6]! = n := by
    rw [h6]; simp only [xmSize]
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega
  rw [hsz]
  iapply K $$ %f' %hc [Hs Hos HS He HA Hm] Hr
  simp only []
  iframe Hs; iframe Hos; iframe HS; iframe He; iframe HA
  iapply xgp_gbuf_xr (n := n) hn $$ Hm

theorem xa8_gbuf_len {p : Addr} {cap : Nat} {bs : List Byte} :
    gbuf p cap bs ⊢ ⌜bs.length ≤ cap⌝ ∗ gbuf p cap bs := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  isplitr
  · ipureintro; exact hr.1
  iexists rest
  isplitr
  · ipureintro; exact hr
  iexact Ho

end grow

theorem xa8_emitB_len (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    (SafeJIT.X86.Jit.emitB pfx w opc reg mem rm disp).length ≤ 10 := by
  cases mem <;> simp only [SafeJIT.X86.Jit.emitB, SafeJIT.X86.Jit.memB, List.length_append,
    apply_ite List.length, List.length_cons, List.length_nil, Bool.not_true, Bool.not_false,
    SafeJIT.X86.Jit.le32] <;> (repeat' split) <;> omega

theorem xa8_sw8 (x : BitVec 64) (imm : Int) (h : x.setWidth 32 = BitVec.ofInt 32 imm) :
    ((x.setWidth 32).setWidth 64).setWidth 8 = BitVec.ofInt 8 imm := by
  rw [h]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have : (2 : Nat) ^ 8 ∣ 2 ^ 32 := by decide
  rw [Nat.mod_mod_of_dvd _ (by decide)]
  omega

section rtw
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
spec_holds emit_spec := by
  iintro #HR #HΦ Hs HW HB Hra P1 P2 K
  unfold rtWorld; icases HW with ⟨%os, Hos, HS, He, HA, HW⟩
  iapply emit_os_spec (os := os) hcfg hrip hpr' hpa hal hsl h7 h6 h2 h1 h8 h9 hva hvd hpfx hw hopc hreg hrm
    hd1 hd2 hl $$ HR HΦ Hs Hos HS He HA HB Hra P1 P2
  iintro %f' %hc ⟨Hs, Hos, HS, He, HA, HB, P1, P2⟩ Hr
  iapply K $$ %f' %hc [Hs Hos HS He HA HW HB P1 P2] Hr
  simp only []
  iframe Hs
  isplitl [Hos HS He HA HW]
  · iexists os; iframe Hos; iframe HS; iframe He; iframe HA; iexact HW
  iframe HB; iframe P1; iexact P2

end

end rtw

end SafeJIT.X86.Sep