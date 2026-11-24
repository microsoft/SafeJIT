import SafeJIT.X86.Jit.XOpElemGen
import SafeJIT.X86.Jit.Intf.XOps2
import SafeJIT.X86.Sep.Intf.NewObject
import SafeJIT.X86.Sep.Intf.Array
import SafeJIT.Sep.Model.InterpProp

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xo_ex_NO {pc : Nat} {d : Int} {i : JIn} {s : JS} (hop : i.fc.byte pc = Sep.Op.NEW_OBJECT) :
    (jexec (genInsn pc Sep.Op.NEW_OBJECT d) i s).2 =
      (jexec (callHelper H_NEW_OBJECT >>= fun _ => storeStack RAX d AT_UNKNOWN) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  simp only [genInsn, jexec_bind, hrd]
  simp +decide [genObjOp, hop, jexec_bind, hrd, jexec_map]

/-- **An emitted `LEA r, base, off`** (`lea r, [base + off]`), as a cycle obligation. -/
theorem xo_lea_stepS {μ : Mem} {os : OS} {B : Addr} {C : List Byte} {n r base : Nat} {off : Int}
    {f : Regs} (hr : r < 16) (hb : base < 16) (hb4 : base % 8 ≠ 4) (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31)
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n (emitB 0 1 0x8d r true base off))
    (hcfg : Cfg f) (hrip : f .RIP = jpc B n) :
    StepS f μ os fun f' μ' => μ' = μ ∧ jldPost f f' (jpc B (n + (emitB 0 1 0x8d r true base off).length)) r
      ((f .GPR)[base]! + BitVec.ofInt 64 off) := by
  rw [emitB_mem 0x8d r base off hr hb (by decide) hb4] at hs ⊢
  have F := fun k (hk : k < 3) => jseg_fetch1 hc hfit hs (k := k) (by simp; omega)
  have htx : TextPC (jpc B n) := jpc_textPC hfit (by have := hs.le; simp at this; omega)
  rcases modOf_cases base off with ⟨h0, rfl, h5⟩ | ⟨h1, o1, o2⟩ | h2
  · obtain ⟨hx, hm, hrr, hbm, hb4', hb5', hx0, -, -⟩ :=
      rexW_modrm_facts ⟨r, hr⟩ ⟨base, hb⟩ ⟨0, by decide⟩
    simp only [h0] at hbm hb4' hb5' hm hrr F ⊢
    refine stepS_cycle (not_atSyscall_of hrip (by simpa using (F 0 (by omega)).1) hx0)
      (fun orc => cycle_lea_r64_m0 f _ orc hcfg hrip htx _ hx _ hbm (mt hb4'.1 hb4) (mt hb5'.1 h5)) ?_
    rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨μ, ?_, rfl, h1, by simpa [jpc_add] using h2, by rw [h3, hrr, hm]; simp, h4, h5, h6, h7, h8, h9⟩
    rw [h10]; simp only [jpc_one, jpc_2]
    exact serves_cons_ifetch (by simpa using (F 0 (by omega)).1) (by simpa using (F 0 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 1 (by omega)).1) (by simpa using (F 1 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 2 (by omega)).1) (by simpa using (F 2 (by omega)).2) <|
      serves_nil_self _
  · obtain ⟨hx, hm, hrr, hbm, hb4', -, hx0, -, -⟩ :=
      rexW_modrm_facts ⟨r, hr⟩ ⟨base, hb⟩ ⟨1, by decide⟩
    simp only [h1] at hbm hb4' hm hrr hs F ⊢
    have F3 := jseg_fetch1 hc hfit hs (k := 3) (by simp)
    refine stepS_cycle (not_atSyscall_of hrip (by simpa using (F 0 (by omega)).1) hx0)
      (fun orc => cycle_lea_r64_d8 f _ orc hcfg hrip htx _ hx _ hbm (mt hb4'.1 hb4) (BitVec.ofInt 8 off)) ?_
    rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨μ, ?_, rfl, h1, by simpa [jpc_add] using h2, by rw [h3, hrr, hm, sext8_ofInt off o1 o2], h4, h5, h6,
      h7, h8, h9⟩
    rw [h10]; simp only [jpc_one, jpc_2, jpc_3]
    exact serves_cons_ifetch (by simpa using (F 0 (by omega)).1) (by simpa using (F 0 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 1 (by omega)).1) (by simpa using (F 1 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 2 (by omega)).1) (by simpa using (F 2 (by omega)).2) <|
      serves_cons_ifetch (by simpa using F3.1) (by simpa using F3.2) <|
      serves_nil_self _
  · obtain ⟨hx, hm, hrr, hbm, hb4', -, hx0, -, -⟩ :=
      rexW_modrm_facts ⟨r, hr⟩ ⟨base, hb⟩ ⟨2, by decide⟩
    simp only [h2, show ((2 : Nat) = 1) = False by decide, if_false, if_true, List.append_nil]
      at hbm hb4' hm hrr hs F ⊢
    have F3 := jseg_fetch hc hfit hs (k := 3) (m := 4) (by simp [le32])
    have e3 : ∀ o : BitVec 8, (leBytes 4 fun j => ([BitVec.ofNat 8 (rexOf 1 r base), o,
        BitVec.ofNat 8 (2 <<< 6 ||| (r % 8) <<< 3 ||| base % 8)] ++
        le32 (BitVec.ofInt 32 off)).getD (3 + j) 0) = BitVec.ofInt 32 off := by
      intro o; simp only [leBytes, le32]; simp; bv_decide
    rw [e3] at F3
    refine stepS_cycle (not_atSyscall_of hrip (by simpa using (F 0 (by omega)).1) hx0)
      (fun orc => cycle_lea_r64_d32 f _ orc hcfg hrip htx _ hx _ hbm (mt hb4'.1 hb4) (BitVec.ofInt 32 off)) ?_
    rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨μ, ?_, rfl, h1, by simpa [jpc_add, le32] using h2, by rw [h3, hrr, hm, sext32_ofInt off ho1 ho2],
      h4, h5, h6, h7, h8, h9⟩
    rw [h10]; simp only [jpc_one, jpc_2, jpc_3]
    exact serves_cons_ifetch (by simpa using (F 0 (by omega)).1) (by simpa using (F 0 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 1 (by omega)).1) (by simpa using (F 1 (by omega)).2) <|
      serves_cons_ifetch (by simpa using (F 2 (by omega)).1) (by simpa using (F 2 (by omega)).2) <|
      serves_cons_ifetch F3.1 F3.2 <|
      serves_nil_self _

section
variable [G : EngineGS] [HG : HeapGS]
set_option maxRecDepth 100000

/-- **An emitted `LEA r, base, off`** in JIT code at `B`. -/
theorem xo_wp_lea {E : CoPset} {B : Addr} {C : List Byte} {n r base : Nat} {off : Int} {f : Regs}
    {Φ : Byte → IP}
    (hr : r < 16) (hb : base < 16) (hb4 : base % 8 ≠ 4) (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31)
    (hs : JSeg C n (emitB 0 1 0x8d r true base off)) (hfit : x86JitFits B C.length) (hcfg : Cfg f)
    (hrip : f .RIP = jpc B n) :
    ⊢ codeAt B C -∗
      ▷ (∀ f', ⌜jldPost f f' (jpc B (n + (emitB 0 1 0x8d r true base off).length)) r
          ((f .GPR)[base]! + BitVec.ofInt 64 off)⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} :=
  wp_step fun _ _ hc => xo_lea_stepS hr hb hb4 ho1 ho2 hc hfit hs hcfg hrip

theorem xo_globalsInv_root : globalsInv ⊢ □ shapeAt rootShapeA [] ∗ globalsInv := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %h, H1, H2, H3, #H4, #H5, H6, H7, H8⟩
  ihave ⟨#Hr, H7⟩ := shapesInv_root $$ H7
  isplitr; · iexact Hr
  iexists ns, rest, vals
  iframe; isplitr; · ipureintro; exact h
  isplit <;> iassumption

theorem xo_res_root {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} :
    xjRes ε Φ ls st ⊢ □ shapeAt rootShapeA [] ∗ xjRes ε Φ ls st := by
  iintro HR
  ihave ⟨HW, HG, Hcl⟩ := xo_res_world $$ HR
  ihave ⟨#Hr, HG⟩ := xo_globalsInv_root $$ HG
  isplitr; · iexact Hr
  iapply Hcl $$ HW HG


/-- The empty prefix. -/
theorem vsm2_xtr_pure {ε : XJEnv} {I : Regs → Prop} {q : Nat} {s : JS} {R : IP} :
    XTr ε I q s (pure () : JM Unit) R (fun _ => True) (fun _ => True) := by
  intro E Φ f _ _ _ _ _ hr hrip _
  iintro #Hc HR HK
  icases HK with ⟨-, HK⟩
  iapply HK $$ %f %⟨hr, by simpa using hrip, trivial⟩ HR

theorem xo_no_hspec [SafeJIT.Holds rt_new_object_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs}
    {ra : Addr} :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn H_NEW_OBJECT → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * 16 ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ □ shapeAt rootShapeA [] -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 16)) 16 -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword ra) -∗
        xjRtK ε Φ g ra 16 (fun _ => True) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have M := rt_new_object_spec (E := ε.msk) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) hcfg (by rw [hrip]; rfl) rfl
  iintro #HC #HΦ #Hsh Hs HW HJ Hra HK
  iapply M $$ HC HΦ Hsh Hs HW Hra
  iintro %f' %hret ⟨%p, %hp, #Ho, Hs, HW⟩ Hra
  iapply HK $$ %f' %hret [Hs HW HJ] Hra
  isplitr
  · rw [hp]; imodintro; iapply objAt_valOk $$ Ho
  isplitr
  · ipureintro; trivial
  iframe

section
variable [SafeJIT.Holds xwp_rtCall.Stmt] [SafeJIT.Holds rt_new_object_spec.Stmt]

-- `NEW_OBJECT` (nothing pending): calls `rt_new_object` and pushes the new object.
spec_holds xwp_NEW_OBJECT := by
  rw [xo_ex_NO hop] at hc ⊢
  iintro #Hx HKF Hty HR HVC
  ihave ⟨%hx, -⟩ := vsm2_ctx $$ Hx
  obtain ⟨hin, -, hNN, -⟩ := hx
  have hfc : ε.i.fc = ε.fi.fc := hin.1
  have hlt : ls.length + st.length < ε.N := by rw [hfc] at hls hms1; omega
  ihave ⟨#Hsh, HR⟩ := xo_res_root $$ HR
  rw [jexec_bind]
  iapply (vsm2_wp_callStore (s0 := s) (s1 := s) (h := H_NEW_OBJECT) (W := 16) (k := st.length)
    (t := AT_UNKNOWN) (Q := iprop(□ shapeAt rootShapeA [])) (Pv := fun _ => True) (by decide)
    (by unfold xjW vcW vcR; omega) xo_no_hspec (le_refl _) hlt
    (fun _ _ => by iintro -; rw [show AT_UNKNOWN = 0 from rfl]; iapply xo_tyV0) rfl hr hrip hls hs.stB hvf hc)
    $$ Hx Hsh HKF Hty HR HVC
end

end
end SafeJIT.X86.Jit
