import SafeJIT.X86.Jit.XOpObjNew
import SafeJIT.X86.Jit.XPtrVs

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xo_ex_NA {pc : Nat} {i : JIn} {s : JS} {st es : List (BitVec 64)}
    (hu : i.fc.u16 (pc + 1) = es.length) :
    (jexec (genInsn pc Sep.Op.NEW_ARRAY ((st ++ es).length : Int)) i s).2 =
      (jexec (LEA RDI R_SLOTS ((i.fc.nlocals + (st.length : Int)) * 8) >>= fun _ =>
        LI RSI (es.length : Int) >>= fun _ =>
        callHelper H_NEW_ARRAY >>= fun _ => storeStack RAX (st.length : Int) AT_UNKNOWN) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  simp only [genInsn, genNewArray, jexec_bind, hrd]
  simp +decide [hu, stackOff, jexec_bind, hrd, jexec_map]

section
variable [G : EngineGS] [HG : HeapGS]

/-- `lea rdi, [r_slots + off]`. -/
theorem vsm2_ptr_lea {ε : XJEnv} {I : Regs → Prop} {s : JS} {R : IP} {A : Regs → Prop} {off : Int}
    (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31) (hI : XFr [RDI] I) (hA : XFr [RDI] A) :
    XPTr ε I s (LEA RDI R_SLOTS off) R A (fun g => A g ∧ (g .GPR)[RDI]! = ε.a + BitVec.ofInt 64 off) := by
  refine ⟨emitB 0 1 0x8d RDI true R_SLOTS off, by simp [LEA, jexec_emit], by simp [emitB],
    fun E Φ f n hj hfit hr hrip hAf => ?_⟩
  iintro #Hc HR HK
  iapply (xo_wp_lea (r := RDI) (base := R_SLOTS) (off := off) (by decide) (by decide) (by decide) ho1 ho2
    hj hfit hr.1.1 hrip) $$ Hc
  iintro !> %f1 %hp1
  obtain ⟨hcf1, hrip1, hg1, -⟩ := hp1
  obtain ⟨hr1, F⟩ := xb_finI (rs := [RDI]) hr hcf1 hg1
    (fun x _ hn => vector_set!_getElem!_ne _ _ _ _ (by intro h; subst h; simp [RDI] at hn)) hI (by decide)
  iapply HK $$ %f1 %⟨hr1, hrip1, hA _ _ F hAf, by
    rw [hg1, vector_set!_getElem!_self _ _ _ (by decide), hr.1.2.2.1]⟩ HR

section

/-- Take the top entries `es` of the stack as bytes, and borrow native stack, world and join
state for a runtime call. -/
theorem vsm2_resM_rtE {ε : XJEnv} {Φ : Byte → IP} {ls st es : List (BitVec 64)} {W : Nat}
    (hW : W + 8 ≤ xjW ε) :
    xjResM ε Φ ls (st ++ es) ⊢ □ ([∗list] v ∈ es, valOk v) ∗
      bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es) ∗
      slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W ∗ slots (ε.sp - 64#64) 1 ∗
      rtWorld ∗ joinSt ε.nj ∗
      (bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es) -∗
        slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
        joinSt ε.nj -∗ xjResM ε Φ ls st) := by
  unfold xjResM xjRes0 xjStk
  iintro ⟨⟨%hN, Hra, Hsv, Hpad, Hs, F0, F8, F16, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩, F24⟩
  generalize xjW ε = M at hW ⊢
  have e : M - 7 = (M - 8 - W) + (W + 1) := by omega
  have hsp := ε.sp.isLt
  have a1 : ε.sp - 64#64 - BitVec.ofNat 64 (8 * W) =
      ε.sp - BitVec.ofNat 64 (8 * M) + BitVec.ofNat 64 (8 * (M - 8 - W)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have a2 : ε.sp - 64#64 = ε.sp - 64#64 - BitVec.ofNat 64 (8 * W) + BitVec.ofNat 64 (8 * W) := by
    bv_omega
  rw [e]
  ihave ⟨Hs1, Hs2⟩ := (slots_split (M - 8 - W) (W + 1) a1).1 $$ Hs
  ihave ⟨Hs2, Hs3⟩ := (slots_split W 1 a2).1 $$ Hs2
  rw [← List.append_assoc]
  ihave ⟨Hv, He⟩ := (vstk_split (ls ++ st) es (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (by simp)).1 $$ Hv
  ihave ⟨He, #Hes⟩ := vstk_valOk es _ $$ He
  ihave He := vstk_bytes es _ $$ He
  iframe Hes He Hs2 Hs3 HW HJ
  iintro He Hs2 Hs3 HW HJ
  ihave Hs2 := (slots_split W 1 a2).2 $$ [Hs2 Hs3]
  · isplitl [Hs2]; · iexact Hs2
    iexact Hs3
  ihave Hs := (slots_split (M - 8 - W) (W + 1) a1).2 $$ [Hs1 Hs2]
  · isplitl [Hs1]; · iexact Hs1
    iexact Hs2
  simp only [List.length_append] at hN ⊢
  ihave He := bytes_slots es.length _ (wordsBytes es) (wordsBytes_length es) $$ He
  ihave Hsl := (slots_split (a := ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)))
    (b := ε.a + BitVec.ofNat 64 (8 * (ls.length + (st.length + es.length)))) es.length
    (ε.N - (ls.length + (st.length + es.length)))
    (by rw [show 8 * (ls.length + (st.length + es.length)) = 8 * (ls.length + st.length) + 8 * es.length
      by omega, BitVec.ofNat_add, BitVec.add_assoc])).2 $$ [He Hsl]
  · iframe
  rw [show es.length + (ε.N - (ls.length + (st.length + es.length))) = ε.N - (ls.length + st.length) by omega]
  isplitr [F24]
  · isplitl []; · ipureintro; omega
    iframe Hra Hsv Hpad Hs F0 F8 F16 Hv Hsl HK
    simp only [vmWorld]
    iframe HW HG HJ HD
  · iexact F24

end
section
set_option maxRecDepth 100000

/-- **A call of the runtime helper `h`** (after spilling the register locals) lending it the
resources `Q` split off the frame's resources (`hR`, with the native stack, world and join state)
and closing them with `Q3` from its post. -/
theorem vsm2_wp_rtCallG {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st st2 : List (BitVec 64)} {n h W : Nat}
    {Q Q3 : IP} {P : BitVec 64 → Prop} (hh : h < 11) (hW : W + 8 ≤ xjW ε)
    (hspec : ∀ g : Regs, Cfg g → g .RIP = xjHelperFn h → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * W ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + (xjHelperB ε.i h).length))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + (xjHelperB ε.i h).length)) (.own 1) rwPerm (g .GPR)
          (fun f' => iprop(□ valOk (f' .GPR)[0]! ∗ ⌜P (f' .GPR)[0]!⌝ ∗ Q3 ∗
            slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗ joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }})
    (hR : xjResM ε Φ ls st ⊢ Q ∗ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W ∗ slots (ε.sp - 64#64) 1 ∗
      rtWorld ∗ joinSt ε.nj ∗
      (Q3 -∗ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
        joinSt ε.nj -∗ xjResM ε Φ ls st2))
    (hr : XRegsOk ε f ls) (hls : ls.length = ε.i.fc.nlocals) (hrip : f .RIP = jpc ε.B n)
    (hs : JSeg (compile ε.i).buf n (xjHelperB ε.i h)) :
    ⊢ xjCtx ε Φ -∗ xjRes ε Φ ls st -∗
      ▷ (∀ f', ⌜XRegsOk ε f' ls ∧ (∀ r ∈ calleeSaved, (f' .GPR)[r]! = (f .GPR)[r]!) ∧
          f' .RIP = jpc ε.B (n + (xjHelperB ε.i h).length) ∧ P (f' .GPR)[0]!⌝ -∗ □ valOk (f' .GPR)[0]! -∗
        xjRes ε Φ ls st2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; ε.msk {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  iintro #Hx R K
  have hsl := hs.left
  have hsc := hs.right
  have eL : n + (xjHelperB ε.i h).length = n + (spillB 0 (xjNl ε.i)).length + 7 := by
    simp [xjHelperB]; omega
  iapply (xwp_spill hr hls hrip hsl) $$ Hx R
  iintro %f1 %hf1 R #Hl
  obtain ⟨hcf1, hrip1, hg1, -⟩ := hf1
  unfold xjCtx
  icases Hx with ⟨%hc, #Hc, -, #HC, #HΦ, -⟩
  obtain ⟨hin, hfit, -, -, -, -, h16, hk, hnj, -, -⟩ := hc
  ihave ⟨%hpm, #Ht⟩ := xj_rtCtx_helper h hh $$ HC
  ihave ⟨HQ, Hl', Hra, HW, HJ, Hb⟩ := hR $$ R
  have h4 : (f1 .GPR)[4]! = ε.sp - 56#64 := by rw [hg1]; exact hr.1.2.1
  have e64 : (f1 .GPR)[4]! - 8 = ε.sp - 64#64 := by rw [h4]; bv_omega
  ihave ⟨⟨%w, Hra⟩, -⟩ := slots_succ.1 $$ Hra
  ihave Hra : bytesAt ((f1 .GPR)[4]! - 8) rwPerm (qword w) $$ [Hra]
  · rw [e64]; iapply xj_pts_qword.1 $$ Hra
  iapply (wp_jcall (v := xjHelperFn h) (w := w) hh hsc hfit hcf1 hrip1 hpm) $$ Hc Ht Hra
  iintro !> Hra %g %hg
  obtain ⟨hgc, hgr, hgg, -⟩ := hg
  have hgg' : g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) := by rw [hgg, e64, hg1]; rfl
  have hg4 : (g .GPR)[4]! = ε.sp - 64#64 := by
    rw [hgg']; exact vector_set!_getElem!_self _ _ _ (by decide)
  iapply (hspec g hgc hgr hgg' (by rw [hg4]; bv_omega) (by rw [hg4]; bv_omega) hnj)
    $$ HC HΦ HQ [Hl'] HW HJ [Hra]
  · rw [hg4]; iexact Hl'
  · rw [hg4, ← e64, eL]; iexact Hra
  iintro %f' %hret ⟨#Hv, %hP, HQ3, Hl', HW, HJ⟩ Hra
  obtain ⟨hc', hrip', hsp', hcs⟩ := hret
  have hcs' : ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]! := fun i hi => by
    rw [hcs i hi, hgg']
    exact vector_set!_getElem!_ne _ _ _ _ (by simp [calleeSaved] at hi; simp only [RSP]; omega)
  have hr' : XRegsOk ε f' ls := by
    obtain ⟨⟨-, -, h3, h5⟩, hlo⟩ := hr
    refine ⟨⟨hc', ?_, ?_, ?_⟩, hlo.agree fun r h1 h2 => hcs' r ?_⟩
    · show (f' .GPR)[4]! = _; rw [hsp', hg4]; bv_omega
    · rw [← h3]; exact hcs' 3 (by decide)
    · rw [← h5]; exact hcs' 5 (by decide)
    · simp [calleeSaved]; omega
  iapply K $$ %f' %⟨hr', hcs', by rw [hrip', eL], hP⟩ Hv
  unfold xjRes
  iexists ls
  isplitl []; · ipureintro; exact ⟨rfl, fun _ _ => rfl⟩
  isplitr []
  · iapply Hb $$ HQ3 [Hl'] [Hra] HW HJ
    · rw [hg4]; iexact Hl'
    · iapply (slots_of_ptsN (w := jpc ε.B (n + (spillB 0 (xjNl ε.i)).length + 7)))
      rw [← hg4]; rw [eL] at *; iapply xj_pts_qword.2 $$ Hra
  · iexact Hl

theorem xo_na_hspec [SafeJIT.Holds rt_new_array_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ra : Addr}
    {D : Addr} {es : List (BitVec 64)} (hD : (f .GPR)[RDI]! = D)
    (hn : (f .GPR)[RSI]!.setWidth 32 = BitVec.ofNat 32 es.length) (hes : es.length ≤ 100000000) :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn H_NEW_ARRAY → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * 22 ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗
        iprop(□ ([∗list] v ∈ es, valOk v) ∗ bytesQ D (.own 1) rwPerm (wordsBytes es)) -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 22)) 22 -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword ra) -∗
        retK ε.msk Φ (g .GPR)[4]! ra (.own 1) rwPerm (g .GPR) (fun f' => iprop(
          □ valOk (f' .GPR)[0]! ∗ ⌜(fun _ => True) (f' .GPR)[0]!⌝ ∗ bytesQ D (.own 1) rwPerm (wordsBytes es) ∗
          slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 22)) 22 ∗ rtWorld ∗ joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have h7 : (g .GPR)[7]! = D := by rw [hg, xb_set_ne _ _ _ _ (by decide)]; exact hD
  have h6 : (g .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 es.length := by
    rw [hg, xb_set_ne _ _ _ _ (by decide)]; exact hn
  have M := rt_new_array_spec (E := ε.msk) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) (ps := rwPerm) (dq := .own 1) (vs := es) hcfg (by rw [hrip]; rfl) rfl rfl hes h6
  rw [h7] at M; rw [show BitVec.ofNat 64 (8 * 22) = 176#64 from rfl]
  iintro #HC #HΦ ⟨#Hes, Hb⟩ Hs HW HJ Hra HK
  iapply M $$ HC HΦ Hes Hs HW Hb Hra
  iintro %f' %hret ⟨%p, %hp, #Ho, Hb, Hs, HW⟩ Hra
  iapply HK $$ %f' %hret [Hb Hs HW HJ] Hra
  isplitr
  · rw [hp]; imodintro; iapply objAt_valOk $$ Ho
  isplitr
  · ipureintro; trivial
  iframe

section
variable [SafeJIT.Holds rt_new_array_spec.Stmt]

-- `NEW_ARRAY n` (nothing pending): `rt_new_array(&stack[|st|], n)`, pushing the new array.
spec_holds xwp_NEW_ARRAY := by
  rw [xo_ex_NA hu] at hc ⊢
  iintro #Hx HKF Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := vsm2_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  have hfc : ε.i.fc = ε.fi.fc := hin.1
  have hlen := hin.2.2.2.2.2.2.2
  have hlt : ls.length + st.length < ε.N := by rw [hfc] at hls hms1; omega
  have hle : ls.length + st.length + es.length ≤ ε.N := by rw [hfc] at hls hms; omega
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  generalize ho : ((ε.i.fc.nlocals : Int) + (st.length : Int)) * 8 = off at hc ⊢
  have o1 : -2 ^ 31 ≤ off := by omega
  have o2 : off < 2 ^ 31 := by omega
  have hoff : ε.a + BitVec.ofInt 64 off = ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    congr 1; rw [← ho, hls]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  have hesv : (0 : Int) ≤ (es.length : Int) ∧ (es.length : Int) ≤ 0xffffffff := by omega
  -- the arguments
  have hapre : XAp (LEA RDI R_SLOTS off >>= fun _ => LI RSI (es.length : Int)) :=
    XAp.bind (xap_emit 0 1 0x8d RDI true R_SLOTS off) fun _ => xap_LI _ _
  have T : XPTr ε (fun g => XLocOk g ls) s (LEA RDI R_SLOTS off >>= fun _ => LI RSI (es.length : Int))
      (xjRes ε Φ ls (st ++ es)) (fun _ => True)
      (fun g => (True ∧ (g .GPR)[RDI]! = ε.a + BitVec.ofInt 64 off) ∧
        (g .GPR)[RSI]! = BitVec.ofInt 64 (es.length : Int)) :=
    vsm2_ptr_bind (vsm2_ptr_lea (A := fun _ => True) o1 o2 (XLocOk.fr (by simp [RDI])) (fun _ _ _ _ => trivial))
      (vsm2_ptr_LI_RSI (A := fun g => True ∧ (g .GPR)[RDI]! = ε.a + BitVec.ofInt 64 off) (by omega)
        (XLocOk.fr (by simp [RSI])) (fun f g hfg h => ⟨trivial, (hfg RDI (by decide) (by decide)).trans h.2⟩))
  have htk : XTk (LEA RDI R_SLOTS off >>= fun _ => LI RSI (es.length : Int)) :=
    XTk.bind (xtk_emit 0 1 0x8d RDI true R_SLOTS off) fun _ => xtk_LI _ _
  have ex : (jexec (LEA RDI R_SLOTS off >>= fun _ => LI RSI (es.length : Int) >>= fun _ =>
      callHelper H_NEW_ARRAY >>= fun _ => storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s).2 =
      (jexec ((LEA RDI R_SLOTS off >>= fun _ => LI RSI (es.length : Int)) >>= fun _ =>
        callHelper H_NEW_ARRAY >>= fun _ => storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s).2 := by
    simp only [jexec_bind]
  rw [ex] at hc ⊢
  obtain ⟨c1, c23⟩ := XCF.bind hapre (fun _ => XAp.bind (xap_callHelper _) fun _ => xap_storeStack _ _ _) hc
  obtain ⟨c2, c3⟩ := XCF.bind (xap_callHelper _) (fun _ => xap_storeStack _ _ _) c23
  rw [jexec_bind, jexec_bind]
  generalize hs1 : (jexec (LEA RDI R_SLOTS off >>= fun _ => LI RSI (es.length : Int)) ε.i s).2 = s1
    at c1 c2 c3 ⊢
  have x1 : XExt s s1 := hs1 ▸ hapre ε.i s
  have k1 : xbTys s1 = xbTys s := hs1 ▸ htk ε.i s
  have k2 : xbTys (jexec (callHelper H_NEW_ARRAY) ε.i s1).2 = xbTys s1 := xtk_callHelper _ ε.i s1
  have x2 := xap_callHelper H_NEW_ARRAY ε.i s1
  have x3 := xap_storeStack RAX (st.length : Int) AT_UNKNOWN ε.i (jexec (callHelper H_NEW_ARRAY) ε.i s1).2
  generalize hs2 : (jexec (callHelper H_NEW_ARRAY) ε.i s1).2 = s2 at c2 c3 k2 x2 x3 ⊢
  have hs1B : XStB s1 := x1.stB hs.stB
  have hs2B : XStB s2 := x2.stB hs1B
  have e2 : s2 = { s1 with buf := s1.buf ++ xjHelperB ε.i H_NEW_ARRAY } := by
    rw [← hs2]; exact congrArg Prod.snd (jexec_callHelper H_NEW_ARRAY ε.i hin.2.2.2.1 s1)
  have hj2 : JSeg (compile ε.i).buf s1.buf.length (xjHelperB ε.i H_NEW_ARRAY) :=
    c2.seg (by rw [e2]) (by rw [e2]) (by rw [e2]) hs1B (List.ne_nil_of_length_pos (by simp [xjHelperB]))
  have hl2 : s2.buf.length = s1.buf.length + (xjHelperB ε.i H_NEW_ARRAY).length := by rw [e2]; simp
  have T1 := vsm2_ptr_run (q := q) (E := ε.msk) (Φ := Φ) T (by rw [hs1]; exact c1) hs.stB hfit
    (XRk.of_regs hr) hrip trivial
  rw [hs1] at T1
  iapply T1 $$ Hc HR
  iintro %f1 %⟨hr1, hrip1, ⟨-, hD1⟩, hS1⟩ HR
  rw [hoff] at hD1
  iapply (vsm2_wp_rtCallG (ε := ε) (Φ := Φ) (f := f1) (ls := ls) (st := st ++ es) (st2 := st)
    (n := s1.buf.length) (h := H_NEW_ARRAY) (W := 22)
    (Q := iprop(□ ([∗list] v ∈ es, valOk v) ∗
      bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es)))
    (Q3 := bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es))
    (P := fun _ => True) (by decide) (by unfold xjW vcW vcR <;> omega)
    (xo_na_hspec hD1 (by rw [hS1]; apply BitVec.eq_of_toNat_eq; simp <;> omega) (by omega)) ?_
    hr1.regs hls hrip1 hj2) $$ Hx HR
  · iintro HR
    ihave ⟨#Hes, Hb, Hl, Hra, HW, HJ, Hcl⟩ := vsm2_resM_rtE (W := 22) (by unfold xjW vcW vcR; omega) $$ HR
    isplitl [Hb]
    · isplitr; · iexact Hes
      iexact Hb
    iframe
  iintro !> %f2 %⟨hr2, -, hrip2, -⟩ #Hv HR
  iapply (vsm2_wp_storeLe (r := RAX) (k := st.length) (t := AT_UNKNOWN) (by decide) (le_refl _) hlt
    hls hN (by rw [(xtk_storeStackPre k2 k1).2]; exact hvf) c3 hs2B hfit hr2 (by rw [hrip2, hl2])) $$ Hc [] HR
  · imodintro; simp only [RAX]; iexact Hv
  iintro %g %⟨hrg, hripg⟩ HR
  have hst' : (jexec (storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s2).2 = { s2 with
      buf := (jexec (storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s2).2.buf,
      stype := s2.stype.set st.length AT_UNKNOWN, ssrc := s2.ssrc.set st.length (-1) } := by
    simp [storeStack, stackOff, jexec_bind, (xtk_storeStackPre k2 k1).2, hvf]
  ihave Hty := xb_ty_pop st.length $$ Hty
  rw [List.take_left' rfl]
  ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st) (k2.trans k1)) $$ Hty
  ihave Hty := xo_ty_store (s' := (jexec (storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s2).2)
    (k := st.length) (t := AT_UNKNOWN) (v := (f2 .GPR)[RAX]!) (le_refl _)
    (by rw [hst']) (by rw [hst']) (by rw [hst']) $$ [Hty]
  · isplitl [Hty]
    · iexact Hty
    · rw [show AT_UNKNOWN = 0 from rfl]; iapply xo_tyV0
  rw [List.take_of_length_le (le_refl _)] at *
  unfold xjKF
  iapply HKF $$ %g %ls %_ %⟨hrg, hripg, hls, by simp⟩ Hty HR
  inext; iexact HVC

end
end
end
end SafeJIT.X86.Jit
