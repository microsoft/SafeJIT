import SafeJITX86.Jit.XOpObjNew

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
variable [G : EngineGS]

theorem xo_ptr_LI_RSI {ε : XJEnv} {s : JS} {R : IP} {A : Regs → Prop} {v : Int}
    (hv : 0 ≤ v ∧ v ≤ 0xffffffff) (hA : XFr [RSI] A) :
    XPTr ε s (LI RSI v) R A (fun g => A g ∧ (g .GPR)[RSI]! = BitVec.ofNat 64 v.toNat) := by
  refine ⟨[0xbe, (BitVec.ofInt 32 v).extractLsb' 0 8, (BitVec.ofInt 32 v).extractLsb' 8 8,
      (BitVec.ofInt 32 v).extractLsb' 16 8, (BitVec.ofInt 32 v).extractLsb' 24 8],
    by simp [LI, hv, RSI, jexec_bind, le32], by simp, fun E Φ f n hj hfit hr hrip hAf => ?_⟩
  have hcfg := hr.1
  iintro #Hc HR HK
  xjstep Hc hj
  obtain ⟨hr', F⟩ := xb_fin' hA hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  simp only [hgpr]; xjget
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

section
variable [HG : HeapGS]

/-- Take the top entries `es` of the stack as bytes, and borrow native stack, world and join
state for a runtime call. -/
theorem xo_res_rtE {ε : XJEnv} {Φ : Byte → IP} {ls st es : List (BitVec 64)} {W : Nat}
    (hW : W + 8 ≤ xjW ε) :
    xjRes ε Φ ls (st ++ es) ⊢ □ ([∗list] v ∈ es, valOk v) ∗
      bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es) ∗
      slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W ∗ slots (ε.sp - 64#64) 1 ∗
      rtWorld ∗ joinSt ε.nj ∗
      (bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es) -∗
        slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
        joinSt ε.nj -∗ xjRes ε Φ ls st) := by
  unfold xjRes xjRes0 xjStk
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
variable [HG : HeapGS]
set_option maxRecDepth 100000

/-- `xo_wp_cpush` with the call's resources `Q`, native stack, world and join state taken from `R`,
and the remainder `Q3` of the post handed back to close the JIT resources. -/
theorem xo_wp_cpushG {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)}
    {q h W : Nat} {s1 : JS} {R Q Q3 : IP} {Q2 : Regs → IP}
    (hh : h < 11) (hW : W + 8 ≤ xjW ε)
    (hspec : ∀ g : Regs, Cfg g → g .RIP = xjHelperFn h →
      g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * W ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗
        bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (s1.buf.length + 4))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (s1.buf.length + 4)) (.own 1) rwPerm (g .GPR)
          (fun f' => iprop(Q2 f' ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗
            joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }})
    (hR : R ⊢ Q ∗ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W ∗ slots (ε.sp - 64#64) 1 ∗
      rtWorld ∗ joinSt ε.nj ∗
      (Q3 -∗ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
        joinSt ε.nj -∗ xjRes ε Φ ls st))
    (hQ2 : ∀ f2, Q2 f2 ⊢ □ valOk (f2 .GPR)[RAX]! ∗ Q3)
    (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s1.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hlt : ls.length + st.length < ε.N) (hN : 8 * ε.N ≤ 0x800000)
    (hs1B : XStB s1)
    (hc : XCF ε.i q s1 (jexec (callHelper h >>= fun _ => storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s1).2) :
    ⊢ xjCtx ε Φ -∗ R -∗
      xjKF ε Φ (jexec (callHelper h >>= fun _ => storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s1).2
        (st.length + 1) -∗
      xtyOk s1 ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  obtain ⟨c2, c3⟩ := XCF.bind (xap_callHelper _) (fun _ => xap_storeStack _ _ _) hc
  rw [jexec_bind]
  have e2 : (jexec (callHelper h) ε.i s1).2 = { s1 with buf := s1.buf ++ xjCallB h } :=
    congrArg Prod.snd (jexec_callHelper h hh ε.i s1)
  have k2 : xbTys (jexec (callHelper h) ε.i s1).2 = xbTys s1 := xtk_callHelper _ ε.i s1
  have x2 := xap_callHelper h ε.i s1
  generalize hs2 : (jexec (callHelper h) ε.i s1).2 = s2 at c2 c3 e2 k2 x2 ⊢
  have hs2B : XStB s2 := x2.stB hs1B
  have hj2 : JSeg (compile ε.i).buf s1.buf.length (xjCallB h) :=
    c2.seg (by rw [e2]) (by rw [e2]) (by rw [e2]) hs1B (by simp [xjCallB])
  have hl2 : s2.buf.length = s1.buf.length + 4 := by rw [e2]; simp [xjCallB]
  have he3 : (jexec (storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s2).2 = { s2 with
      buf := s2.buf ++ stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) RAX,
      stype := s2.stype.set st.length AT_UNKNOWN, ssrc := s2.ssrc.set st.length (-1) } := by
    simp [storeStack, stackOff, jexec_bind]
  iintro #Hx HR HKF Hty HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  ihave ⟨HQ, Hl, Hra, HW, HJ, Hcl⟩ := hR $$ HR
  iapply (xo_wp_call (ε := ε) (Φ := Φ) (h := h) (W := W) (Q := Q)
    (Q2 := Q2) hh hW hspec hr hrip hj2) $$ Hx HQ Hl Hra HW HJ
  iintro !> %f2 %⟨hr2, hrip2⟩ HQ2 Hl Hra HW HJ
  ihave ⟨#Hv, HQ3⟩ := (hQ2 f2) $$ HQ2
  ihave HR := Hcl $$ HQ3 Hl Hra HW HJ
  have hJ := c3.seg (bs := stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) RAX)
    (by rw [he3]) (by rw [he3]) (by rw [he3]) hs2B (by simp [emitB])
  iapply (xo_wp_push (r := RAX) (by decide) hls hN hlt rfl hJ hfit hr2 (by rw [hrip2, hl2])) $$ Hc Hv HR
  iintro %g %⟨hrg, hripg, -⟩ HR
  ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st) k2) $$ Hty
  ihave Hty := xo_ty_push (s' := (jexec (storeStack RAX (st.length : Int) AT_UNKNOWN) ε.i s2).2)
    (t := AT_UNKNOWN) (src := -1) (v := (f2 .GPR)[RAX]!) (by rw [he3]) (by rw [he3]) (by rw [he3])
    (fun h => absurd h (by decide)) $$ Hty []
  · imodintro; unfold xtyV; rw [if_neg (by decide)]; isplitr
    · iempintro
    ipureintro; intro h; cases h
  unfold xjKF
  iapply HKF $$ %g %ls %_ %⟨hrg, by rw [hripg, he3]; exact xb_jpc_eq _ (by simp), hls, by simp⟩ Hty HR HVC

theorem xo_na_hspec [SafeJIT.Holds rt_new_array_spec.Stmt] {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {n : Nat}
    {D : Addr} {es : List (BitVec 64)} (hD : (f .GPR)[RDI]! = D)
    (hn : (f .GPR)[RSI]!.setWidth 32 = BitVec.ofNat 32 es.length) (hes : es.length ≤ 100000000) :
    ∀ g : Regs, Cfg g → g .RIP = xjHelperFn H_NEW_ARRAY → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * 22 ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗
        iprop(□ ([∗list] v ∈ es, valOk v) ∗ bytesQ D (.own 1) rwPerm (wordsBytes es)) -∗
        slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 22)) 22 -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 4))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + 4)) (.own 1) rwPerm (g .GPR) (fun f' => iprop(
          (∃ p, ⌜(f' .GPR)[0]! = objTag ||| p⌝ ∗ objAt p .arr ∗ bytesQ D (.own 1) rwPerm (wordsBytes es)) ∗
          slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * 22)) 22 ∗ rtWorld ∗ joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  intro g hcfg hrip hg hal hsl _
  have h7 : (g .GPR)[7]! = D := by rw [hg, xb_set_ne _ _ _ _ (by decide)]; exact hD
  have h6 : (g .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 es.length := by
    rw [hg, xb_set_ne _ _ _ _ (by decide)]; exact hn
  have M := rt_new_array_spec (E := ε.msk) (Φ := Φ) (ra := jpc ε.B (n + 4)) (dq' := .own 1) (pm' := rwPerm)
    (pm := ε.pm) (ps := rwPerm) (dq := .own 1) (vs := es) hcfg (by rw [hrip]; rfl) rfl rfl hes h6
  rw [h7] at M; rw [show BitVec.ofNat 64 (8 * 22) = 176#64 from rfl]
  iintro #HC #HΦ ⟨#Hes, Hb⟩ Hs HW HJ Hra HK
  iapply M $$ HC HΦ Hes Hs HW Hb Hra
  iintro %f' %hret ⟨%p, %hp, #Ho, Hb, Hs, HW⟩ Hra
  iapply HK $$ %f' %hret [Hb Hs HW HJ] Hra
  isplitl [Hb]
  · iexists p; isplitr
    · ipureintro; exact hp
    iframe Ho Hb
  iframe

end

section
variable [SafeJIT.Holds rt_new_array_spec.Stmt]
set_option maxRecDepth 100000
spec_holds xwp_NEW_ARRAY := by
  rw [xo_ex_NA hu] at hc ⊢
  unfold LEA at hc ⊢
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  have hfc : ε.i.fc = ε.fi.fc := hin.1
  have hlt : ls.length + st.length < ε.N := by rw [hfc] at hls hms1; omega
  have hle : ls.length + st.length + es.length ≤ ε.N := by rw [hfc] at hls hms; omega
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  generalize ho : ((ε.i.fc.nlocals : Int) + (st.length : Int)) * 8 = off at hc ⊢
  have o1 : -2 ^ 31 ≤ off := by omega
  have o2 : off < 2 ^ 31 := by omega
  have hoff : ε.a + BitVec.ofInt 64 off = ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    congr 1; rw [← ho, hls]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  obtain ⟨c1, c2⟩ := XCF.bind (xap_emit 0 1 0x8d RDI true R_SLOTS off)
    (fun _ => XAp.bind (xap_LI _ _) fun _ => XAp.bind (xap_callHelper _) fun _ => xap_storeStack _ _ _) hc
  rw [jexec_bind]
  have e1 : (jexec (emit 0 1 0x8d RDI true R_SLOTS off) ε.i s).2 = { s with buf := s.buf ++ emitB 0 1 0x8d RDI true R_SLOTS off } :=
    congrArg Prod.snd (jexec_emit 0 1 0x8d RDI true R_SLOTS off ε.i s)
  have k1 : xbTys (jexec (emit 0 1 0x8d RDI true R_SLOTS off) ε.i s).2 = xbTys s := xtk_emit 0 1 0x8d RDI true R_SLOTS off ε.i s
  have x1 := xap_emit 0 1 0x8d RDI true R_SLOTS off ε.i s
  have hj1 : JSeg (compile ε.i).buf s.buf.length (emitB 0 1 0x8d RDI true R_SLOTS off) :=
    c1.seg (by rw [e1]) (by rw [e1]) (by rw [e1]) hs.stB (by simp [emitB])
  generalize hs1 : (jexec (emit 0 1 0x8d RDI true R_SLOTS off) ε.i s).2 = s1 at c2 e1 k1 x1 ⊢
  have hs1B : XStB s1 := x1.stB hs.stB
  have hl1 : s1.buf.length = s.buf.length + (emitB 0 1 0x8d RDI true R_SLOTS off).length := by rw [e1]; simp
  obtain ⟨c2, c3⟩ := XCF.bind (xap_LI _ _)
    (fun _ => XAp.bind (xap_callHelper _) fun _ => xap_storeStack _ _ _) c2
  rw [jexec_bind]
  have hesv : 0 ≤ (es.length : Int) ∧ (es.length : Int) ≤ 0xffffffff := by omega
  obtain ⟨bs, he, hne, hst⟩ := xo_ptr_LI_RSI (ε := ε) (s := s1) (R := xjRes ε Φ ls (st ++ es))
    (A := fun g => (g .GPR)[RDI]! = ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) hesv
    (fun f g hfg hA => (hfg RDI (by decide) (by decide)).trans hA)
  have k2 : xbTys (jexec (LI RSI (es.length : Int)) ε.i s1).2 = xbTys s1 := xtk_LI _ _ ε.i s1
  have x2 := xap_LI RSI (es.length : Int) ε.i s1
  have hj2 : JSeg (compile ε.i).buf s1.buf.length bs := c2.seg (by rw [he]) (by rw [he]) (by rw [he]) hs1B hne
  generalize hs2 : (jexec (LI RSI (es.length : Int)) ε.i s1).2 = s2 at c3 he k2 x2 ⊢
  have hs2B : XStB s2 := x2.stB hs1B
  have hl2 : s2.buf.length = s1.buf.length + bs.length := by rw [he]; simp
  -- the LEA
  iapply (xo_wp_lea (r := RDI) (base := R_SLOTS) (off := off) (by decide) (by decide) (by decide) o1 o2
    hj1 hfit hr.1 hrip) $$ Hc
  iintro !> %f1 %hp1
  obtain ⟨hcf1, hrip1, hg1, -⟩ := hp1
  obtain ⟨hr1, -⟩ := xb_fin (rs := [RDI]) hr hcf1 hg1 (fun x hx hn => xb_set_ne _ _ _ _ (by
    intro h; subst h; simp [RDI] at hn)) (by decide)
  have hD1 : (f1 .GPR)[RDI]! = ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length)) := by
    rw [hg1, xb_set_self _ _ _ (by decide), ← hoff, hr.2.2.1]
  -- the LI
  iapply (hst ε.msk Φ f1 s1.buf.length hj2 hfit hr1 (by rw [hrip1, hl1]) hD1) $$ Hc HR
  iintro %f2 %⟨hr2, hrip2, hD2, hS2⟩ HR
  -- the call and the push
  ihave Hty := xb_ty_pop st.length $$ Hty
  rw [List.take_left' rfl] 
  ihave Hty := xb_ty_W (XTyW.of_tys (ls := ls) (st := st) (k2.trans (k1.trans rfl))) $$ Hty
  iapply (xo_wp_cpushG (h := H_NEW_ARRAY) (W := 22) (R := xjRes ε Φ ls (st ++ es))
    (Q := iprop(□ ([∗list] v ∈ es, valOk v) ∗
      bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es)))
    (Q3 := bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es))
    (Q2 := fun f' => iprop(∃ p, ⌜(f' .GPR)[0]! = objTag ||| p⌝ ∗ objAt p .arr ∗
      bytesQ (ε.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (.own 1) rwPerm (wordsBytes es)))
    (by decide) (by unfold xjW vcW vcR; omega)
    (xo_na_hspec hD2 (by rw [hS2]; apply BitVec.eq_of_toNat_eq; simp) (by omega))
    (by
      iintro HR
      ihave ⟨#Hes, Hb, Hl, Hra, HW, HJ, Hcl⟩ := xo_res_rtE (W := 22) (by unfold xjW vcW vcR; omega) $$ HR
      isplitl [Hb]
      · isplitr; · iexact Hes
        iexact Hb
      iframe)
    (fun f2 => by
      iintro ⟨%p, %hp, #Ho, Hb⟩
      rw [show RAX = 0 from rfl, hp]; isplitr
      · imodintro; iapply objAt_valOk $$ Ho
      iexact Hb)
    hr2 (by rw [hrip2, hl2]) hls hlt hN hs2B c3) $$ Hx HR HK Hty HVC
end

end
end SafeJIT.X86.Jit
