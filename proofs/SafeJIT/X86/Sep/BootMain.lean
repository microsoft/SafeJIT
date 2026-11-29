/-
Start-up: calling `main` (as on RV64, `SafeJIT.Sep.Boot`).

`__libc_start_main` calls `main` with the static stack's top word as its return-address
slot; `main` returns into `mov %eax,%edi; call exit` (`bt_exit`).  `bt_main` hands `main`
everything its specification asks for: the image's code and read-only data, the runtime's
globals carved out of the data segment (`bt_seg3_boot`), a fresh heap and the `argv` array.
`memory_safe_of_cp` chains it with the start-up code (`safeOn_of_main`) and the adequacy
of the separation logic (`bt_adequacy`, which also hands out the shape and loan maps).
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.BootData
import SafeJIT.X86.Sep.Intf.Boot
import SafeJIT.X86.Sep.Lemmas

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS Cell)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Adequacy, with the shape and loan maps -/

/-- `SepSafe`, also given the (empty) shape and loan maps. -/
abbrev BtSepSafe (f : Regs) (l : List (Addr × Cell)) (os : OS) : Prop :=
  ∀ [G : EngineGS], ⊢ ([∗list] kv ∈ l, bootCell kv.1 kv.2) -∗ osIs os -∗
    (G.γs ↪●MAP (∅ : MemF (List Nat))) -∗ (G.γl ↪●MAP (∅ : MemF (List Nat))) -∗
    WP (AExpr.run f) {{ _v, iprop(True) }}

/-- **Adequacy of the separation logic** (`sep_adequacy`, keeping the shape and loan maps). -/
theorem bt_adequacy (f : Regs) (m : AMem) (l : List (Addr × Cell)) (hnd : NoDupKeys l)
    (hok : MemOK (PartialMap.ofList l) m.mem) (Hwp : BtSepSafe f l m.os) :
    SafeFrom (.run f, m) := by
  intro t σ hr e he
  refine (wp_adequacy (GF := EngineS) .NotStuck (AExpr.run f) m (fun _ => True) ?_).adequate_not_stuck
    t σ e rfl hr he
  intro inv κs
  imod (ghost_map_alloc (GF := EngineS) (H := MemF) (PartialMap.ofList l : MemF Cell))
    with ⟨%γm, Hauth, Hpts⟩
  imod (ghost_var_alloc (GF := EngineS) m.os) with ⟨%γo, Hos⟩
  ihave ⟨Hos1, Hos2⟩ := (ghost_var_split (GF := EngineS) γo m.os (1 : Qp).half (1 : Qp).half) $$ [Hos]
  · rw [Qp.half_add_half]; iexact Hos
  imod (ghost_map_alloc_empty (GF := EngineS) (K := Addr) (V := List Nat) (H := MemF)) with ⟨%γs, Hs⟩
  imod (ghost_map_alloc_empty (GF := EngineS) (K := Addr) (V := List Nat) (H := MemF)) with ⟨%γl, Hl⟩
  imod (ghost_map_alloc_empty (GF := EngineS) (K := Addr) (V := Unit) (H := MemF)) with ⟨%γk, -⟩
  imod (ghost_var_alloc (GF := EngineS) (fun _ : List Byte => True)) with ⟨%γb, Hb⟩
  ihave ⟨Hb1, Hb2⟩ := (ghost_var_split (GF := EngineS) γb (fun _ : List Byte => True)
    (1 : Qp).half (1 : Qp).half) $$ [Hb]
  · rw [Qp.half_add_half]; iexact Hb
  letI G : EngineGS := ⟨γm, γo, γs, γl, γk, γb⟩
  have H := @Hwp G
  have hl : ([∗map] k ↦ v ∈ (PartialMap.ofList l : MemF Cell), γm ↪◯MAP[k] v) ⊢
      [∗list] kv ∈ l, kv.1 ↦ₘ kv.2 :=
    (BigSepM.bigSepM_ofList (Φ := fun a c => iprop(γm ↪◯MAP[a] c)) hnd).1
  ihave Hpts := hl $$ Hpts
  imod boot_cells l $$ Hpts with Hpts
  simp only [osIs, osB] at H
  imodintro
  iexists (fun m _ => memInterp m)
  iexists (fun _ => iprop(True))
  dsimp only [memInterp]
  isplitl [Hauth Hos1]
  · iexists PartialMap.ofList l
    iframe Hauth Hos1
    ipureintro
    exact hok
  · iapply H $$ Hpts [Hos2 Hb2] Hs Hl
    iframe Hos2 Hb2

variable [G : EngineGS]

/-! ## `argv` -/

theorem bt_argv {a : Addr} : ∀ {args : List (Addr × List Byte)}, (∀ e ∈ args, e.2.length < 2 ^ 47) →
    argvAt a args ⊢ mnArgv stackPerm a args
  | [], _ => by simp only [argvAt, mnArgv]; exact .rfl
  | e :: t, h => by
    simp only [argvAt, mnArgv]
    iintro ⟨#H1, %h0, #H2, #H3⟩
    isplitl []; · iexact H1
    isplitl []; · ipureintro; exact ⟨h0, h e (List.mem_cons_self ..)⟩
    isplitl []; · iexact H2
    iapply bt_argv (fun e he => h e (List.mem_cons_of_mem _ he)) $$ H3

/-! ## `main`'s return -/

/-- `mov %eax,%edi; call exit`, at `main`'s return address. -/
def btRetCode : List Byte := [0x89, 0xc7, 0xe8, 0xae, 0xff, 0xff, 0xff]

theorem bt_ret_code : textCode ⊢ codeAt 0x40b87b#64 btRetCode := textCode_code (by decide +kernel)

section btMain
variable [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds SafeJIT.X86.Sep.libc_exit_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`main`'s return**: its exit status goes to `exit`. -/
theorem bt_exit {E : CoPset} {Φ : Byte → IP} {Gr : Vector (BitVec 64) 16} {f : Regs} (HG' : HeapGS)
    (hx : XRet Gr btS 0x40b87b#64 f) :
    ⊢ textCode -∗ □ (∀ b, Φ b) -∗ slots (btS - 80) 10 -∗ rtWorld (HG := HG') -∗
      bytesQ btS (.own 1) rwPerm (qword 0x40b87b#64) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, hsp, -⟩ := hx
  iintro #Ht #HΦ Hs HW H0
  ihave #Hc := bt_ret_code $$ Ht
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, -, -, -, -, -, -⟩
  generalize hG : f .GPR = Gr at *
  generalize hS : btS = S at *
  rw [← bytesOf_qword 0x40b87b#64]
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40b882#64 := ⟨_, rfl⟩
  have a8 : Gr[4]! - 8 = S := by rw [hsp]; bv_omega
  iapply (wp_step_w _ (bytesOf 8 ra2) ?hlen ?hS) $$ Hc H0
  case hlen => rw [bytesOf_length, bytesOf_length]
  case hS =>
    intro μ os hcode hdat hfit huser
    x86_step
    all_goals (try (rw [a8]))
    all_goals (try (subst hra2; mside))
  iintro !> H0 %f %hpost
  obtain ⟨hcfg, hrip, hgpr, -⟩ := hpost
  have k4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a8]
  have M := libc_exit_spec (E := E) (Φ := Φ) (os := os) hcfg hrip
  rw [k4] at M
  iapply M $$ Ht Hs Hos HSt
  iapply HΦ

/-! ## Calling `main` -/

variable [SafeJIT.Holds SafeJIT.X86.Sep.main_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.vm_call_spec.Stmt]

theorem bt_slots : slots (btS - BitVec.ofNat 64 (8 * (mW + 6))) (mW + 6) ⊢ slots (btS - 80) 10 := by
  rw [bt_mW]
  iintro H
  ihave ⟨-, H⟩ := (slots_split (b := btS - 80) 3908530 10 (by decide)).1 $$ H
  iexact H

/-- **Calling `main`** from `__libc_start_main`, with the image's resources (the data
segment still abstract, see `BtL`), the `argv` array and a fresh heap. -/
theorem bt_main [HG : HeapGS] {L : List Byte} (hL : BtL L) {f : Regs} {args : List (Addr × List Byte)}
    {fs : List Byte → Option (List Byte)} (hCP : ⊢ CP (G := G) (J := J))
    (hcfg : Cfg f) (hrip : f .RIP = 0x401030#64) (hsp : (f .GPR)[4]! = btS)
    (h7 : (f .GPR)[7]! = BitVec.ofNat 64 args.length)
    (hab : (f .GPR)[6]!.toNat + 8 * (args.length + 1) < 2 ^ 64)
    (hlen : args.length < 2 ^ 31)
    (hsz : ∀ e ∈ args, e.2.length < 2 ^ 47) :
    ⊢ textCode -∗ roImg Image.seg2.perm -∗ bytesAt s3Base rwPerm L -∗ argvAt (f .GPR)[6]! args -∗
      (HG.γh ↪●MAP (∅ : MemF Kind)) -∗ osIs (initOS fs) -∗
      (G.γs ↪●MAP (∅ : MemF (List Nat))) -∗ (G.γl ↪●MAP (∅ : MemF (List Nat))) -∗
      WP (AExpr.run f) {{ _v, iprop(True) }} := by
  iintro #Ht #Hr H #HA Hh Hos HSh HLn
  imod bt_seg3_boot hL fs $$ H HSh HLn with
    ⟨#Hdb, Ho, Hor, Hss, Hfo, Hgl, Hcp, Hcd, Hvv, Hg, Hj, Hal, He, Hbn, Hed, Hsd, Hgb, Hsl, H0⟩
  ihave #HV := vm_call_spec (G := G) (J := J)
  ihave #HP := hCP
  ihave HC : rtCtx Image.seg2.perm $$ []
  · unfold rtCtx
    isplitl []; · ipureintro; rfl
    isplitl []; · iexact Ht
    isplitl []; · iexact Hr
    iexact Hdb
  icases HC with #HC
  ihave HΦ : □ (∀ _b : Byte, iprop(True : IP)) $$ []
  · imodintro; iintro %_; ipureintro; trivial
  icases HΦ with #HΦ
  ihave #HM := bt_argv hsz $$ HA
  ihave HW : rtWorld $$ [Hos Hss He Hal Hh Hbn Hed Hsd Hgb Hgl]
  · unfold rtWorld; iexists initOS fs
    isplitl [Hos]; · iexact Hos
    isplitl [Hss]; · iexact Hss
    isplitl [He]; · iexact He
    isplitl [Hal]; · iexact Hal
    isplitl [Hh Hgb Hgl]
    · unfold heapInv heapL; iexists ∅, [], []; isplitl [Hh]; · iexact Hh
      isplitl []; · iapply BigSepM.bigSepM_empty.2; iempintro
      iapply bt_gcSt_boot; isplitl [Hgb]; · iexact Hgb
      iexact Hgl
    isplitl [Hbn]; · iexact Hbn
    isplitl [Hed]; · iexact Hed
    iexact Hsd
  have M := main_spec (E := ⊤) (Φ := fun _ => iprop(True)) (ra := 0x40b87b#64) (dq' := .own 1)
    (pm' := rwPerm) (pm := Image.seg2.perm) (pa := stackPerm) (args := args) (fd0 := 0) (af0 := 0)
    (pos0 := 0) hcfg (by rw [hrip]) rfl rfl (by rw [hsp]; decide) (by rw [hsp, bt_mW]; decide)
    (by rw [h7]; apply BitVec.eq_of_toNat_eq; simp) hab hlen
  rw [hsp] at M
  iapply M $$ HV HP HC HΦ HM Ho Hor Hvv Hfo HW Hg Hcp Hj Hcd Hsl H0
  iintro %f' %hx ⟨%h0, Hsl, %HG', HW⟩ H0
  ihave Hs := bt_slots $$ Hsl
  iapply bt_exit HG' hx $$ Ht HΦ Hs HW H0

/-- **Start-up**: the boot cells, split up (with the data segment's bytes `b3` abstract),
suffice for `main`, given `compile_program`'s specification. -/
theorem bt_wp {b0 b3 : List Byte} (hL : BtL b3) {μ₀ : Mem} {sp lo hi : Addr}
    {argv : List (List Byte)} {f : Regs} {fs : List Byte → Option (List Byte)}
    (hCP : ∀ [HeapGS], ⊢ CP (G := G) (J := J)) (hf : StackFrame μ₀ sp lo hi argv)
    (hcfg : Cfg f) (hrip : f .RIP = 0x401030#64) (hsp : (f .GPR)[4]! = btS)
    (h7 : (f .GPR)[7]! = BitVec.ofNat 64 argv.length) (h6 : (f .GPR)[6]! = sp + 8) :
    ⊢ ((((bytesQ Image.seg0.vaddr .discard Image.seg0.perm b0 ∗
        bytesQ Image.seg1.vaddr .discard Image.seg1.perm (segBytes Image.seg1)) ∗
        bytesQ Image.seg2.vaddr .discard Image.seg2.perm (segBytes Image.seg2)) ∗
        bytesAt Image.seg3.vaddr Image.seg3.perm b3) ∗
        bytesAt lo stackPerm (memBytes μ₀ lo (hi.toNat - lo.toNat))) -∗ osIs (initOS fs) -∗
      (G.γs ↪●MAP (∅ : MemF (List Nat))) -∗ (G.γl ↪●MAP (∅ : MemF (List Nat))) -∗
      WP (AExpr.run f) {{ _v, iprop(True) }} := by
  have hf' := hf
  obtain ⟨-, hhi, -, -, hsphi, -, -, hargs, -, hl31⟩ := hf'
  have hut : Sys.userTop = 2 ^ 47 - 4096 := rfl
  iintro ⟨⟨⟨⟨-, #H1⟩, #H2⟩, H3⟩, Hs⟩ Hos HSh HLn
  imod bytesQ_persist _ _ _ $$ Hs with #Hs
  ihave ⟨%args, %hm, #HA⟩ := argv_from hf argv.length 0 (by omega) $$ Hs
  imod (ghost_map_alloc (GF := EngineS) (H := MemF) (∅ : MemF Kind)) with ⟨%γ, Hh, -⟩
  letI HG : HeapGS := ⟨γ⟩
  have hm' : args.map (·.2) = argv := by simpa using hm
  have hlen : args.length = argv.length := by rw [← hm', List.length_map]
  rw [show sp + BitVec.ofNat 64 (8 * (0 + 1)) = (f .GPR)[6]! by rw [h6]; rfl]
  ihave #H1 := seg1_code $$ H1
  ihave #H1 : textCode $$ [H1]
  · unfold textCode; iexact H1
  ihave #H2 : roImg Image.seg2.perm $$ [H2]
  · unfold roImg; rw [show Image.seg2.vaddr = 0x418000#64 from rfl]; iexact H2
  rw [show Image.seg3.vaddr = s3Base from rfl, show Image.seg3.perm = rwPerm from rfl]
  iapply (bt_main (HG := HG) (args := args) (fs := fs) hL (@hCP HG) hcfg hrip hsp (by rw [h7, hlen])
    ?_ (by omega) ?_) $$ H1 H2 H3 HA Hh Hos HSh HLn
  · rw [h6, hlen]; bv_omega
  · intro e he
    have h2 : e.2 ∈ argv := hm' ▸ List.mem_map_of_mem he
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 h2
    obtain ⟨p, -, -, -, hp⟩ := hargs i hi
    rw [hie] at hp
    omega

end btMain

variable [J : SafeJIT.Sep.JitModel] in
variable [∀ G : EngineGS, SafeJIT.Holds (SafeJIT.X86.Sep.main_spec.Stmt (G := G))]
  [∀ G : EngineGS, SafeJIT.Holds (SafeJIT.X86.Sep.vm_call_spec.Stmt (G := G))]
  [∀ G : EngineGS, SafeJIT.Holds (SafeJIT.X86.Sep.libc_exit_spec.Stmt (G := G))] in
omit G in
spec_holds memory_safe_of_cp := by
  refine safeOn_of_main fun n σ hm => ?_
  obtain ⟨hcfg, hrip, hrsp, -, argv, fs, μ₀, sp₀, lo, hi, -, hseg, hf, -, -, hos, h7, h6, hmem⟩ := hm
  refine safeN_of_safeFrom n σ ?_
  have hf' := hf
  obtain ⟨h46, hhi, -⟩ := hf'
  have hut : Sys.userTop = 2 ^ 47 - 4096 := rfl
  show SafeFrom (.run σ.regs, ⟨σ.mem, σ.os⟩)
  refine bt_adequacy _ ⟨σ.mem, σ.os⟩ (bootCells μ₀ lo hi) (boot_nodup h46 (by omega))
    (by rw [hmem]; exact boot_ok hseg hf) fun {G} => ?_
  rw [hos]
  iintro Hm Hos HSh HLn
  ihave H := boot_split $$ Hm
  iapply (bt_wp (J := J) bt_seg3Main (fun {_} => hCP) hf hcfg hrip hrsp h7 h6) $$ H Hos HSh HLn

end SafeJIT.X86.Sep
