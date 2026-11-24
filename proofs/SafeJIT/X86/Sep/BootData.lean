import SafeJIT.X86.Sep.BootRt

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `main`'s return-address slot, the lowest of the start-up code's three stack words. -/
abbrev btS : Addr := stackTop - 24

theorem bt_top {p : Perm} {L : List Byte} (hL : BtL L) {X : Nat} (h : X = 0x4026278) :
    bytesAt (s3Base + BitVec.ofNat 64 X) p (L.drop X) ⊢ bytesAt btS p (qword 0x40b87b#64) := by
  subst h
  rw [hL.top, show s3Base + BitVec.ofNat 64 0x4026278 = btS from rfl]
  iintro H
  ihave ⟨H1, -⟩ := (bytesQ_append _ _ _).1 $$ H
  iexact H1

theorem bt_mW : mW = 3908534 := by decide +kernel

section heap2
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- **The data segment at start-up**: the runtime's globals, buffers and streams, `main`'s
stack and its return-address slot. -/
theorem bt_seg3_boot {L : List Byte} (hL : BtL L) (fs : List Byte → Option (List Byte)) :
    bytesAt s3Base rwPerm L ⊢ (G.γs ↪●MAP (∅ : MemF (List Nat))) -∗
      (G.γl ↪●MAP (∅ : MemF (List Nat))) ==∗
      dbgRo ∗ optSt ∗ optRest ∗ stdStreams (initOS fs) ∗ fileAt fopenSlot 0 0 0 0 ∗ word8 gcLimitA ∗
      cpVars ∗ cdIs 0 ∗ vmVars ∗ globalsInv ∗ joinSt 0 ∗ allocInv ∗ errno ∗ bnAt &x#64 ∗
      anyBytes &edig#64 780 ∗ sdWorld ∗ btGcBss ∗
      slots (btS - BitVec.ofNat 64 (8 * (mW + 6))) (mW + 6) ∗ bytesAt btS rwPerm (qword 0x40b87b#64) := by
  iintro H HSh HLn
  ihave H := bt_carve0 $$ H
  -- `.data`
  ihave ⟨Hdb, H⟩ := bt_cut hL _ &op_names#64 (wordsBytes opPtrs) (by decide) (by decide)
    (by decide +kernel) $$ H
  imod bytesQ_persist _ _ _ $$ Hdb with #Hdb
  ihave ⟨Hgl, H⟩ := bt_cut hL _ &gc_limit#64 (bytesOf 8 (100000 : BitVec (8 * 8))) (by decide) (by decide)
    (by decide +kernel) $$ H
  ihave ⟨Ho, H⟩ := bt_cut hL _ &opt#64 (optOb 1 200 8 0 0 0) (by decide) (by decide) (by decide +kernel) $$ H
  ihave ⟨Wpe, H⟩ := bt_cut hL _ &stderr#64 (bytesOf 8 (&files+0x2030#64)) (by decide) (by decide)
    (by decide +kernel) $$ H
  imod bytesQ_persist _ _ _ $$ Wpe with Wpe
  ihave ⟨Wpo, H⟩ := bt_cut hL _ &stdout#64 (bytesOf 8 (&files+0x1018#64)) (by decide) (by decide)
    (by decide +kernel) $$ H
  ihave ⟨Hh1, H⟩ := bt_cut hL _ &files+0x1018#64 (btFileHdr 1 1 0) (by decide) (by decide)
    (by decide +kernel) $$ H
  ihave ⟨Hb1, H⟩ := bt_cutd hL _ 4096 (&files+0x1018#64 + 24) (by decide) (by decide)
    (by decide +kernel) $$ H
  ihave ⟨Hh2, H⟩ := bt_cut hL _ &files+0x2030#64 (btFileHdr 2 1 1) (by decide) (by decide)
    (by decide +kernel) $$ H
  ihave ⟨Hb2, H⟩ := bt_cutd hL _ 4096 (&files+0x2030#64 + 24) (by decide) (by decide)
    (by decide +kernel) $$ H
  ihave ⟨Hh3, H⟩ := bt_cut hL _ fopenSlot (btFileHdr 0 0 0) (by decide) (by decide)
    (by decide +kernel) $$ H
  ihave ⟨Hb3, H⟩ := bt_cutz hL _ 4096 (fopenSlot + 24) (by decide) (by decide) (by decide) $$ H
  -- `.bss`
  ihave ⟨Hl, H⟩ := bt_cutz hL _ 4 &cur_line#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hfn, H⟩ := bt_cutz hL _ 8 &cur_filename#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hgcc, H⟩ := bt_cutz hL _ 8 &gc_count#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hgk, H⟩ := bt_cutz hL _ 8 &gc_cap#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hgn', H⟩ := bt_cutz hL _ 8 &gc_n#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hgs, H⟩ := bt_cutz hL _ 8 &gc_stk#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hgf, H⟩ := bt_cutz hL _ 8 &gc_fns#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hgo, H⟩ := bt_cutz hL _ 8 &gc_objs#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hve, H⟩ := bt_cutz hL _ 8 &vm_stack_end#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hvs, H⟩ := bt_cutz hL _ 8 &vm_stack#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hgc, H⟩ := bt_cutz hL _ 4 &vm_nglobals#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hgn, H⟩ := bt_cutz hL _ 0x8000 &vm_global_names#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hgv, H⟩ := bt_cutz hL _ 0x8000 &vm_globals#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hcd, H⟩ := bt_cutz hL _ 4 &call_depth#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hpn, H⟩ := bt_cutz hL _ 0x8000 &vm_prop_names#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hr0, H⟩ := bt_cutz hL _ 8 &root_shape#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hr12, H⟩ := bt_cutz hL _ 4 (&root_shape#64 + 12#64) (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hr16, H⟩ := bt_cutz hL _ 8 (&root_shape#64 + 16#64) (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hnp, H⟩ := bt_cutz hL _ 4 &nprops#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hnj, H⟩ := bt_cutz hL _ 4 &njoining#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hja, H⟩ := bt_cutz hL _ 8000 &joining#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨He1, H⟩ := bt_cutz hL _ 512 &x#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨He2, H⟩ := bt_cutz hL _ 4 (&x#64 + 512) (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hed, H⟩ := bt_cutz hL _ 780 &edig#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hbi, H⟩ := bt_cutz hL _ 760 &bins#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hen, H⟩ := bt_cutz hL _ 8 &«end»#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hcu, H⟩ := bt_cutz hL _ 8 &cur#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hd1, H⟩ := bt_cutz hL _ 512 &den#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hd2, H⟩ := bt_cutz hL _ 4 (&den#64 + 512) (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hn1, H⟩ := bt_cutz hL _ 512 &num#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hn2, H⟩ := bt_cutz hL _ 4 (&num#64 + 512) (by decide) (by decide) (by decide) $$ H
  ihave ⟨Hsd, H⟩ := bt_cutz hL _ 801 &dig#64 (by decide) (by decide) (by decide) $$ H
  ihave ⟨Her, H⟩ := bt_cutz hL _ 4 &errno#64 (by decide) (by decide) (by decide) $$ H
  -- the static stack
  ihave ⟨Hst, H⟩ := bt_cutz hL _ (8 * (mW + 6)) (btS - BitVec.ofNat 64 (8 * (mW + 6)))
    (by rw [bt_mW]; decide) (by rw [bt_mW]; decide) (by rw [bt_mW]; decide) $$ H
  ihave Hra := bt_top hL (by rw [bt_mW]; decide) $$ H
  ihave Hr0 := zeros_ptsN 8 $$ Hr0
  imod ptsN_persist 8 _ _ _ $$ Hr0 with #Hr0
  ihave Hr12 := zeros_ptsN 4 $$ Hr12
  imod ptsN_persist 4 _ _ _ $$ Hr12 with #Hr12
  imod ghost_map_insert_persist rootShapeA ([] : List Nat) (get?_empty _) $$ HSh with ⟨HSh, #Hrf⟩
  ihave HPo : propsInv ∗ shapesInv $$ [Hnp Hpn HSh Hr16]
  · isplitl [Hnp Hpn]
    · unfold propsInv; iexists 0
      isplitl []; · ipureintro; omega
      isplitl [Hnp]; · iapply zeros_ptsN 4 $$ Hnp
      isplitl []; · imodintro; iintro %i %hi; exact absurd hi (Nat.not_lt_zero _)
      rw [show propNamesA + BitVec.ofNat 64 (8 * 0) = propNamesA from BitVec.add_zero _]
      iapply anyBytes_of (List.length_replicate ..) $$ Hpn
    unfold shapesInv
    isplitl []
    · simp only [shapeAt]; iframe Hrf Hr0 Hr12
    iexists _; iframe HSh
    iapply (BigSepM.bigSepM_insert (get?_empty _)).2
    isplitl [Hr16]
    · iexists 0, 0; isplitl [Hr16]; · iapply zeros_ptsN 8 $$ Hr16
      simp only [kidChain]; ipureintro; trivial
    iapply BigSepM.bigSepM_empty.2; iempintro
  imodintro
  isplitl []; · unfold dbgRo; iexact Hdb
  ihave ⟨Hos, Hor⟩ := bt_opt_split $$ Ho
  iframe Hos Hor
  isplitl [Wpe Wpo Hh1 Hb1 Hh2 Hb2]
  · iexists &files+0x1018#64, &files+0x2030#64, 1, 1, 0, 2, 1, 1, 0, 0
    simp only [ptsN_eq_bytes]
    isplitl [Wpo]; · iexact Wpo
    isplitl [Wpe]; · iexact Wpe
    isplitl [Hh1 Hb1]; · iapply bt_file_boot (by decide); isplitl [Hh1]; · iexact Hh1
                         iexact Hb1
    isplitl [Hh2 Hb2]; · iapply bt_file_boot (by decide); isplitl [Hh2]; · iexact Hh2
                         iexact Hb2
    ipureintro; exact ⟨⟨1, rfl⟩, ⟨2, rfl⟩, by decide, by decide⟩
  isplitl [Hh3 Hb3]; · iapply bt_file_boot (by decide); isplitl [Hh3]; · iexact Hh3
                       iexact Hb3
  isplitl [Hgl]; · iexists 100000; rw [ptsN_eq_bytes 8 gcLimitA]; iexact Hgl
  isplitl [Hl Hfn]
  · unfold cpVars; isplitl [Hfn]; · iexists 0; iapply zeros_ptsN 8 $$ Hfn
    iexists 0; iapply zeros_ptsN 4 $$ Hl
  isplitl [Hcd]; · unfold cdIs; iapply zeros_ptsN 4 $$ Hcd
  isplitl [Hve Hvs]
  · unfold vmVars; iexists 0, 0
    isplitl [Hvs]; · iapply zeros_ptsN 8 $$ Hvs
    iapply zeros_ptsN 8 $$ Hve
  isplitl [Hgc Hgn Hgv HPo HLn]
  · unfold globalsInv globalsAt
    iexists [], List.replicate 4096 0, List.replicate 4096 0
    isplitl []; · ipureintro; simp only [List.length_nil, List.length_replicate, Nat.zero_add, _root_.and_self]
    isplitl [Hgc]; · iapply zeros_ptsN 4 $$ Hgc
    rw [List.nil_append, List.map_replicate, bt_wordsBytes_zero]
    isplitl [Hgn]; · iexact Hgn
    isplitl [Hgv]; · iexact Hgv
    isplitl []; · imodintro; first | iempintro | (iapply BigSepL.bigSepL_nil.2; iempintro)
    isplitr [HPo HLn]; · imodintro; iapply bt_valOks_zero
    icases HPo with ⟨HP, HS⟩; iframe HP HS; unfold icLoans; iexists ∅; iframe HLn; ipureintro; exact fun _ => get?_empty _
  isplitl [Hnj Hja]
  · unfold joinSt; isplitl []; · ipureintro; omega
    isplitl [Hnj]; · iapply zeros_ptsN 4 $$ Hnj
    iapply zeros_slots 1000 $$ Hja
  isplitl [Hen Hcu Hbi]
  · iapply allocInv_boot
    isplitl [Hcu]; · iapply zeros_ptsN 8 $$ Hcu
    isplitl [Hen]; · iapply zeros_ptsN 8 $$ Hen
    iexact Hbi
  isplitl [Her]; · unfold errno; iexists 0; iapply zeros_ptsN 4 $$ Her
  isplitl [He1 He2]; · iapply bt_bnAt_zero (by decide); isplitl [He1]; · iexact He1
                       iexact He2
  isplitl [Hed]; · iapply zeros_any $$ Hed
  isplitl [Hsd Hn1 Hn2 Hd1 Hd2]
  · isplitl [Hsd]; · iapply zeros_any $$ Hsd
    isplitl [Hn1 Hn2]; · iapply bt_bnAt_zero (by decide); isplitl [Hn1]; · iexact Hn1
                         iexact Hn2
    iapply bt_bnAt_zero (by decide); isplitl [Hd1]; · iexact Hd1
    iexact Hd2
  isplitl [Hgk Hgn' Hgs Hgcc Hgf Hgo]
  · unfold btGcBss
    isplitl [Hgk]; · iexists 0; iapply zeros_ptsN 8 $$ Hgk
    isplitl [Hgn']; · iexists 0; iapply zeros_ptsN 8 $$ Hgn'
    isplitl [Hgs]; · iexists 0; iapply zeros_ptsN 8 $$ Hgs
    isplitl [Hgcc]; · iexists 0; iapply zeros_ptsN 8 $$ Hgcc
    isplitl [Hgf]; · iapply zeros_ptsN 8 $$ Hgf
    iapply zeros_ptsN 8 $$ Hgo
  isplitl [Hst]; · iapply zeros_slots $$ Hst
  iexact Hra

end heap2

end SafeJIT.X86.Sep
