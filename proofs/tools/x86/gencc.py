import sys
# `SETcc` / `CMOVcc` register forms; writes SafeJIT/X86/BridgeCc.lean to stdout.
HDR = "import SafeJIT.X86.BridgeCcBase\nnamespace SafeJIT.X86\nopen LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk\n\nset_option linter.unusedSimpArgs false\n\n/-! `SETcc` (`0F 90+cc /0`) and `CMOVcc` (`0F 40+cc /r`), register forms (mod = 11).\n\nThe model computes condition codes as `BitVec.access` into a 16-bit table built\nfrom flag reads typed at `RegisterType ZF` etc., which `bv_decide` can't see\nthrough; so the proofs never unfold the table but match it against `ccHolds`\nby defeq (`exact`). -/\n\n"

def lemma(op, pre):
    rex = pre != 'none'
    k = 1 if rex else 0
    xs = {"none": "", "rex": "(x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) ",
          "rexw": "(x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) "}[pre]
    if rex:
        m = "(x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat"; r = "(x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat"
    else:
        m = "(b.extractLsb' 0 3).toNat"; r = "(b.extractLsb' 3 3).toNat"
    def off(j): return "pc" if j == 0 else f"(pc + {j})"
    base = 0x90 if op == 'setcc' else 0x40
    evs = ([".read (.AK_ifetch ()) pc 1 x"] if rex else []) + [f".read (.AK_ifetch ()) {off(k)} 1 0x0f#8",
        f".read (.AK_ifetch ()) {off(k+1)} 1 o", f".read (.AK_ifetch ()) {off(k+2)} 1 b"]
    orc = (["⟨1, x⟩"] if rex else []) + ["⟨1, 0x0f#8⟩", "⟨1, o⟩", "⟨1, b⟩"]
    pfx = {'none': '', 'rex': 'REX ', 'rexw': 'REX.W '}[pre]
    if op == 'setcc':
        hyps = "(hb : b.extractLsb' 6 2 = 3#2)" + ("" if rex else " (hm : b.extractLsb' 2 1 = 0#1)")
        lets = [f"let m := {m}", "let v : BitVec 64 := if ccHolds f (o.extractLsb' 0 4) then 1 else 0"]
        intro = "m v"
        gpr = "(f .GPR).set! m ((gprAt f m &&& ~~~0xff#64) ||| v)"
        name = "cycle_setcc_r8" + ("_rex" if rex else "")
        desc = f"`{pfx}0F 90+cc /0` with `mod = 11`: `setcc r/m8`" + ("" if rex else
            " (registers 0-3 only: without REX, 4-7 are `AH`..`BH`)")
        close = "rw [hcc, extract1_shift, bit_ext]"
        simps = "Functions.zero_extend, Sail.BitVec.zeroExtend, Functions.sail_mask, Sail.BitVec.truncate,\n        Sail.BitVec.length"
        pre_close = ""
    else:
        w = 64 if pre == 'rexw' else 32
        hyps = "(hb : b.extractLsb' 6 2 = 3#2)"
        rd = (lambda i: f"(f .GPR)[{i}]!") if w == 64 else (lambda i: f"gpr32 f {i}")
        lets = [f"let m := {m}", f"let r := {r}",
                f"let v : BitVec {w} := if ccHolds f (o.extractLsb' 0 4) then {rd('m')} else {rd('r')}"]
        intro = "m r v"
        gpr = "(f .GPR).set! r v" if w == 64 else "(f .GPR).set! r (v.setWidth 64)"
        name = f"cycle_cmov_r{w}" + ("_rex" if pre == 'rex' else "")
        desc = f"`{pfx}0F 40+cc /r` with `mod = 11`: `cmovcc r{w}, r/m{w}`" + (
            " (writes the destination, zero-extended, even if the condition fails)" if w == 32 else "")
        close = "rw [hcc, extract1_shift, blend_ext]"
        simps = ("Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend,\n"
                 "        Functions.sail_mask, Sail.BitVec.truncate, Sail.BitVec.length, Functions.blend, Sail.BitVec.extractLsb")
        pre_close = "(try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])\n      "
    letstr = "\n    ".join(lets)
    return f"""set_option maxHeartbeats 0 in
/-- {desc}. -/
theorem {name} (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) {xs}(o : BitVec 8) (ho : o.extractLsb' 4 4 = {base >> 4}#4) (b : BitVec 8)
    {hyps} :
    {letstr}
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + {3+k} ∧
      f' .GPR = {gpr} ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [{', '.join(evs)}]) orc
      [{', '.join(orc)}] f cycle := by
  intro {intro}
  unfold TextPC at htx
  have hcc := cc_toNat o {base} ho (by decide) (by decide)
  push_cast at hcc
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr8, gpr32, gprAt, {', '.join(intro.split())}, hcc]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · {pre_close}simp only [vectorUpdate]; congr 1
      simp only [{simps}]
      (try twalk_fold)
      (try twalk_norm)
      (try twalk_fold)
      {close}
      by_cases hc : ccHolds f (o.extractLsb' 0 4) <;> have hc' := hc <;> simp only [ccHolds, extract1_shift] at hc'
      · rw [if_pos hc, if_pos (by exact hc')]; all_goals bv_decide
      · rw [if_neg hc, if_neg (by exact hc')]; all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

"""

if __name__ == '__main__':
    specs = [s.split(':') for s in sys.argv[1:]]
    print(HDR + "".join(lemma(op, pre) for op, pre in specs) + "end SafeJIT.X86")
