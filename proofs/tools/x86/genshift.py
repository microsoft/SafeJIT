import sys
# shl/shr/sar r/m, imm8 (`C1 /n ib`) and r/m, cl (`D3 /n`), register form (mod = 11).
OPS = {'shl': 4, 'shr': 5, 'sar': 7}
SYM = {'shl': 'a <<< n', 'shr': 'a >>> n', 'sar': 'a.sshiftRight\' n'}
def lemma(op, form, pre):
    w = 64 if pre == 'rexw' else 32
    opc = {'imm': 0xc1, 'cl': 0xd3, 'one': 0xd1}[form]
    name = f"cycle_{op}_r{w}_{ {'imm': 'imm8', 'cl': 'cl', 'one': '1'}[form]}" + ("_rex" if pre == 'rex' else "")
    xs = "(x b : BitVec 8) " if pre != 'none' else "(b : BitVec 8) "
    hx = {'rexw': "(hx : x.extractLsb' 3 5 = 0b01001#5) ", 'rex': "(hx : x.extractLsb' 3 5 = 0b01000#5) ", 'none': ""}[pre]
    ib = "(i : BitVec 8) " if form == 'imm' else ""
    m = "(x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat" if pre != 'none' else "(b.extractLsb' 0 3).toNat"
    a = "(f .GPR)[m]!" if w == 64 else "gpr32 f m"
    cnt = "i" if form == 'imm' else "1#8" if form == 'one' else "((f .GPR)[1]!).setWidth 8"
    gpr = "(f .GPR).set! m v" if w == 64 else "(f .GPR).set! m (v.setWidth 64)"
    k = 1 if pre != 'none' else 0
    L = k + 2 + (1 if form == 'imm' else 0)
    def off(j): return "pc" if j == 0 else f"(pc + {j})"
    evs = []; orc = []
    if pre != 'none': evs.append(".read (.AK_ifetch ()) pc 1 x"); orc.append("⟨1, x⟩")
    evs.append(f".read (.AK_ifetch ()) {off(k)} 1 0x{opc:02x}#8"); orc.append(f"⟨1, 0x{opc:02x}#8⟩")
    evs.append(f".read (.AK_ifetch ()) {off(k+1)} 1 b"); orc.append("⟨1, b⟩")
    if form == 'imm':
        evs.append(f".read (.AK_ifetch ()) {off(k+2)} 1 i"); orc.append("⟨1, i⟩")
    pfx = {'rexw': 'REX.W ', 'rex': 'REX ', 'none': ''}[pre]
    desc = f"`{pfx}{opc:02X} /{OPS[op]}{' ib' if form == 'imm' else ''}` with `mod = 11`: `{op} r/m{w}, {'imm8' if form == 'imm' else '1' if form == 'one' else 'cl'}`"
    if pre == 'rex': desc += " (`REX.W = 0`, any `REX.B`)"
    elif pre == 'rexw': desc += " (any `REX.B`)"
    desc += (". The count is masked to " + ("6" if w == 64 else "5") +
             " bits; for a zero count the flags are unchanged, otherwise ZF/SF/PF follow the result " +
             "(CF/OF/AF are not stated)")
    return f"""set_option maxHeartbeats 0 in
/-- {desc}. -/
theorem {name} (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) {xs}{hx}(hb : b.extractLsb' 6 2 = 3#2) (hr : b.extractLsb' 3 3 = {OPS[op]}#3) {ib}:
    let m := {m}
    let a := {a}
    let n := ({cnt}) &&& {w-1}#8
    let v := {SYM[op]}
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + {L} ∧
      f' .GPR = {gpr} ∧
      (n ≠ 0 → f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
        f' .PF = Functions.compute_PF (v.setWidth 8)) ∧
      f' .ZMM = f .ZMM ∧ evs = [{', '.join(evs)}]) orc
      [{', '.join(orc)}] f cycle := by
  intro m a n v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try intro hn) <;> (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, {"Functions.blend, " if form == 'one' else ""}m, a, n, v] at *) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'] at *)
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; shift_close) | shift_close

"""

HDR = """import SafeJIT.X86.BridgeShiftBase
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

"""
if __name__ == '__main__':
    doc = sys.argv[1]
    out = HDR.replace("\n\nnamespace", f"\n\n/-! {doc} -/\nnamespace", 1)
    for spec in sys.argv[2:]:
        op, form, pre = spec.split(':')
        out += lemma(op, form, pre)
    print(out + "end SafeJIT.X86")
