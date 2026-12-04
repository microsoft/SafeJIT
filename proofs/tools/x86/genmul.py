import sys
# `imul` (`0F AF /r`, `6B /r ib`, `69 /r id`), `cltq` (`REX.W 98`), `cqto` (`REX.W 99`) and `mov r64, imm32`
# (`REX.W C7 /0 id`), register forms. `imul` leaves flags unstated (SF/ZF/PF are undefined).
def lemma(op, pre):
    rex = pre != 'none'
    k = 1 if rex else 0
    w = 64 if pre == 'rexw' else 32
    xs = {"none": "", "rex": "(x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) ",
          "rexw": "(x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) "}[pre]
    if rex:
        m = "(x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat"; r = "(x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat"
    else:
        m = "(b.extractLsb' 0 3).toNat"; r = "(b.extractLsb' 3 3).toNat"
    rd = (lambda i: f"(f .GPR)[{i}]!") if w == 64 else (lambda i: f"gpr32 f {i}")
    ext = (lambda v: f"({v})") if w == 64 else (lambda v: f"(({v}).setWidth 64)")
    pfx = {'none': '', 'rex': 'REX ', 'rexw': 'REX.W '}[pre]
    opc = []; imm = None; hb = "(hb : b.extractLsb' 6 2 = 3#2)"; modrm = True
    if op == 'imul':
        opc = [0x0f, 0xaf]; lets = [f"let m := {m}", f"let r := {r}"]; intro = "m r"
        gpr = f"(f .GPR).set! r {ext(rd('r') + ' * ' + rd('m'))}"
        desc = f"`{pfx}0F AF /r` with `mod = 11`: `imul r{w}, r/m{w}`"; name = f"cycle_imul_r{w}" + ("_rex" if pre == 'rex' else "")
    elif op in ('imul8', 'imul32'):
        n = 8 if op == 'imul8' else 32
        opc = [0x6b if n == 8 else 0x69]; imm = n
        lets = [f"let m := {m}", f"let r := {r}"]; intro = "m r"
        gpr = f"(f .GPR).set! r {ext(rd('m') + f' * i.signExtend {w}')}"
        desc = f"`{pfx}{opc[0]:02X} /r {'ib' if n == 8 else 'id'}` with `mod = 11`: `imul r{w}, r/m{w}, imm{n}`"
        name = f"cycle_imul_r{w}_imm{n}"
    elif op == 'cltq':
        opc = [0x98]; modrm = False; lets = []; intro = ""
        gpr = "(f .GPR).set! 0 ((gpr32 f 0).signExtend 64)"
        desc = "`REX.W 98`: `cltq` (`cdqe`)"; name = "cycle_cltq"
    elif op == 'cqto':
        opc = [0x99]; modrm = False; lets = []; intro = ""
        gpr = "(f .GPR).set! 2 (((f .GPR)[0]!.extractLsb' 63 1).signExtend 64)"
        desc = "`REX.W 99`: `cqto` (`cqo`), `RDX` := the sign of `RAX`, replicated"; name = "cycle_cqto"
    elif op == 'movi':
        opc = [0xc7]; imm = 32; hb = "(hb : b.extractLsb' 3 5 = 0b11000#5)"
        lets = [f"let m := {m}"]; intro = "m"
        gpr = "(f .GPR).set! m (i.signExtend 64)"
        desc = "`REX.W C7 /0 id` with `mod = 11`: `mov r64, imm32`, sign-extending"; name = "cycle_mov_r64_simm32"
    def off(j): return "pc" if j == 0 else f"(pc + {j})"
    evs = []; orc = []; j = 0
    if rex: evs.append(".read (.AK_ifetch ()) pc 1 x"); orc.append("⟨1, x⟩"); j = 1
    for c in opc:
        evs.append(f".read (.AK_ifetch ()) {off(j)} 1 0x{c:02x}#8"); orc.append(f"⟨1, 0x{c:02x}#8⟩"); j += 1
    if modrm: evs.append(f".read (.AK_ifetch ()) {off(j)} 1 b"); orc.append("⟨1, b⟩"); j += 1
    if imm:
        evs.append(f".read (.AK_ifetch ()) {off(j)} {imm // 8} i"); orc.append(f"⟨{imm // 8}, i⟩"); j += imm // 8
    args = xs + ("(b : BitVec 8) " + hb if modrm else "") + (f" (i : BitVec {imm})" if imm else "")
    letstr = "".join(f"{l}\n    " for l in lets)
    intro_line = f"  intro {intro}\n" if intro else ""
    simp_names = ", ".join(intro.split()) + (", " if intro else "")
    return f"""set_option maxHeartbeats 0 in
/-- {desc}. -/
theorem {name} (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) {args} :
    {letstr}TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + {j} ∧
      f' .GPR = {gpr} ∧
      f' .ZMM = f .ZMM ∧ evs = [{', '.join(evs)}]) orc
      [{', '.join(orc)}] f cycle := by
{intro_line}  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gprAt, {simp_names}idx_op]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · (try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
      simp only [vectorUpdate]; congr 1
      (try simp only [Functions.sign_extend, Functions.zero_extend, Sail.BitVec.signExtend, Sail.BitVec.zeroExtend,
        Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.signExtend_eq, BitVec.setWidth_eq, Functions.sail_mask,
        Sail.BitVec.truncate, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
        to_bits_truncate_mul, Functions.RAX, access_extract, Nat.reduceLT])
      (try twalk_fold)
      all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

"""

if __name__ == '__main__':
    specs = [s.split(':') for s in sys.argv[1:]]
    print("import SafeJIT.X86.BridgeMulBase\nnamespace SafeJIT.X86\nopen LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk\n\n"
          "set_option linter.unusedSimpArgs false\n\n/-! `imul`, `cltq`, `cqto` and sign-extending `mov r64, imm32`, register forms. -/\n\n"
          + "".join(lemma(op, pre) for op, pre in specs) + "end SafeJIT.X86")
