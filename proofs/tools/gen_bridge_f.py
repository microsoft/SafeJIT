#!/usr/bin/env python3
# Usage (from proofs/): tools/gen_bridge_f.py JuicySteak/Proc/BridgeF [name,name,...]
# Generate the F/D-extension cycle lemmas, one module per lemma (they build in parallel).
import sys, os
OUT = sys.argv[1]  # directory JuicySteak/Proc/BridgeF
sel = sys.argv[2].split(",") if len(sys.argv) > 2 else None
F = lambda r: f"(fpr f {r}.toNat)"
G = lambda r: f"(gpr f {r}.toNat)"
HDR = "import JuicySteak.Proc.Bridge\nnamespace JuicySteak.Proc\nopen Sail LeanRV64D LeanRV64D.Functions MachCSL\n\n"
PRE = '''  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨fl, hfl⟩ := hfcsr
  obtain ⟨hal, hlo, hhi⟩ := htx
'''
def lemma(name, args, word, post_regs, evs_extra="", inputs="", extra_hyp="", leaf="fp_leaf rd",
          pre=None):
    w = f"({word} : BitVec 32)"
    pre = PRE if pre is None else pre
    return f'''set_option maxHeartbeats 0 in
theorem cycle_{name} (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) {args}{extra_hyp} :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 {w}{evs_extra}] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        {post_regs}) orc
      [⟨4, {w}⟩{inputs}] f cycle := by
{pre}{"  obtain ⟨hdal, ⟨hdlo, hdhi⟩ | ⟨hdlo, hdhi⟩⟩ := hda" + chr(10) + "  all_goals (twalk; " + leaf + ")" if "hda" in extra_hyp else "  twalk" + chr(10) + "  " + leaf}
'''
def fpost(v): return f"(∀ j, gpr f' j = gpr f j) ∧ ∀ j, fpr f' j = fpr (setFpr f rd.toNat ({v})) j"
def gpost(v): return f"(∀ j, gpr f' j = gpr (setGpr f rd.toNat ({v})) j) ∧ ∀ j, fpr f' j = fpr f j"
R3 = "(rd rs1 rs2 : BitVec 5)"
R2 = "(rd rs1 : BitVec 5)"
L = {}
for n, f7, fn in [("fadd_d", 0x01, "riscv_f64Add"), ("fsub_d", 0x05, "riscv_f64Sub"),
                  ("fmul_d", 0x09, "riscv_f64Mul"), ("fdiv_d", 0x0d, "riscv_f64Div")]:
    L[n] = lemma(n, R3, f"{f7:#04x}#7 ++ rs2 ++ rs1 ++ 7#3 ++ rd ++ 0x53#7",
                 fpost(f"({fn} 0#3 {F('rs1')} {F('rs2')}).2"))
L["fsqrt_d"] = lemma("fsqrt_d", R2, "0x2d#7 ++ 0#5 ++ rs1 ++ 7#3 ++ rd ++ 0x53#7",
                     fpost(f"(riscv_f64Sqrt 0#3 {F('rs1')}).2"))
L["fmadd_d"] = lemma("fmadd_d", "(rd rs1 rs2 rs3 : BitVec 5)",
                     "rs3 ++ 1#2 ++ rs2 ++ rs1 ++ 7#3 ++ rd ++ 0x43#7",
                     fpost(f"(riscv_f64MulAdd 0#3 {F('rs1')} {F('rs2')} {F('rs3')}).2"))
SB = "0x8000000000000000#64"; MK = "0x7FFFFFFFFFFFFFFF#64"
for n, f3, s in [("fsgnj_d", 0, F('rs2')), ("fsgnjn_d", 1, f"~~~{F('rs2')}"),
                 ("fsgnjx_d", 2, f"({F('rs1')} ^^^ {F('rs2')})")]:
    L[n] = lemma(n, R3, f"0x11#7 ++ rs2 ++ rs1 ++ {f3}#3 ++ rd ++ 0x53#7",
                 fpost(f"{s} &&& {SB} ||| {F('rs1')} &&& {MK}"))
for n, f3, fn in [("fle_d", 0, "riscv_f64Le"), ("flt_d", 1, "riscv_f64Lt"), ("feq_d", 2, "riscv_f64Eq")]:
    L[n] = lemma(n, R3, f"0x51#7 ++ rs2 ++ rs1 ++ {f3}#3 ++ rd ++ 0x53#7",
                 gpost(f"if ({fn} {F('rs1')} {F('rs2')}).2 then 1#64 else 0#64"))
for n, r2, fn in [("fcvt_w_d", 0, "riscv_f64ToI32"), ("fcvt_wu_d", 1, "riscv_f64ToUi32")]:
    L[n] = lemma(n, R2, f"0x61#7 ++ {r2}#5 ++ rs1 ++ 1#3 ++ rd ++ 0x53#7",
                 gpost(f"({fn} 1#3 {F('rs1')}).2.signExtend 64"))
for n, r2, rm, fn, arg in [("fcvt_d_w", 0, 0, "riscv_i32ToF64", f"{G('rs1')}.extractLsb' 0 32"),
                           ("fcvt_d_wu", 1, 0, "riscv_ui32ToF64", f"{G('rs1')}.extractLsb' 0 32"),
                           ("fcvt_d_l", 2, 7, "riscv_i64ToF64", G('rs1')),
                           ("fcvt_d_lu", 3, 7, "riscv_ui64ToF64", G('rs1'))]:
    L[n] = lemma(n, R2, f"0x69#7 ++ {r2}#5 ++ rs1 ++ {rm}#3 ++ rd ++ 0x53#7",
                 fpost(f"({fn} 0#3 ({arg})).2"))
L["fmv_x_d"] = lemma("fmv_x_d", R2, "0x71#7 ++ 0#5 ++ rs1 ++ 0#3 ++ rd ++ 0x53#7", gpost(F('rs1')))
L["fmv_d_x"] = lemma("fmv_d_x", R2, "0x79#7 ++ 0#5 ++ rs1 ++ 0#3 ++ rd ++ 0x53#7", fpost(G('rs1')))
ad = f"({G('rs1')} + imm.signExtend 64)"
L["fld"] = lemma("fld", "(rd rs1 : BitVec 5) (imm : BitVec 12)", "imm ++ rs1 ++ 3#3 ++ rd ++ 0x07#7",
                 fpost("v"), evs_extra=f", .read akData {ad} 8 v", inputs=", ⟨8, v⟩",
                 extra_hyp=f" (hda : DataAddr {ad} 8) (v : BitVec (8 * 8))")
ads = f"({G('rs1')} + (a ++ b).signExtend 64)"
L["fsd"] = lemma("fsd", "(rs1 rs2 : BitVec 5) (a : BitVec 7) (b : BitVec 5)",
                 "a ++ rs2 ++ rs1 ++ 3#3 ++ b ++ 0x27#7",
                 "(∀ j, gpr f' j = gpr f j) ∧ ∀ j, fpr f' j = fpr f j",
                 evs_extra=f", .write {ads} 8 {F('rs2')}", extra_hyp=f" (hda : DataAddr {ads} 8)",
                 leaf="fp_leaf 0#5")
PREC = PRE.replace("hfcsr,", "-,").replace("  obtain ⟨fl, hfl⟩ := hfcsr\n", "")
FL = " (fl : BitVec 5) (hfl : f .fcsr = fcsrOf fl)"
L["frflags"] = lemma("frflags", "(rd : BitVec 5)", "0x001#12 ++ 0#5 ++ 2#3 ++ rd ++ 0x73#7",
                     gpost("fl.setWidth 64"), extra_hyp=FL, pre=PREC)
L["fsflags"] = lemma("fsflags", "(rd rs1 : BitVec 5)", "0x001#12 ++ rs1 ++ 1#3 ++ rd ++ 0x73#7",
                     gpost("fl.setWidth 64"), extra_hyp=FL, pre=PREC)
def mod(n): return "".join(p.capitalize() for p in n.split("_"))
for n, t in L.items():
    if sel and n not in sel: continue
    open(os.path.join(OUT, mod(n) + ".lean"), "w").write(HDR + t + "\nend JuicySteak.Proc\n")
if not sel:
    open(OUT + ".lean", "w").write("".join(f"import JuicySteak.Proc.BridgeF.{mod(n)}\n" for n in L))
print(" ".join(f"JuicySteak.Proc.BridgeF.{mod(n)}" for n in L if not sel or n in sel))
