#!/usr/bin/env python3
"""Generate bridge lemmas for instructions with a `[base + disp]` ModRM memory
operand (no SIB, no RIP-relative).

Usage: genmem.py DOC spec...   where spec = op:pre:mode
  op   ∈ load (8B), store (89), lea (8D), movsxd (63)
  pre  ∈ rexw, rex, none
  mode ∈ m0 (mod=00, rm ∉ {100,101}), d8 (mod=01), d32 (mod=10)
Writes the Lean file to stdout.
"""
import sys

OPC = {"load": 0x8B, "store": 0x89, "lea": 0x8D, "movsxd": 0x63}
MOD = {"m0": 0, "d8": 1, "d32": 2}
DISP = {"m0": 0, "d8": 1, "d32": 4}
for _k in ("0", "8", "32"):
    _m = {"0": "m0", "8": "d8", "32": "d32"}[_k]
    for _p in ("sn", "sx"):
        MOD[_p + _k], DISP[_p + _k] = MOD[_m], DISP[_m]


def lemma(op, pre, mode):
    opc = OPC[op]
    rex = pre != "none"
    w64 = pre == "rexw"
    name = f"cycle_{op}_{'r64' if w64 else 'r32'}_{mode}{'_rex' if pre == 'rex' else ''}"
    args = ["(htx : TextPC pc)"]
    bytes_ = []
    if rex:
        args.append("(x : BitVec 8)")
        args.append(f"(hx : x.extractLsb' 3 5 = {'0b01001' if w64 else '0b01000'}#5)")
        bytes_.append("x")
    bytes_.append(f"0x{opc:02x}#8")
    args.append("(b : BitVec 8)")
    bytes_.append("b")
    sib = mode[0] == "s"
    if sib:
        args.append(f"(hb : b.extractLsb' 6 2 = {MOD[mode]}#2) (hb4 : b.extractLsb' 0 3 = 4#3)")
        args.append("(s : BitVec 8)")
        bytes_.append("s")
        if mode[1] == "n":
            args.append("(hs : s.extractLsb' 3 3 = 4#3)")
            if rex:
                args.append("(hxx : x.extractLsb' 1 1 = 0#1)")
        else:
            args.append("(hs : s.extractLsb' 3 3 ≠ 4#3)")
        if MOD[mode] == 0:
            args.append("(hs5 : s.extractLsb' 0 3 ≠ 5#3)")
    else:
        args.append(f"(hb : b.extractLsb' 6 2 = {MOD[mode]}#2) (hb4 : b.extractLsb' 0 3 ≠ 4#3)")
        if mode == "m0":
            args.append("(hb5 : b.extractLsb' 0 3 ≠ 5#3)")
    dn = DISP[mode]
    if dn:
        args.append(f"(d : BitVec {8 * dn})")
        bytes_.append("d")
    bb = "s" if sib else "b"
    if rex:
        mi = f"(x.extractLsb' 0 1 ++ {bb}.extractLsb' 0 3).toNat"
        ri = "(x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat"
        xi = "(x.extractLsb' 1 1 ++ s.extractLsb' 3 3).toNat"
    else:
        mi = f"({bb}.extractLsb' 0 3).toNat"
        ri = "(b.extractLsb' 3 3).toNat"
        xi = "(s.extractLsb' 3 3).toNat"
    idx = sib and mode[1] == "x"
    ea_raw = f"(f .GPR)[{mi}]!" + (f" + ((f .GPR)[{xi}]! <<< s.extractLsb' 6 2)" if idx else "") + (" + d.signExtend 64" if dn else "")
    ea_hyp = ea_raw
    if not rex:
        for y in ("b.extractLsb' 0 3", "s.extractLsb' 0 3", "s.extractLsb' 3 3"):
            ea_hyp = ea_hyp.replace(f"({y}).toNat", f"(0#1 ++ {y}).toNat")
    sz = 8 if w64 else 4
    data = []
    if op == "lea":
        assert w64
        gpr = "(f .GPR).set! r ea"
    elif op == "store":
        src = "(f .GPR)[r]!" if w64 else "gpr32 f r"
        gpr = "f .GPR"
        data = [f".write ea {sz} ({src})"]
    else:
        n = 4 if op == "movsxd" else sz
        args.append(f"(v : BitVec {8 * n})")
        val = {"load": "v" if w64 else "v.setWidth 64", "movsxd": "v.signExtend 64"}[op]
        gpr = f"(f .GPR).set! r ({val})"
        data = [f".read akData ea {n} v"]
    if op != "lea":
        args.append(f"(hea : Canonical ({ea_hyp}))")
    ln = len(bytes_) - (1 if dn else 0) + dn
    evs, orcs, off = [], [], 0
    for by in bytes_:
        n = dn if by == "d" else 1
        evs.append(f".read (.AK_ifetch ()) {'pc' if off == 0 else f'(pc + {off})'} {n} {by}")
        orcs.append(f"⟨{n}, {by}⟩")
        off += n
    evs += data
    if data and data[0].startswith(".read"):
        orcs.append(f"⟨{4 if op == 'movsxd' else sz}, v⟩")
    amode = ("[base + index << scale" if idx else "[base") + (" + disp]" if dn else "]")
    if sib and not idx:
        amode += " (SIB, no index)"
    doc = {"load": f"`{'REX.W ' if w64 else 'REX ' if rex else ''}8B /r`: `mov r{64 if w64 else 32}, {amode}`",
           "store": f"`{'REX.W ' if w64 else 'REX ' if rex else ''}89 /r`: `mov {amode}, r{64 if w64 else 32}`",
           "lea": f"`REX.W 8D /r`: `lea r64, {amode}`",
           "movsxd": f"`REX.W 63 /r`: `movsxd r64, dword {amode}`"}[op]
    return f"""set_option maxHeartbeats 0 in
/-- {doc} ({mode}). -/
theorem {name} (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    {' '.join(args)} :
    let m := {mi}
    let r := {ri}
    {f"let ix := {xi}" + chr(10) + "    " if idx else ""}let ea := {ea_raw.replace(mi, 'm').replace(xi, 'ix')}
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + {ln} ∧
      f' .GPR = {gpr} ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [{', '.join(evs)}]) orc
      [{', '.join(orcs)}] f cycle := by
  intro m r {"ix " if idx else ""}ea
  unfold TextPC at htx
  {'unfold Canonical at hea' if op != 'lea' else ''}
  cases h
  {"have hsc : s.extractLsb' 6 2 = 0#2 ∨ s.extractLsb' 6 2 = 1#2 ∨ s.extractLsb' 6 2 = 2#2 ∨ s.extractLsb' 6 2 = 3#2 := by bv_decide" + chr(10) + "  rcases hsc with hsc | hsc | hsc | hsc <;> twalk" if idx else "twalk"}
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, r, {'ix, ' if idx else ''}ea])
    all_goals (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; mem_close) | mem_close
"""


def main():
    doc = sys.argv[1]
    print(f"""import JuicySteakX86.BridgeMemBase

/-! {doc}

Generated by `scripts/genmem.py`; do not edit by hand. -/
namespace JuicySteak.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false
""")
    for spec in sys.argv[2:]:
        print(lemma(*spec.split(":")))
    print("end JuicySteak.X86")


if __name__ == "__main__":
    main()
