/-
The RV64 binary's `Layout`.
-/
import SafeJIT.Sep.Layout
import SafeJIT.RV.Symbols

namespace SafeJIT.Sep
open SafeJIT.Proc

instance rvLayout : Layout where
  cur := &cur#64
  end_ := &«end»#64
  bins := &bins#64
  propNames := &vm_prop_names#64
  nprops := &nprops#64
  rootShape := &root_shape#64
  gcObjs := &gc_objs#64
  gcFns := &gc_fns#64
  gcCount := &gc_count#64
  gcLimit := &gc_limit#64
  gcStk := &gc_stk#64
  gcN := &gc_n#64
  gcCap := &gc_cap#64
  natPrint := &nat_print#64
  natSqrt := &nat_sqrt#64
  natFloor := &nat_floor#64
  natArray := &nat_array#64
  natPush := &nat_push#64
  natClock := &nat_clock#64
  errno := &errno#64

/-! The fields are the symbols' numerals, for `simp` and `bv_omega`. -/

@[simp, bitvec_to_nat] theorem cur_rv : (Layout.cur : Addr) = &cur#64 := rfl
@[simp, bitvec_to_nat] theorem end__rv : (Layout.end_ : Addr) = &«end»#64 := rfl
@[simp, bitvec_to_nat] theorem bins_rv : (Layout.bins : Addr) = &bins#64 := rfl
@[simp, bitvec_to_nat] theorem propNames_rv : (Layout.propNames : Addr) = &vm_prop_names#64 := rfl
@[simp, bitvec_to_nat] theorem nprops_rv : (Layout.nprops : Addr) = &nprops#64 := rfl
@[simp, bitvec_to_nat] theorem rootShape_rv : (Layout.rootShape : Addr) = &root_shape#64 := rfl
@[simp, bitvec_to_nat] theorem gcObjs_rv : (Layout.gcObjs : Addr) = &gc_objs#64 := rfl
@[simp, bitvec_to_nat] theorem gcFns_rv : (Layout.gcFns : Addr) = &gc_fns#64 := rfl
@[simp, bitvec_to_nat] theorem gcCount_rv : (Layout.gcCount : Addr) = &gc_count#64 := rfl
@[simp, bitvec_to_nat] theorem gcLimit_rv : (Layout.gcLimit : Addr) = &gc_limit#64 := rfl
@[simp, bitvec_to_nat] theorem gcStk_rv : (Layout.gcStk : Addr) = &gc_stk#64 := rfl
@[simp, bitvec_to_nat] theorem gcN_rv : (Layout.gcN : Addr) = &gc_n#64 := rfl
@[simp, bitvec_to_nat] theorem gcCap_rv : (Layout.gcCap : Addr) = &gc_cap#64 := rfl
@[simp, bitvec_to_nat] theorem natPrint_rv : (Layout.natPrint : Addr) = &nat_print#64 := rfl
@[simp, bitvec_to_nat] theorem natSqrt_rv : (Layout.natSqrt : Addr) = &nat_sqrt#64 := rfl
@[simp, bitvec_to_nat] theorem natFloor_rv : (Layout.natFloor : Addr) = &nat_floor#64 := rfl
@[simp, bitvec_to_nat] theorem natArray_rv : (Layout.natArray : Addr) = &nat_array#64 := rfl
@[simp, bitvec_to_nat] theorem natPush_rv : (Layout.natPush : Addr) = &nat_push#64 := rfl
@[simp, bitvec_to_nat] theorem natClock_rv : (Layout.natClock : Addr) = &nat_clock#64 := rfl
@[simp, bitvec_to_nat] theorem errno_rv : (Layout.errno : Addr) = &errno#64 := rfl

end SafeJIT.Sep
