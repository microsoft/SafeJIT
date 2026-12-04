// The process's memory, as Sail concurrency-interface events.
//
// sail-x86's emulators implement memory with the `__read_mem`/`__write_mem`
// externs (sail-x86.patch makes the Lean model use them too, rather than the V2
// concurrency interface). Here every access becomes a V1 `sail_mem_read`/
// `sail_mem_write` outcome instead,
// tagged with what it is for, so the process language (as for RISC-V) can answer
// it from the address space and check the page's protection: X for a fetch, R for
// a read, W for a write.
//
// Added to the `core` module after extern.sail by tools/regen_model_x86.sh;
// juicy_splice.sail routes the model's memory functions here.

$include <concurrency_interface.sail>

function juicy_pa_bits(x : qword) -> qword = x

instantiation sail_mem_write with
  'pa = qword,
  pa_bits = juicy_pa_bits,
  'translation_summary = unit,
  'arch_ak = unit,
  'abort = unit

instantiation sail_mem_read with
  pa_bits = juicy_pa_bits

instantiation sail_barrier with 'barrier = unit

val juicy_access_kind : PTAccess -> Access_kind(unit)
function juicy_access_kind(access) = match access {
  PT_Execute => AK_ifetch(),
  _ => AK_explicit(struct { variety = AV_plain, strength = AS_normal }),
}

// Read 'n bits ('n a multiple of 8) at `addr`.
val juicy_read : forall 'n, 'n > 0. (implicit('n), qword, PTAccess) -> bits('n)
function juicy_read(n, addr, access) = {
  assert(n % 8 == 0, "juicy: memory accesses are whole bytes");
  let 'w = n / 8;
  assert(w > 0);
  let req : Mem_read_request('w, 64, qword, unit, unit) = struct {
    access_kind = juicy_access_kind(access),
    va = None(),
    pa = addr,
    translation = (),
    size = w,
    tag = false,
  };
  match sail_mem_read(req) {
    Ok((v, _)) => sail_mask(n, v),
    Err() => { assert(false, "juicy: memory read aborted"); sail_zeros(n) },
  }
}

val juicy_write : forall 'n, 'n > 0. (implicit('n), qword, bits('n)) -> unit
function juicy_write(n, addr, data) = {
  assert(n % 8 == 0, "juicy: memory accesses are whole bytes");
  let 'w = n / 8;
  assert(w > 0);
  let req : Mem_write_request('w, 64, qword, unit, unit) = struct {
    access_kind = AK_explicit(struct { variety = AV_plain, strength = AS_normal }),
    va = None(),
    pa = addr,
    translation = (),
    size = w,
    value = Some(sail_mask(8 * w, data)),
    tag = None(),
  };
  match sail_mem_write(req) {
    Ok(_) => (),
    Err() => assert(false, "juicy: memory write aborted"),
  }
}

// MXCSR, which sail-x86 keeps in its harness (the host's own MXCSR), as a
// register.  The floating-point externs stay opaque (X86Extras.lean) and do not
// read it: the engine never executes LDMXCSR, so the rounding mode is fixed.
register juicy_MXCSR : dword = 0x00001F80
