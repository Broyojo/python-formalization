import PyLean.CoreLibs.Flp.Model

/-! The generated tables of the slots: Python/slots_generated.c:6-118 and Include/internal/pycore_slots_generated.h, CPython 3.15.2. A number from 111 on has the value of the `default:` of each switch. -/

namespace PyLean.CoreLibs.Slt

/-- _Py_slot_COUNT and Py_slot_invalid -/
def count : Nat := 111
def invalid : Nat := 0xffff
inductive Dt | void | func | ptr | size | int64 | uint64
  deriving DecidableEq, Repr
/-- _PySlot_PROBLEM_HANDLING -/
inductive Hd | allow | deprecated | reject
  deriving DecidableEq, Repr
/-- _PySlot_names -/
def names : List String := [
  "Py_slot_end", "Py_bf_getbuffer/Py_mod_create", "Py_bf_releasebuffer/Py_mod_exec", "Py_mp_ass_subscript/Py_mod_multiple_interpreters", "Py_mp_length/Py_mod_gil", "Py_mp_subscript",
  "Py_nb_absolute", "Py_nb_add", "Py_nb_and", "Py_nb_bool", "Py_nb_divmod", "Py_nb_float", "Py_nb_floor_divide", "Py_nb_index", "Py_nb_inplace_add", "Py_nb_inplace_and",
  "Py_nb_inplace_floor_divide", "Py_nb_inplace_lshift", "Py_nb_inplace_multiply", "Py_nb_inplace_or", "Py_nb_inplace_power", "Py_nb_inplace_remainder", "Py_nb_inplace_rshift",
  "Py_nb_inplace_subtract", "Py_nb_inplace_true_divide", "Py_nb_inplace_xor", "Py_nb_int", "Py_nb_invert", "Py_nb_lshift", "Py_nb_multiply", "Py_nb_negative", "Py_nb_or", "Py_nb_positive",
  "Py_nb_power", "Py_nb_remainder", "Py_nb_rshift", "Py_nb_subtract", "Py_nb_true_divide", "Py_nb_xor", "Py_sq_ass_item", "Py_sq_concat", "Py_sq_contains", "Py_sq_inplace_concat",
  "Py_sq_inplace_repeat", "Py_sq_item", "Py_sq_length", "Py_sq_repeat", "Py_tp_alloc", "Py_tp_base", "Py_tp_bases", "Py_tp_call", "Py_tp_clear", "Py_tp_dealloc", "Py_tp_del",
  "Py_tp_descr_get", "Py_tp_descr_set", "Py_tp_doc", "Py_tp_getattr", "Py_tp_getattro", "Py_tp_hash", "Py_tp_init", "Py_tp_is_gc", "Py_tp_iter", "Py_tp_iternext", "Py_tp_methods",
  "Py_tp_new", "Py_tp_repr", "Py_tp_richcompare", "Py_tp_setattr", "Py_tp_setattro", "Py_tp_str", "Py_tp_traverse", "Py_tp_members", "Py_tp_getset", "Py_tp_free", "Py_nb_matrix_multiply",
  "Py_nb_inplace_matrix_multiply", "Py_am_await", "Py_am_aiter", "Py_am_anext", "Py_tp_finalize", "Py_am_send", "Py_tp_vectorcall", "Py_tp_token", "Py_mod_create", "Py_mod_exec",
  "Py_mod_multiple_interpreters", "Py_mod_gil", "Py_bf_getbuffer", "Py_bf_releasebuffer", "Py_mp_ass_subscript", "Py_mp_length", "Py_slot_subslots", "Py_tp_slots", "Py_mod_slots",
  "Py_tp_name", "Py_tp_basicsize", "Py_tp_extra_basicsize", "Py_tp_itemsize", "Py_tp_flags", "Py_mod_name", "Py_mod_doc", "Py_mod_state_size", "Py_mod_methods", "Py_mod_state_traverse",
  "Py_mod_state_clear", "Py_mod_state_free", "Py_tp_metaclass", "Py_tp_module", "Py_mod_abi", "Py_mod_token"]
/-- _PySlot_resolve_type_slot() -/
def resolveTypeT : List Nat := [
  0, 88, 89, 90, 91, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
  49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 65535, 65535, 65535, 65535, 88, 89, 90, 91, 92,
  93, 65535, 95, 96, 97, 98, 99, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 107, 108, 65535, 65535]
def resolveType (id : Nat) : Nat := resolveTypeT.getD id invalid
/-- _PySlot_resolve_mod_slot() -/
def resolveModT : List Nat := [
  0, 84, 85, 86, 87, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535,
  65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535,
  65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535, 65535,
  65535, 84, 85, 86, 87, 65535, 65535, 65535, 65535, 92, 65535, 94, 65535, 65535, 65535, 65535, 65535, 100, 101, 102, 103, 104, 105, 106, 65535, 65535, 109, 110]
def resolveMod (id : Nat) : Nat := resolveModT.getD id invalid
/-- _PySlot_get_dtype() -/
def dtypeT : List Dt := [
  .void, .void, .void, .void, .void, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func,
  .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .func, .ptr, .ptr, .func, .func, .func, .func,
  .func, .func, .ptr, .func, .func, .func, .func, .func, .func, .func, .ptr, .func, .func, .func, .func, .func, .func, .func, .ptr, .ptr, .func, .func, .func, .func, .func, .func, .func,
  .func, .func, .ptr, .func, .func, .uint64, .uint64, .func, .func, .func, .func, .ptr, .ptr, .ptr, .ptr, .size, .size, .size, .uint64, .ptr, .ptr, .size, .ptr, .func, .func, .func, .ptr,
  .ptr, .ptr, .ptr]
def dtype (id : Nat) : Dt := dtypeT.getD id .void
/-- _PySlot_get_duplicate_handling() -/
def dupHandlingT : List Hd := [
  .reject, .reject, .reject, .reject, .reject, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated,
  .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated,
  .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated,
  .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .reject, .deprecated,
  .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated,
  .reject, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .reject, .allow, .reject, .reject,
  .deprecated, .deprecated, .deprecated, .deprecated, .reject, .reject, .reject, .reject, .reject, .reject, .reject, .reject, .reject, .reject, .reject, .reject, .reject, .reject, .reject,
  .reject, .reject, .allow, .reject]
def dupHandling (id : Nat) : Hd := dupHandlingT.getD id .reject
/-- _PySlot_get_null_handling() -/
def nullHandlingT : List Hd := [
  .allow, .reject, .reject, .reject, .reject, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated,
  .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated,
  .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated,
  .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .allow, .deprecated, .deprecated,
  .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .reject,
  .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .deprecated, .allow, .deprecated, .reject, .allow, .allow, .deprecated,
  .deprecated, .deprecated, .deprecated, .allow, .allow, .allow, .reject, .allow, .allow, .allow, .allow, .reject, .reject, .allow, .reject, .reject, .reject, .reject, .reject, .reject,
  .reject, .reject]
def nullHandling (id : Nat) : Hd := nullHandlingT.getD id .reject
/-- _PySlot_get_must_be_static(): Py_tp_methods, Py_tp_members, Py_tp_getset, Py_mod_methods -/
def mustBeStatic (id : Nat) : Bool := [64, 72, 73, 103].contains id
end PyLean.CoreLibs.Slt
