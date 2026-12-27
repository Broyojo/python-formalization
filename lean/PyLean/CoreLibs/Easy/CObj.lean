import PyLean.CoreLibs.Easy.CMem

/-! The C functions with a small body, CPython 3.15.2, file by file. -/

namespace PyLean.CoreLibs.Easy.C

def arg (k : Nat) (a : List Nat) : Nat := a.getD k 0
/-- `self->n->...`: a NULL there is never read, as the statements assume it is none. -/
def via (self : Nat) (n : String) (m : Mem) (k : Nat → Out) : Out := match m.p self n with
  | some d => k d
  | none => .void
/-- `PyDateTime_GET_MONTH`, `Include/datetime.h:124`. -/
def GET_MONTH (self : Nat) (m : Mem) : Int := m.i self "data[2]"
/-- `PyDateTime_GET_DAY`, `Include/datetime.h:125`. -/
def GET_DAY (self : Nat) (m : Mem) : Int := m.i self "data[3]"
/-- `PyDateTime_DATE_GET_HOUR`, `Include/datetime.h:127`. -/
def DATE_GET_HOUR (self : Nat) (m : Mem) : Int := m.i self "data[4]"
/-- `PyDateTime_DATE_GET_MINUTE`, `Include/datetime.h:128`. -/
def DATE_GET_MINUTE (self : Nat) (m : Mem) : Int := m.i self "data[5]"
/-- `PyDateTime_DATE_GET_SECOND`, `Include/datetime.h:129`. -/
def DATE_GET_SECOND (self : Nat) (m : Mem) : Int := m.i self "data[6]"
/-- `PyDateTime_TIME_GET_HOUR`, `Include/datetime.h:139`. -/
def TIME_GET_HOUR (self : Nat) (m : Mem) : Int := m.i self "data[0]"
/-- `PyDateTime_TIME_GET_MINUTE`, `Include/datetime.h:140`. -/
def TIME_GET_MINUTE (self : Nat) (m : Mem) : Int := m.i self "data[1]"
/-- `PyDateTime_TIME_GET_SECOND`, `Include/datetime.h:141`. -/
def TIME_GET_SECOND (self : Nat) (m : Mem) : Int := m.i self "data[2]"
theorem setP_row (n : String) (self x : Nat) (m : Mem) : let r := ((Out.void, m.setP self n (if arg 0 [x] = 0 then none else some (arg 0 [x]))) : Out × Mem);
    r.1 = .void ∧ r.2.p self n = (if x = 0 then none else some x) ∧ (∀ b k, b ≠ self ∨ k ≠ n → r.2.p b k = m.p b k) ∧ r.2.i = m.i ∧ r.2.t = m.t ∧ r.2.none = m.none ∧ r.2.room = m.room := by
  refine ⟨rfl, by simp [Mem.setP, arg], fun b k h => ?_, rfl, rfl, rfl, rfl⟩
  have : ¬ (b = self ∧ k = n) := fun g => h.elim (fun e => e g.1) (fun e => e g.2)
  simp only [Mem.setP, if_neg this]
/-- `_dec_mpd_radix`, `Modules/_decimal/_decimal.c:5158-5169`: the allocation, then sign, coefficient and exponent of `_dec_settriple(result, MPD_POS, 10, 0)`. -/
def radix (m : Mem) : Out := if m.room then .dec 0 10 0 else .noMemory

/-! ### Modules/_collectionsmodule.c -/

/-- `deque_len`, :1239-1243. -/
def collectionsmodule_deque_len : Fn := fun self _ m => (.c (m.i self "ob_size"), m)
/-- `dequeiter_len`, :2046-2051. -/
def collectionsmodule_dequeiter_len : Fn := fun self _ m => (newInt (m.i self "counter") m, m)
def collectionsmodule_row : Prop :=
  (∀ self a m, collectionsmodule_deque_len self a m = (.c (m.i self "ob_size"), m)) ∧
  (∀ self a m, collectionsmodule_dequeiter_len self a m = (newInt (m.i self "counter") m, m)) ∧
  CPins
theorem collectionsmodule_row_proven : collectionsmodule_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Modules/_datetimemodule.c -/

/-- `date_month`, :3198-3202. -/
def datetimemodule_date_month : Fn := fun self _ m => (newInt (GET_MONTH self m) m, m)
/-- `date_day`, :3205-3209. -/
def datetimemodule_date_day : Fn := fun self _ m => (newInt (GET_DAY self m) m, m)
/-- `time_hour`, :4620-4624. -/
def datetimemodule_time_hour : Fn := fun self _ m => (newInt (TIME_GET_HOUR self m) m, m)
/-- `time_minute`, :4627-4631. -/
def datetimemodule_time_minute : Fn := fun self _ m => (newInt (TIME_GET_MINUTE self m) m, m)
/-- `py_time_second`, :4635-4639. -/
def datetimemodule_py_time_second : Fn := fun self _ m => (newInt (TIME_GET_SECOND self m) m, m)
/-- `time_fold`, :4657-4661. -/
def datetimemodule_time_fold : Fn := fun self _ m => (newInt (m.i self "fold") m, m)
/-- `datetime_hour`, :5398-5402. -/
def datetimemodule_datetime_hour : Fn := fun self _ m => (newInt (DATE_GET_HOUR self m) m, m)
/-- `datetime_minute`, :5405-5409. -/
def datetimemodule_datetime_minute : Fn := fun self _ m => (newInt (DATE_GET_MINUTE self m) m, m)
/-- `datetime_second`, :5412-5416. -/
def datetimemodule_datetime_second : Fn := fun self _ m => (newInt (DATE_GET_SECOND self m) m, m)
/-- `datetime_fold`, :5434-5438. -/
def datetimemodule_datetime_fold : Fn := fun self _ m => (newInt (m.i self "fold") m, m)
def datetimemodule_row : Prop :=
  (∀ self a m, datetimemodule_date_month self a m = (newInt (m.i self "data[2]") m, m)) ∧
  (∀ self a m, datetimemodule_date_day self a m = (newInt (m.i self "data[3]") m, m)) ∧
  (∀ self a m, datetimemodule_time_hour self a m = (newInt (m.i self "data[0]") m, m)) ∧
  (∀ self a m, datetimemodule_time_minute self a m = (newInt (m.i self "data[1]") m, m)) ∧
  (∀ self a m, datetimemodule_py_time_second self a m = (newInt (m.i self "data[2]") m, m)) ∧
  (∀ self a m, datetimemodule_time_fold self a m = (newInt (m.i self "fold") m, m)) ∧
  (∀ self a m, datetimemodule_datetime_hour self a m = (newInt (m.i self "data[4]") m, m)) ∧
  (∀ self a m, datetimemodule_datetime_minute self a m = (newInt (m.i self "data[5]") m, m)) ∧
  (∀ self a m, datetimemodule_datetime_second self a m = (newInt (m.i self "data[6]") m, m)) ∧
  (∀ self a m, datetimemodule_datetime_fold self a m = (newInt (m.i self "fold") m, m)) ∧
  Small ∧
  CPins
theorem datetimemodule_row_proven : datetimemodule_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, small, cPins⟩

/-! ### Modules/_decimal/_decimal.c -/

/-- `context_getcapitals`, :908-911. -/
def decimal_context_getcapitals : Fn := fun self _ m => (newInt (m.i self "capitals") m, m)
/-- `_decimal_Decimal_canonical_impl`, :5138-5142. -/
def decimal__decimal_Decimal_canonical_impl : Fn := fun self _ m => (.ptr (some self), m)
/-- `_decimal_Decimal_conjugate_impl`, :5151-5155. -/
def decimal__decimal_Decimal_conjugate_impl : Fn := fun self _ m => (.ptr (some self), m)
/-- `_dec_mpd_radix`, :5158-5169. -/
def decimal__dec_mpd_radix : Fn := fun _ _ m => (radix m, m)
/-- `_decimal_Decimal_radix_impl`, :5183-5188. -/
def decimal__decimal_Decimal_radix_impl : Fn := fun _ _ m => (radix m, m)
/-- `_decimal_Decimal___copy___impl`, :5780-5784. -/
def decimal__decimal_Decimal___copy___impl : Fn := fun self _ m => (.ptr (some self), m)
/-- `_decimal_Decimal___deepcopy__`, :5795-5799. -/
def decimal__decimal_Decimal___deepcopy__ : Fn := fun self _ m => (.ptr (some self), m)
/-- `dec_real`, :6006-6009. -/
def decimal_dec_real : Fn := fun self _ m => (.ptr (some self), m)
/-- `_decimal_Context_radix_impl`, :6834-6839. -/
def decimal__decimal_Context_radix_impl : Fn := fun _ _ m => (radix m, m)
def decimal_row : Prop :=
  (∀ self a m, decimal_context_getcapitals self a m = (newInt (m.i self "capitals") m, m)) ∧
  (∀ self a m, decimal__decimal_Decimal_canonical_impl self a m = (.ptr (some self), m)) ∧
  (∀ self a m, decimal__decimal_Decimal_conjugate_impl self a m = (.ptr (some self), m)) ∧
  (∀ self a m, decimal__dec_mpd_radix self a m = (fresh (.dec 0 10 0) m, m)) ∧
  (∀ self a m, decimal__decimal_Decimal_radix_impl self a m = (fresh (.dec 0 10 0) m, m)) ∧
  (∀ self a m, decimal__decimal_Decimal___copy___impl self a m = (.ptr (some self), m)) ∧
  (∀ self a m, decimal__decimal_Decimal___deepcopy__ self a m = (.ptr (some self), m)) ∧
  (∀ self a m, decimal_dec_real self a m = (.ptr (some self), m)) ∧
  (∀ self a m, decimal__decimal_Context_radix_impl self a m = (fresh (.dec 0 10 0) m, m)) ∧
  IsSpace ∧
  CPins
theorem decimal_row_proven : decimal_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, isSpace, cPins⟩

/-! ### Modules/_functoolsmodule.c -/

/-- `placeholder_repr`, :63-66. -/
def functoolsmodule_placeholder_repr : Fn := fun _ _ m => (fresh (.str "Placeholder") m, m)
/-- `keyobject_text_signature`, :949-952. -/
def functoolsmodule_keyobject_text_signature : Fn := fun _ _ m => (fresh (.str "(obj)") m, m)
/-- `lru_cache_copy`, :1821-1824. -/
def functoolsmodule_lru_cache_copy : Fn := fun self _ m => (.ptr (some self), m)
/-- `lru_cache_deepcopy`, :1827-1830. -/
def functoolsmodule_lru_cache_deepcopy : Fn := fun self _ m => (.ptr (some self), m)
def functoolsmodule_row : Prop :=
  (∀ self a m, functoolsmodule_placeholder_repr self a m = (fresh (.str "Placeholder") m, m)) ∧
  (∀ self a m, functoolsmodule_keyobject_text_signature self a m = (fresh (.str "(obj)") m, m)) ∧
  (∀ self a m, functoolsmodule_lru_cache_copy self a m = (.ptr (some self), m)) ∧
  (∀ self a m, functoolsmodule_lru_cache_deepcopy self a m = (.ptr (some self), m)) ∧
  CPins
theorem functoolsmodule_row_proven : functoolsmodule_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Modules/_io/iobase.c -/

/-- `_io__IOBase_seekable_impl`, :407-411. -/
def iobase__io__IOBase_seekable_impl : Fn := fun _ _ m => (.static "False", m)
/-- `_io__IOBase_readable_impl`, :439-443. -/
def iobase__io__IOBase_readable_impl : Fn := fun _ _ m => (.static "False", m)
/-- `_io__IOBase_writable_impl`, :472-476. -/
def iobase__io__IOBase_writable_impl : Fn := fun _ _ m => (.static "False", m)
def iobase_row : Prop :=
  (∀ self a m, iobase__io__IOBase_seekable_impl self a m = (.static "False", m)) ∧
  (∀ self a m, iobase__io__IOBase_readable_impl self a m = (.static "False", m)) ∧
  (∀ self a m, iobase__io__IOBase_writable_impl self a m = (.static "False", m)) ∧
  CPins
theorem iobase_row_proven : iobase_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Modules/_io/textio.c -/

/-- `_io__TextIOBase_encoding_get_impl`, :147-151. -/
def textio__io__TextIOBase_encoding_get_impl : Fn := fun _ _ m => (.static "None", m)
/-- `_io__TextIOBase_errors_get_impl`, :181-185. -/
def textio__io__TextIOBase_errors_get_impl : Fn := fun _ _ m => (.static "None", m)
def textio_row : Prop :=
  (∀ self a m, textio__io__TextIOBase_encoding_get_impl self a m = (.static "None", m)) ∧
  (∀ self a m, textio__io__TextIOBase_errors_get_impl self a m = (.static "None", m)) ∧
  CPins
theorem textio_row_proven : textio_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Modules/_operator.c -/

/-- `_operator_is__impl`, :711-716. -/
def operator__operator_is__impl : Fn := fun _ a m => (pyBool (decide (arg 0 a = arg 1 a)), m)
/-- `_operator_is_not_impl`, :725-731. -/
def operator__operator_is_not_impl : Fn := fun _ a m => (pyBool (decide (arg 0 a ≠ arg 1 a)), m)
/-- `_operator_is_none`, :740-745. -/
def operator__operator_is_none : Fn := fun _ a m => (pyBool (decide (arg 0 a = m.none)), m)
/-- `_operator_is_not_none`, :754-759. -/
def operator__operator_is_not_none : Fn := fun _ a m => (pyBool (!(decide (arg 0 a = m.none))), m)
/-- `text_signature`, :1004-1007. -/
def operator_text_signature : Fn := fun _ _ m => (fresh (.str "(obj, /)") m, m)
def operator_row : Prop :=
  (∀ self a m, operator__operator_is__impl self a m = (pyBool (decide (arg 0 a = arg 1 a)), m)) ∧
  (∀ self a m, operator__operator_is_not_impl self a m = (pyBool (decide (arg 0 a ≠ arg 1 a)), m)) ∧
  (∀ self a m, operator__operator_is_none self a m = (pyBool (decide (arg 0 a = m.none)), m)) ∧
  (∀ self a m, operator__operator_is_not_none self a m = (pyBool (decide (arg 0 a ≠ m.none)), m)) ∧
  (∀ self a m, operator_text_signature self a m = (fresh (.str "(obj, /)") m, m)) ∧
  CPins
theorem operator_row_proven : operator_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Modules/_pickle.c -/

/-- `PyMemoTable_Size`, :808-811. -/
def pickle_PyMemoTable_Size : Fn := fun self _ m => (.c (m.i self "mt_used"), m)
def pickle_row : Prop :=
  (∀ self a m, pickle_PyMemoTable_Size self a m = (.c (m.i self "mt_used"), m)) ∧
  CPins
theorem pickle_row_proven : pickle_row := ⟨fun _ _ _ => rfl, cPins⟩

/-! ### Modules/_sre/sre.c -/

/-- `get_sre_module_state`, :386-391. -/
def sre_get_sre_module_state : Fn := fun self _ m => (.ptr (m.p self "md_state"), m)
/-- `_sre_getcodesize_impl`, :419-423. -/
def sre__sre_getcodesize_impl : Fn := fun _ _ m => (.c 4, m)
/-- `_sre_SRE_Pattern___copy___impl`, :1475-1479. -/
def sre__sre_SRE_Pattern___copy___impl : Fn := fun self _ m => (.ptr (some self), m)
/-- `_sre_SRE_Pattern___deepcopy___impl`, :1490-1494. -/
def sre__sre_SRE_Pattern___deepcopy___impl : Fn := fun self _ m => (.ptr (some self), m)
/-- `_sre_SRE_Match___copy___impl`, :2644-2648. -/
def sre__sre_SRE_Match___copy___impl : Fn := fun self _ m => (.ptr (some self), m)
/-- `_sre_SRE_Match___deepcopy___impl`, :2659-2663. -/
def sre__sre_SRE_Match___deepcopy___impl : Fn := fun self _ m => (.ptr (some self), m)
def sre_row : Prop :=
  (∀ self a m, sre_get_sre_module_state self a m = (.ptr (m.p self "md_state"), m)) ∧
  (∀ self a m, sre__sre_getcodesize_impl self a m = (.c 4, m)) ∧
  (∀ self a m, sre__sre_SRE_Pattern___copy___impl self a m = (.ptr (some self), m)) ∧
  (∀ self a m, sre__sre_SRE_Pattern___deepcopy___impl self a m = (.ptr (some self), m)) ∧
  (∀ self a m, sre__sre_SRE_Match___copy___impl self a m = (.ptr (some self), m)) ∧
  (∀ self a m, sre__sre_SRE_Match___deepcopy___impl self a m = (.ptr (some self), m)) ∧
  CPins
theorem sre_row_proven : sre_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Modules/arraymodule.c -/

/-- `array_length`, :1018-1021. -/
def arraymodule_array_length : Fn := fun self _ m => (.c (m.i self "ob_size"), m)
/-- `array_get_typecode`, :2650-2655. -/
def arraymodule_array_get_typecode : Fn := fun self _ m => (via self "ob_descr" m fun d => newStr (m.t d "typecode") m, m)
/-- `array_get_itemsize`, :2658-2662. -/
def arraymodule_array_get_itemsize : Fn := fun self _ m => (via self "ob_descr" m fun d => newInt (m.i d "itemsize") m, m)
def arraymodule_row : Prop :=
  (∀ self a m, arraymodule_array_length self a m = (.c (m.i self "ob_size"), m)) ∧
  (∀ self a m d, m.p self "ob_descr" = some d → let t := m.t d "typecode"
    (t.length = 1 → arraymodule_array_get_typecode self a m = (.str t, m)) ∧
    (t.length = 2 → arraymodule_array_get_typecode self a m = (if m.room then .str t else .noMemory, m))) ∧
  (∃ self a m, m.p self "ob_descr" = some 1 ∧ (m.t 1 "typecode").length = 1 ∧ (arraymodule_array_get_typecode self a m).1 ≠ fresh (.str (m.t 1 "typecode")) m) ∧
  (∀ self a m d, m.p self "ob_descr" = some d → arraymodule_array_get_itemsize self a m = (newInt (m.i d "itemsize") m, m)) ∧
  CPins
theorem arraymodule_row_proven : arraymodule_row := ⟨fun _ _ _ => rfl,
  by intro self a m d h; dsimp only; constructor <;> intro e <;> simp [arraymodule_array_get_typecode, via, h, newStr, fresh, e],
  ⟨0, [], ⟨fun _ _ => 0, fun _ _ => some 1, fun _ _ => "b", 0, false⟩, rfl, by decide, by decide⟩, by intro self a m d h; simp only [arraymodule_array_get_itemsize, via, h], cPins⟩

/-! ### Objects/bytearrayobject.c -/

/-- `PyByteArray_Size`, :209-215. -/
def bytearrayobject_PyByteArray_Size : Fn := fun self _ m => (.c (m.i self "ob_size"), m)
def bytearrayobject_row : Prop :=
  (∀ self a m, bytearrayobject_PyByteArray_Size self a m = (.c (m.i self "ob_size"), m)) ∧
  CPins
theorem bytearrayobject_row_proven : bytearrayobject_row := ⟨fun _ _ _ => rfl, cPins⟩

/-! ### Objects/bytesobject.c -/

/-- `bytes_length`, :1528-1532. -/
def bytesobject_bytes_length : Fn := fun self _ m => (.c (m.i self "ob_size"), m)
/-- `PyBytesWriter_GetSize`, :3950-3955. -/
def bytesobject_PyBytesWriter_GetSize : Fn := fun self _ m => (.c (m.i self "size"), m)
def bytesobject_row : Prop :=
  (∀ self a m, bytesobject_bytes_length self a m = (.c (m.i self "ob_size"), m)) ∧
  (∀ self a m, bytesobject_PyBytesWriter_GetSize self a m = (.c (m.i self "size"), m)) ∧
  CPins
theorem bytesobject_row_proven : bytesobject_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Objects/dictobject.c -/

/-- `set_keys`, :272-275. The address 0 is NULL. -/
def dictobject_set_keys : Fn := fun self a m => (.void, m.setP self "ma_keys" (if arg 0 a = 0 then none else some (arg 0 a)))
/-- `set_values`, :278-281. The address 0 is NULL. -/
def dictobject_set_values : Fn := fun self a m => (.void, m.setP self "ma_values" (if arg 0 a = 0 then none else some (arg 0 a)))
/-- `load_keys_nentries`, :284-287. -/
def dictobject_load_keys_nentries : Fn := fun self _ m => (via self "ma_keys" m fun k => .c (m.i k "dk_nentries"), m)
/-- `unicode_get_hash`, :441-444. -/
def dictobject_unicode_get_hash : Fn := fun self _ m => (.c (m.i self "hash"), m)
/-- `dict_length`, :3744-3747. -/
def dictobject_dict_length : Fn := fun self _ m => (.c (m.i self "ma_used"), m)
/-- `frozendict_length`, :3750-3753. -/
def dictobject_frozendict_length : Fn := fun self _ m => (.c (m.i self "ma_used"), m)
def dictobject_row : Prop :=
  (∀ self x m, let r := dictobject_set_keys self [x] m; r.1 = .void ∧ r.2.p self "ma_keys" = (if x = 0 then none else some x) ∧ (∀ b n, b ≠ self ∨ n ≠ "ma_keys" → r.2.p b n = m.p b n) ∧
    r.2.i = m.i ∧ r.2.t = m.t ∧ r.2.none = m.none ∧ r.2.room = m.room) ∧
  (∀ self x m, let r := dictobject_set_values self [x] m; r.1 = .void ∧ r.2.p self "ma_values" = (if x = 0 then none else some x) ∧ (∀ b n, b ≠ self ∨ n ≠ "ma_values" → r.2.p b n = m.p b n) ∧
    r.2.i = m.i ∧ r.2.t = m.t ∧ r.2.none = m.none ∧ r.2.room = m.room) ∧
  (∀ self a m d, m.p self "ma_keys" = some d → dictobject_load_keys_nentries self a m = (.c (m.i d "dk_nentries"), m)) ∧
  (∀ self a m, dictobject_unicode_get_hash self a m = (.c (m.i self "hash"), m)) ∧
  (∀ self a m, dictobject_dict_length self a m = (.c (m.i self "ma_used"), m)) ∧
  (∀ self a m, dictobject_frozendict_length self a m = (.c (m.i self "ma_used"), m)) ∧
  CPins
theorem dictobject_row_proven : dictobject_row := ⟨setP_row _, setP_row _, by intro self a m d h; simp only [dictobject_load_keys_nentries, via, h], fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Objects/exceptions.c -/

/-- `PyException_GetTraceback`, :515-522. -/
def exceptions_PyException_GetTraceback : Fn := fun self _ m => (.ptr (m.p self "traceback"), m)
/-- `PyException_GetCause`, :536-543. -/
def exceptions_PyException_GetCause : Fn := fun self _ m => (.ptr (m.p self "cause"), m)
/-- `PyException_GetContext`, :557-564. -/
def exceptions_PyException_GetContext : Fn := fun self _ m => (.ptr (m.p self "context"), m)
/-- `PyException_GetArgs`, :576-583. -/
def exceptions_PyException_GetArgs : Fn := fun self _ m => (.ptr (m.p self "args"), m)
/-- `PyExceptionClass_Name`, :595-599. -/
def exceptions_PyExceptionClass_Name : Fn := fun self _ m => (.chars (m.t self "tp_name"), m)
def exceptions_row : Prop :=
  (∀ self a m, exceptions_PyException_GetTraceback self a m = (.ptr (m.p self "traceback"), m)) ∧
  (∀ self a m, exceptions_PyException_GetCause self a m = (.ptr (m.p self "cause"), m)) ∧
  (∀ self a m, exceptions_PyException_GetContext self a m = (.ptr (m.p self "context"), m)) ∧
  (∀ self a m, exceptions_PyException_GetArgs self a m = (.ptr (m.p self "args"), m)) ∧
  (∀ self a m, exceptions_PyExceptionClass_Name self a m = (.chars (m.t self "tp_name"), m)) ∧
  CPins
theorem exceptions_row_proven : exceptions_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Objects/floatobject.c -/

/-- `float___getnewargs___impl`, :1665-1669. -/
def floatobject_float___getnewargs___impl : Fn := fun self _ m => (fresh (.tuple1 (.float (m.i self "ob_fval"))) m, m)
/-- `float_getimag`, :1710-1713. -/
def floatobject_float_getimag : Fn := fun _ _ m => (fresh (.float 0) m, m)
def floatobject_row : Prop :=
  (∀ self a m, floatobject_float___getnewargs___impl self a m = (fresh (.tuple1 (.float (m.i self "ob_fval"))) m, m)) ∧
  (∀ self a m, floatobject_float_getimag self a m = (fresh (.float 0) m, m)) ∧
  CPins
theorem floatobject_row_proven : floatobject_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Objects/genobject.c -/

/-- `_PyGen_GetCode`, :69-71. -/
def genobject__PyGen_GetCode : Fn := fun self _ m => (.ptr (m.p self "gi_iframe.f_executable"), m)
/-- `PyGen_GetCode`, :74-79. -/
def genobject_PyGen_GetCode : Fn := fun self _ m => (.ptr (m.p self "gi_iframe.f_executable"), m)
/-- `gen_get_name`, :837-842. -/
def genobject_gen_get_name : Fn := fun self _ m => (.ptr (m.p self "gi_name"), m)
/-- `gen_get_qualname`, :864-869. -/
def genobject_gen_get_qualname : Fn := fun self _ m => (.ptr (m.p self "gi_qualname"), m)
def genobject_row : Prop :=
  (∀ self a m, genobject__PyGen_GetCode self a m = (.ptr (m.p self "gi_iframe.f_executable"), m)) ∧
  (∀ self a m, genobject_PyGen_GetCode self a m = (.ptr (m.p self "gi_iframe.f_executable"), m)) ∧
  (∀ self a m, genobject_gen_get_name self a m = (.ptr (m.p self "gi_name"), m)) ∧
  (∀ self a m, genobject_gen_get_qualname self a m = (.ptr (m.p self "gi_qualname"), m)) ∧
  CPins
theorem genobject_row_proven : genobject_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Objects/longobject.c -/

/-- `long_get0`, :6073-6076. -/
def longobject_long_get0 : Fn := fun _ _ m => (newInt 0 m, m)
/-- `long_get1`, :6079-6082. -/
def longobject_long_get1 : Fn := fun _ _ m => (newInt 1 m, m)
/-- `int_is_integer_impl`, :6526-6530. -/
def longobject_int_is_integer_impl : Fn := fun _ _ m => (.static "True", m)
def longobject_row : Prop :=
  (∀ self a m, longobject_long_get0 self a m = (.int 0, m)) ∧
  (∀ self a m, longobject_long_get1 self a m = (.int 1, m)) ∧
  (∀ self a m, longobject_int_is_integer_impl self a m = (.static "True", m)) ∧
  CPins
theorem longobject_row_proven : longobject_row := ⟨fun _ _ m => by rw [longobject_long_get0, small _ m (by decide) (by decide)], fun _ _ m => by rw [longobject_long_get1, small _ m (by decide) (by decide)], fun _ _ _ => rfl, cPins⟩

/-! ### Objects/setobject.c -/

/-- `set_len`, :822-826. -/
def setobject_set_len : Fn := fun self _ m => (.c (m.i self "used"), m)
def setobject_row : Prop :=
  (∀ self a m, setobject_set_len self a m = (.c (m.i self "used"), m)) ∧
  CPins
theorem setobject_row_proven : setobject_row := ⟨fun _ _ _ => rfl, cPins⟩

/-! ### Objects/sliceobject.c -/

/-- `ellipsis_repr`, :49-52. -/
def sliceobject_ellipsis_repr : Fn := fun _ _ m => (fresh (.str "Ellipsis") m, m)
/-- `ellipsis_reduce`, :55-58. -/
def sliceobject_ellipsis_reduce : Fn := fun _ _ m => (fresh (.str "Ellipsis") m, m)
def sliceobject_row : Prop :=
  (∀ self a m, sliceobject_ellipsis_repr self a m = (fresh (.str "Ellipsis") m, m)) ∧
  (∀ self a m, sliceobject_ellipsis_reduce self a m = (fresh (.str "Ellipsis") m, m)) ∧
  CPins
theorem sliceobject_row_proven : sliceobject_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Objects/tupleobject.c -/

/-- `tuple_get_empty`, :69-72. -/
def tupleobject_tuple_get_empty : Fn := fun _ _ m => (.static "tuple_empty", m)
/-- `maybe_tracked`, :166-169. -/
def tupleobject_maybe_tracked : Fn := fun self _ m => (via self "ob_type" m fun d => .c (if (m.i d "tp_flags").toNat.testBit 14 then 1 else 0), m)
/-- `tuple_length`, :417-421. -/
def tupleobject_tuple_length : Fn := fun self _ m => (.c (m.i self "ob_size"), m)
def tupleobject_row : Prop :=
  (∀ self a m, tupleobject_tuple_get_empty self a m = (.static "tuple_empty", m)) ∧
  (∀ self a m d, m.p self "ob_type" = some d → tupleobject_maybe_tracked self a m = (.c (if (m.i d "tp_flags").toNat.testBit 14 then 1 else 0), m)) ∧
  (∀ self a m, tupleobject_tuple_length self a m = (.c (m.i self "ob_size"), m)) ∧
  CPins
theorem tupleobject_row_proven : tupleobject_row := ⟨fun _ _ _ => rfl, by intro self a m d h; simp only [tupleobject_maybe_tracked, via, h], fun _ _ _ => rfl, cPins⟩

/-! ### Objects/unicodeobject.c -/

/-- `_PyUnicode_GetEmpty`, :202-206. -/
def unicodeobject__PyUnicode_GetEmpty : Fn := fun _ _ m => (.static "str_empty", m)
/-- `get_interned_dict`, :211-214. -/
def unicodeobject_get_interned_dict : Fn := fun self _ m => (.ptr (m.p self "interned_strings"), m)
/-- `PyUnicode_GetDefaultEncoding`, :4273-4276. -/
def unicodeobject_PyUnicode_GetDefaultEncoding : Fn := fun _ _ m => (.chars "utf-8", m)
/-- `unicode_isascii_impl`, :11784-11788. -/
def unicodeobject_unicode_isascii_impl : Fn := fun self _ m => (pyBool (decide (m.i self "state.ascii" ≠ 0)), m)
/-- `unicode_length`, :12275-12278. -/
def unicodeobject_unicode_length : Fn := fun self _ m => (.c (m.i self "length"), m)
def unicodeobject_row : Prop :=
  (∀ self a m, unicodeobject__PyUnicode_GetEmpty self a m = (.static "str_empty", m)) ∧
  (∀ self a m, unicodeobject_get_interned_dict self a m = (.ptr (m.p self "interned_strings"), m)) ∧
  (∀ self a m, unicodeobject_PyUnicode_GetDefaultEncoding self a m = (.chars "utf-8", m)) ∧
  (∀ self a m, unicodeobject_unicode_isascii_impl self a m = (pyBool (decide (m.i self "state.ascii" ≠ 0)), m)) ∧
  (∀ self a m, unicodeobject_unicode_length self a m = (.c (m.i self "length"), m)) ∧
  CPins
theorem unicodeobject_row_proven : unicodeobject_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Parser/action_helpers.c -/

/-- `_PyPegen_dummy_name`, :13-16. -/
def action_helpers__PyPegen_dummy_name : Fn := fun _ _ m => (.static "_PyRuntime.parser.dummy_name", m)
/-- `_PyPegen_seq_first_item`, :116-119. -/
def action_helpers__PyPegen_seq_first_item : Fn := fun self _ m => (.ptr (m.p self "elements[0]"), m)
def action_helpers_row : Prop :=
  (∀ self a m, action_helpers__PyPegen_dummy_name self a m = (.static "_PyRuntime.parser.dummy_name", m)) ∧
  (∀ self a m, action_helpers__PyPegen_seq_first_item self a m = (.ptr (m.p self "elements[0]"), m)) ∧
  CPins
theorem action_helpers_row_proven : action_helpers_row := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, cPins⟩

/-! ### Python/_warnings.c -/

/-- `warnings_get_state`, :61-64. -/
def warnings_warnings_get_state : Fn := fun self _ m => (.addr self "warnings", m)
/-- `get_frame_filename`, :925-931. -/
def warnings_get_frame_filename : Fn := fun self _ m => (via self "f_frame.f_executable" m fun d => .ptr (m.p d "co_filename"), m)
def warnings_row : Prop :=
  (∀ self a m, warnings_warnings_get_state self a m = (.addr self "warnings", m)) ∧
  (∀ self self' a m, self ≠ self' → warnings_warnings_get_state self a m ≠ warnings_warnings_get_state self' a m) ∧
  (∀ x : Out, ¬ ∀ self a m, (x, m) = warnings_warnings_get_state self a m) ∧
  (∀ self a m d, m.p self "f_frame.f_executable" = some d → warnings_get_frame_filename self a m = (.ptr (m.p d "co_filename"), m)) ∧
  CPins
theorem warnings_row_proven : warnings_row := ⟨fun _ _ _ => rfl, by intro self self' a m h e; simp only [warnings_warnings_get_state, Prod.mk.injEq, Out.addr.injEq, and_true] at e; exact h e,
  by intro x h; have := (h 0 [] (m1 "")).symm.trans (h 1 [] (m1 "")); simp [warnings_warnings_get_state] at this, by intro self a m d h; simp only [warnings_get_frame_filename, via, h], cPins⟩

/-! ### Lib/operator.py, the identity tests -/

/-- `is_`, :61-63. The first argument is `self` here. -/
def py_is_ : Fn := fun self a m => (pyBool (decide (self = arg 0 a)), m)
/-- `is_not`, :65-67. The first argument is `self` here. -/
def py_is_not : Fn := fun self a m => (pyBool (!(decide (self = arg 0 a))), m)
/-- `is_none`, :69-71. The first argument is `self` here. -/
def py_is_none : Fn := fun self _ m => (pyBool (decide (self = m.none)), m)
/-- `is_not_none`, :73-75. The first argument is `self` here. -/
def py_is_not_none : Fn := fun self _ m => (pyBool (!(decide (self = m.none))), m)
def py_is_row : Prop :=
  (∀ self b m, py_is_ self [b] m = (pyBool (decide (self = b)), m)) ∧
  (∀ self b m, py_is_not self [b] m = (pyBool (decide (self ≠ b)), m)) ∧
  (∀ self m, py_is_none self [] m = (pyBool (decide (self = m.none)), m)) ∧
  (∀ self m, py_is_not_none self [] m = (pyBool (decide (self ≠ m.none)), m)) ∧
  CPins
theorem py_is_row_proven : py_is_row := ⟨fun self b m => by simp [py_is_, arg], fun self b m => by simp [py_is_not, arg], fun self m => by simp [py_is_none], fun self m => by simp [py_is_not_none], cPins⟩

def table : List (String × Fn) := [
  ("collectionsmodule_deque_len", collectionsmodule_deque_len),
  ("collectionsmodule_dequeiter_len", collectionsmodule_dequeiter_len),
  ("datetimemodule_date_month", datetimemodule_date_month),
  ("datetimemodule_date_day", datetimemodule_date_day),
  ("datetimemodule_time_hour", datetimemodule_time_hour),
  ("datetimemodule_time_minute", datetimemodule_time_minute),
  ("datetimemodule_py_time_second", datetimemodule_py_time_second),
  ("datetimemodule_time_fold", datetimemodule_time_fold),
  ("datetimemodule_datetime_hour", datetimemodule_datetime_hour),
  ("datetimemodule_datetime_minute", datetimemodule_datetime_minute),
  ("datetimemodule_datetime_second", datetimemodule_datetime_second),
  ("datetimemodule_datetime_fold", datetimemodule_datetime_fold),
  ("decimal_context_getcapitals", decimal_context_getcapitals),
  ("decimal__decimal_Decimal_canonical_impl", decimal__decimal_Decimal_canonical_impl),
  ("decimal__decimal_Decimal_conjugate_impl", decimal__decimal_Decimal_conjugate_impl),
  ("decimal__dec_mpd_radix", decimal__dec_mpd_radix),
  ("decimal__decimal_Decimal_radix_impl", decimal__decimal_Decimal_radix_impl),
  ("decimal__decimal_Decimal___copy___impl", decimal__decimal_Decimal___copy___impl),
  ("decimal__decimal_Decimal___deepcopy__", decimal__decimal_Decimal___deepcopy__),
  ("decimal_dec_real", decimal_dec_real),
  ("decimal__decimal_Context_radix_impl", decimal__decimal_Context_radix_impl),
  ("functoolsmodule_placeholder_repr", functoolsmodule_placeholder_repr),
  ("functoolsmodule_keyobject_text_signature", functoolsmodule_keyobject_text_signature),
  ("functoolsmodule_lru_cache_copy", functoolsmodule_lru_cache_copy),
  ("functoolsmodule_lru_cache_deepcopy", functoolsmodule_lru_cache_deepcopy),
  ("iobase__io__IOBase_seekable_impl", iobase__io__IOBase_seekable_impl),
  ("iobase__io__IOBase_readable_impl", iobase__io__IOBase_readable_impl),
  ("iobase__io__IOBase_writable_impl", iobase__io__IOBase_writable_impl),
  ("textio__io__TextIOBase_encoding_get_impl", textio__io__TextIOBase_encoding_get_impl),
  ("textio__io__TextIOBase_errors_get_impl", textio__io__TextIOBase_errors_get_impl),
  ("operator__operator_is__impl", operator__operator_is__impl),
  ("operator__operator_is_not_impl", operator__operator_is_not_impl),
  ("operator__operator_is_none", operator__operator_is_none),
  ("operator__operator_is_not_none", operator__operator_is_not_none),
  ("operator_text_signature", operator_text_signature),
  ("pickle_PyMemoTable_Size", pickle_PyMemoTable_Size),
  ("sre_get_sre_module_state", sre_get_sre_module_state),
  ("sre__sre_getcodesize_impl", sre__sre_getcodesize_impl),
  ("sre__sre_SRE_Pattern___copy___impl", sre__sre_SRE_Pattern___copy___impl),
  ("sre__sre_SRE_Pattern___deepcopy___impl", sre__sre_SRE_Pattern___deepcopy___impl),
  ("sre__sre_SRE_Match___copy___impl", sre__sre_SRE_Match___copy___impl),
  ("sre__sre_SRE_Match___deepcopy___impl", sre__sre_SRE_Match___deepcopy___impl),
  ("arraymodule_array_length", arraymodule_array_length),
  ("arraymodule_array_get_typecode", arraymodule_array_get_typecode),
  ("arraymodule_array_get_itemsize", arraymodule_array_get_itemsize),
  ("bytearrayobject_PyByteArray_Size", bytearrayobject_PyByteArray_Size),
  ("bytesobject_bytes_length", bytesobject_bytes_length),
  ("bytesobject_PyBytesWriter_GetSize", bytesobject_PyBytesWriter_GetSize),
  ("dictobject_set_keys", dictobject_set_keys),
  ("dictobject_set_values", dictobject_set_values),
  ("dictobject_load_keys_nentries", dictobject_load_keys_nentries),
  ("dictobject_unicode_get_hash", dictobject_unicode_get_hash),
  ("dictobject_dict_length", dictobject_dict_length),
  ("dictobject_frozendict_length", dictobject_frozendict_length),
  ("exceptions_PyException_GetTraceback", exceptions_PyException_GetTraceback),
  ("exceptions_PyException_GetCause", exceptions_PyException_GetCause),
  ("exceptions_PyException_GetContext", exceptions_PyException_GetContext),
  ("exceptions_PyException_GetArgs", exceptions_PyException_GetArgs),
  ("exceptions_PyExceptionClass_Name", exceptions_PyExceptionClass_Name),
  ("floatobject_float___getnewargs___impl", floatobject_float___getnewargs___impl),
  ("floatobject_float_getimag", floatobject_float_getimag),
  ("genobject__PyGen_GetCode", genobject__PyGen_GetCode),
  ("genobject_PyGen_GetCode", genobject_PyGen_GetCode),
  ("genobject_gen_get_name", genobject_gen_get_name),
  ("genobject_gen_get_qualname", genobject_gen_get_qualname),
  ("longobject_long_get0", longobject_long_get0),
  ("longobject_long_get1", longobject_long_get1),
  ("longobject_int_is_integer_impl", longobject_int_is_integer_impl),
  ("setobject_set_len", setobject_set_len),
  ("sliceobject_ellipsis_repr", sliceobject_ellipsis_repr),
  ("sliceobject_ellipsis_reduce", sliceobject_ellipsis_reduce),
  ("tupleobject_tuple_get_empty", tupleobject_tuple_get_empty),
  ("tupleobject_maybe_tracked", tupleobject_maybe_tracked),
  ("tupleobject_tuple_length", tupleobject_tuple_length),
  ("unicodeobject__PyUnicode_GetEmpty", unicodeobject__PyUnicode_GetEmpty),
  ("unicodeobject_get_interned_dict", unicodeobject_get_interned_dict),
  ("unicodeobject_PyUnicode_GetDefaultEncoding", unicodeobject_PyUnicode_GetDefaultEncoding),
  ("unicodeobject_unicode_isascii_impl", unicodeobject_unicode_isascii_impl),
  ("unicodeobject_unicode_length", unicodeobject_unicode_length),
  ("action_helpers__PyPegen_dummy_name", action_helpers__PyPegen_dummy_name),
  ("action_helpers__PyPegen_seq_first_item", action_helpers__PyPegen_seq_first_item),
  ("warnings_warnings_get_state", warnings_warnings_get_state),
  ("warnings_get_frame_filename", warnings_get_frame_filename),
  ("py_is_", py_is_),
  ("py_is_not", py_is_not),
  ("py_is_none", py_is_none),
  ("py_is_not_none", py_is_not_none)]
end PyLean.CoreLibs.Easy.C
