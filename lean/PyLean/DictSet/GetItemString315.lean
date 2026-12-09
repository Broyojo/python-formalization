import PyLean.DictSet.Readers315
import PyLean.DictSet.Body

/-!
`PyDict_GetItemString` (CPython 3.15.2, `Objects/dictobject.c:5505-5520`): decode the C string, then
`dict_getitem` with its own unraisable message.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `PyDict_GetItemString` (:5505-5520). `decode` is `PyUnicode_FromString(key)` (:5509), which
fails on a string that is not UTF-8 (`UnicodeDecodeError`) or on allocation (`MemoryError`); its
failure goes to `PyErr_FormatUnraisable` (:5510-5513) and the answer is NULL, before anything looks
at `v`, so even a `v` that is not a dict reports it. Otherwise it is `dict_getitem` on the new str
(:5515-5517), whose report is the second component. -/
def pyDictGetItemStringFull (isKeyError : PyExc → Bool) (isDict : Bool) (decode : Py K) :
    DM K V (Option V × Option PyExc) :=
  match decode with
  | .error e => pure (none, some e)
  | .ok kv => dictGetitemFull P isKeyError isDict kv

end

/-- `PyDict_GetItemString`, for every key protocol, receiver and outcome of the decoding: a failed
decoding is reported to `sys.unraisablehook` and the answer is NULL, the receiver untouched, whether
it is a dict or not; otherwise it is `dict_getitem` on the decoded key: on a non-dict NULL without a
report, a failed hash or a lookup error other than `KeyError` reported, and for an honest protocol
on a well-formed dict, combined or split, the value the dict holds for the key (NULL for none), the
dict unchanged, nothing reported. Source: `Doc/c-api/dict.rst` `PyDict_GetItemString` ("This is the
same as PyDict_GetItem(), but key is specified as a const char* UTF-8 encoded bytes string"; errors
are ignored and reported via `sys.unraisablehook`); checked on 3.15.2 through
`_testlimitedcapi.dict_getitemstring`: `({'a': 1}, b'a')` gives 1, `b'b'` NULL silently, `b'\xff'`
NULL with a `UnicodeDecodeError` reported "Exception ignored in PyDict_GetItemString(); consider
using PyDict_GetItemStringRef()", as for the list `[]` (while `([], b'a')` is silent); a frozendict
answers; a key `__eq__` raising `ValueError` is reported, one raising `KeyError` is not. -/
def GetItemStringSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (isKeyError : PyExc → Bool)
    (isDict : Bool) (d : PyDict K V),
    (∀ e, pyDictGetItemStringFull P isKeyError isDict (.error e) d = (.ok (none, some e), d)) ∧
    (∀ kv, pyDictGetItemStringFull P isKeyError false (.ok kv) d = (.ok (none, none), d)) ∧
    (∀ kv e, P.hash kv = .error e →
      pyDictGetItemStringFull P isKeyError true (.ok kv) d = (.ok (none, some e), P.hashEff kv d)) ∧
    (∀ kv h e s, P.hash kv = .ok h → isKeyError e = false →
      dictLookup P kv h (P.hashEff kv d) = (.error e, s) →
      pyDictGetItemStringFull P isKeyError true (.ok kv) d = (.ok (none, some e), s)) ∧
    (∀ kv h e s, P.hash kv = .ok h → isKeyError e = true →
      dictLookup P kv h (P.hashEff kv d) = (.error e, s) →
      pyDictGetItemStringFull P isKeyError true (.ok kv) d = (.ok (none, none), s)) ∧
    (∀ hf eqv, Honest P hf eqv → (DictInv hf eqv P.isStr d ∨ SplitInv hf eqv P.isStr d) → ∀ kv,
      pyDictGetItemStringFull P isKeyError true (.ok kv) d =
        (.ok (assocGet eqv (dictAssoc d) kv, none), d))

theorem getItemStringSpec_proven : GetItemStringSpec := by
  intro K V _ P isKeyError isDict d
  have hb := dictGetitemBody_proven K V P isKeyError
  refine ⟨fun e => rfl, fun kv => rfl, fun kv e hh => ?_, fun kv h e s hh hk hl => ?_,
    fun kv h e s hh hk hl => ?_, fun hf eqv H hd kv => ?_⟩
  · exact (hb kv d d e 0 (0, none)).2.1 hh
  · exact (hb kv d s e h (0, none)).2.2 hh |>.2.2 hk hl
  · exact (hb kv d s e h (0, none)).2.2 hh |>.2.1 hk hl
  · obtain ⟨ix, hl, _⟩ := lookup_any H d hd kv
    have hq : P.hashEff kv d = d := H.hash_quiet kv d
    have := ((hb kv d d .modelFuel (hf kv) (ix, assocGet eqv (dictAssoc d) kv)).2.2
      (H.hash_ok kv)).1 (by rw [hq]; exact hl)
    exact this

end PyLean.DictSet
