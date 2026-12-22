import PyLean.UnicodeObj.SrApi
import PyLean.UnicodeObj.MethSlice
import PyLean.UnicodeObj.JrsModel
import PyLean.RangeSlice.Slice

/-!
`unicode_subscript(self, item)`, Objects/unicodeobject.c:13804-13871 (CPython 3.15.2), with the
object it returns (`TRes`: `self` itself, the empty or a `LATIN1` singleton, or a new exact `str`
of a kind), for a `str` `self` (identity `id`, type name `tp`, `"str"` when exact), with
`unicode_getitem` (:11707-11725), `unicode_char` (`unicodeCharT`), `PyUnicode_Substring`
(:12388-12419), `unicode_result_unchanged` (:750-758, `RepTab.resultUnchanged`), `PySlice_Unpack`
(Objects/sliceobject.c:219-262, `sliceUnpackT`), `PySlice_AdjustIndices` (:264-304,
`RangeSlice.adjustIndices`) and `PyNumber_AsSsize_t(item, PyExc_IndexError)`
(Objects/abstract.c:1468-1513). An index is any `Arg`: an int (a `bool` or an `int` subclass is
an `index` whose `__index__` is not called and answers its value: `PyLong_Check` holds), an
object whose `__index__` answers or raises, or an object without `__index__`.

Scope: `PyObject_Malloc` failing is not modelled.
-/

namespace PyLean.UnicodeObj.SubRepr

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CatFill PyLean.UnicodeObj.RepTab

/-- `PyNumber_AsSsize_t(item, PyExc_IndexError)`, abstract.c:1468-1513: `_PyNumber_Index`, then
an `IndexError` naming the type (`%.200s`) for a value outside `Py_ssize_t`. -/
def asSsizeIdx (a : Arg) : Py Int :=
  match numberIndex a with
  | .error e => .error e
  | .ok v =>
    if v < ssizeMin ∨ v > ssizeMax then
      .error (.indexError s!"cannot fit '{tp200 a.tpName}' into an index-sized integer")
    else .ok v

def stepZero : PyExc := .valueError "slice step cannot be zero"

/-- A field that is not `None`, through `_PyEval_SliceIndex` (Python/ceval.c:2948-2955), or the
default `PySlice_Unpack` gives `None`. -/
def sIdx (x : Arg) (d : Int) : Py Int :=
  match x with
  | .none => .ok d
  | x => sliceIndexNotNone x

/-- The step part of `PySlice_Unpack`, Objects/sliceobject.c:228-245. -/
def sStep (x : Arg) : Py Int :=
  match x with
  | .none => .ok 1                                                          -- :228-230
  | x => match sliceIndexNotNone x with                                     -- :232
    | .error e => .error e
    | .ok st => if st = 0 then .error stepZero                              -- :233-237
      else .ok (if st < -ssizeMax then -ssizeMax else st)                   -- :243-244

/-- `PySlice_Unpack(r, &start, &stop, &step)`, Objects/sliceobject.c:219-262 (the same function
as `sliceUnpackObj` of MethSlice.lean, written with explicit matches). -/
def sliceUnpackT (r : SliceObj) : Py (Int × Int × Int) :=
  match sStep r.step with
  | .error e => .error e
  | .ok step => match sIdx r.start (if step < 0 then ssizeMax else 0) with  -- :247-252
    | .error e => .error e
    | .ok start => match sIdx r.stop (if step < 0 then ssizeMin else ssizeMax) with  -- :254-259
      | .error e => .error e
      | .ok stop => .ok (start, stop, step)                                 -- :261

/-- `unicode_getitem(self, index)`, :11707-11725, for a `str` `self` (its `PyUnicode_Check`
holds). -/
def getitemT (s : Str) (index : Int) : Py TRes :=
  if index < 0 ∨ index ≥ s.length then .error strIndexError                 -- :11717-11720
  else unicodeCharT (s.getD index.toNat 0)                                  -- :11721-11724

/-- `PyUnicode_Substring(self, start, end)`, :12388-12419: both copying branches
(`_PyUnicode_FromASCII`, `PyUnicode_FromKindAndData`) are `Jrs.strNew` of the characters. -/
def substringT (id : Nat) (tp : String) (s : Str) (start «end» : Int) : Py TRes :=
  let length : Int := s.length                                              -- :12394
  let «end» := min «end» length                                             -- :12395
  if start = 0 ∧ «end» = length then resultUnchanged id tp s true           -- :12397-12398
  else if start < 0 ∨ «end» < 0 then .error strIndexError                  -- :12400-12403
  else if start ≥ length ∨ «end» < start then .ok .empty                    -- :12404-12405
  else .ok (Jrs.strNew ((s.drop start.toNat).take («end» - start).toNat))  -- :12407-12418

/-- `unicode_subscript(self, item)`, :13804-13871. The general case keeps the `size_t` cursor
`cur` (:13843, :13860) as `RangeSlice.toU`; the `max_char` loop (:13840-13854) is
`sliceMaxChar`, and `PyUnicode_WRITE` (:13862) stores each unit cast to the new kind. -/
def subscriptT (id : Nat) (tp : String) (s : Str) : SubItem → Py TRes
  | .obj a =>
    if a.hasIndex then                                                      -- :13806
      match asSsizeIdx a with                                               -- :13807-13809
      | .error e => .error e
      | .ok i => getitemT s (if i < 0 then i + s.length else i)            -- :13810-13812
    else .error (.typeError
      s!"string indices must be integers, not '{tp200 a.tpName}'")          -- :13867-13869
  | .slice r =>
    match sliceUnpackT r with                                                -- :13822-13824
    | .error e => .error e
    | .ok (start, stop, step) =>
      let adj := RangeSlice.adjustIndices s.length start stop step           -- :13825-13826
      let start := adj.1
      let slicelength := adj.2.2
      if slicelength ≤ 0 then .ok .empty                                     -- :13828-13829
      else if start = 0 ∧ step = 1 ∧ slicelength = s.length then            -- :13830-13831
        resultUnchanged id tp s true                                         -- :13832
      else if step = 1 then substringT id tp s start (start + slicelength)  -- :13833-13835
      else
        let cur := (List.range slicelength.toNat).map fun (i : Nat) =>
          RangeSlice.toU (RangeSlice.toU start + (i : Int) * RangeSlice.toU step)
        let sub := cur.map fun p => s.getD p.toNat 0
        match newObj slicelength.toNat (sliceMaxChar s sub) true with         -- :13838-13856
        | .error e => .error e
        | .ok k => .ok (.fresh k (copyUnits k sub))                          -- :13857-13865

end PyLean.UnicodeObj.SubRepr
