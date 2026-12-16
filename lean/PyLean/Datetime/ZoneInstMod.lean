import PyLean.Datetime.ZoneTzpath
import PyLean.Datetime.Delta
import PyLean.UnicodeObj.Repr

/-!
# `zoneinfo` module attributes, `ZoneInfo` deallocation and `_ttinfo.__repr__` (CPython 3.15.2)

* `__getattr__` and `__dir__`, Lib/zoneinfo/__init__.py:26-34;
* C `zoneinfo_dealloc`, Modules/_zoneinfo.c:385-419, with `PyObject_ClearWeakRefs`
  (Objects/weakrefobject.c:1036-1117) through `FT_CLEAR_WEAKREFS`
  (Include/internal/pycore_weakref.h:46-52 in the default build);
* `_ttinfo.__repr__`, Lib/zoneinfo/_zoneinfo.py:415-419.
-/

namespace PyLean.Datetime.Zone.Inst

open PyLean PyLean.Datetime PyLean.Datetime.Zone.Tzpath

def attrErrM (m : Str) : ZErr := mkExc ["AttributeError", "Exception", "BaseException"] m

/-- The `name` a module `__getattr__` receives: `name == "TZPATH"` and the truth value of its
result (a `str` subclass may override `__eq__`, and its result's `__bool__` may raise), and
`repr(name)` (`{name!r}`). -/
structure NameObj where
  eqT : ZPy Bool
  repr : ZPy Str

/-- An exact `str` name: `str.__eq__` and `unicode_repr`. -/
def NameObj.ofStr (s : Str) : NameObj := ⟨.ok (s == strOf "TZPATH"), .ok (UnicodeObj.unicodeRepr s)⟩

/-- `__getattr__(name)`, Lib/zoneinfo/__init__.py:26-30: `_tzpath.TZPATH` as it is at the call
(`tzpath`, the module attribute that `reset_tzpath` rebinds), else
`AttributeError(f"module {__name__!r} has no attribute {name!r}")`, `__name__` being the module's
name `modName`. -/
def modGetattr (modName : Str) (tzpath : List Str) (n : NameObj) : ZPy (List Str) :=
  match n.eqT with
  | .error e => .error e
  | .ok true => .ok tzpath
  | .ok false =>
    match n.repr with
    | .error e => .error e
    | .ok r => .error (attrErrM (strOf "module " ++ UnicodeObj.unicodeRepr modName ++
        strOf " has no attribute " ++ r))

/-- `str` ordering (`unicode_compare`): lexicographic on code points. -/
def strLe : Str → Str → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && strLe as bs)

/-- `__dir__()`, Lib/zoneinfo/__init__.py:33-34: `sorted(list(globals()) + ["TZPATH"])`. The keys
of a module's globals are `str` (scope: a non-`str` key put into `vars(zoneinfo)` would make the
comparison raise); the result of `sorted` is determined by the order, so any stable sort stands
for timsort. -/
def modDir (globalsKeys : List Str) : List Str :=
  (globalsKeys ++ [strOf "TZPATH"]).mergeSort strLe

/-- A weak reference to a dying object: without a callback, or with one, which acts on the world
and may raise. -/
inductive ZWRef (W : Type) where
  | basic
  | cb (f : W → W × Option ZErr)

/-- `PyObject_ClearWeakRefs(object)`, Objects/weakrefobject.c:1036-1117: every reference is
cleared first (:1057-1066, :1085-1103), then the callbacks run in list order (:1105-1111), each
through `handle_callback` (:1016-1027), which reports an exception to `sys.unraisablehook`
("Exception ignored while calling weakref callback %R") and goes on. Result: the world and the
unraisable exceptions in order. Scope: a reference that is itself dying (`_Py_TryIncref` fails,
:1093) is skipped; the `MemoryError` path of `PyTuple_New` (:1077-1083) is out. -/
def clearWeakRefsZ {W : Type} : List (ZWRef W) → W → W × List ZErr
  | [], w => (w, [])
  | .basic :: rest, w => clearWeakRefsZ rest w
  | .cb f :: rest, w =>
    let (w1, e) := f w
    let (w2, es) := clearWeakRefsZ rest w1
    (w2, e.toList ++ es)

/-- What `zoneinfo_dealloc` does after the weak references, as one effect on the world: the
`PyMem_Free`s, `xdecref_ttinfo` of each ttinfo (:403-408), `free_tzrule` (:414),
`zoneinfo_clear` (:416, dropping `key` and `file_repr`), `tp_free` and `Py_DECREF(tp)`
(:417-418). Dropping a reference can run a finalizer (`__del__` of the key), which is why it is a
hook (finalization scope limit). -/
structure DeallocHooks (W : Type) where
  dropRefs : W → W

/-- C `zoneinfo_dealloc`, Modules/_zoneinfo.c:385-419: `PyObject_GC_UnTrack` (no visible effect),
`FT_CLEAR_WEAKREFS(obj_self, self->weakreflist)` (:391), which in the default build calls
`PyObject_ClearWeakRefs` when the list is non-NULL (pycore_weakref.h:46-52), then the releases. -/
def zoneinfoDealloc {W : Type} (h : DeallocHooks W) (weakreflist : List (ZWRef W)) (w : W) :
    W × List ZErr :=
  let (w1, es) := if weakreflist.isEmpty then (w, []) else clearWeakRefsZ weakreflist w
  (h.dropRefs w1, es)

/-- `_ttinfo.__repr__`, Lib/zoneinfo/_zoneinfo.py:415-419:
`f"{self.__class__.__name__}" + f"({self.utcoff}, {self.dstoff}, {self.tzname})"`. The class name
is a `str`; each field is read from its slot (an unset slot raises `AttributeError`) and formatted
with `format(x, "")`, in the order `utcoff`, `dstoff`, `tzname`: `fu`, `fd`, `fn`. -/
def ttReprPy (clsName : Str) (fu fd fn : ZPy Str) : ZPy Str :=
  match fu with
  | .error e => .error e
  | .ok u =>
    match fd with
    | .error e => .error e
    | .ok d =>
      match fn with
      | .error e => .error e
      | .ok n => .ok (clsName ++ (strOf "(" ++ u ++ strOf ", " ++ d ++ strOf ", " ++ n ++ strOf ")"))

/-- `format(td, "")` for a timedelta: `str(td)`. -/
def fmtDelta (d : Delta) : Str := strOf d.str

end PyLean.Datetime.Zone.Inst
