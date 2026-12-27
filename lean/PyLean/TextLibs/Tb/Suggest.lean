import PyLean.TextLibs.Tb.FramesSpec
import PyLean.TextLibs.Tb.Lev

/-!
Bodies of Lib/traceback.py: the suggestions for a wrong name, and `_find_incompatible_extension_module`. An import inside a function is a step.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

section
variable {U O α : Type} (W : World U O)

/-- `_is_lazy_import(obj, attr_name)`, :1798-1811 -/
def isLazy (obj name : O) : M U Bool := do
  let m ← W.test "isinstance(_, ModuleType)" [obj]
  if m = false then return false
  let d ← W.call "getattr(_, '__dict__', None)" [obj]
  if W.isNone d = true then return false
  W.test "isinstance(_, LazyImportType)" [← W.call "_.get(_)" [d, name]]
/-- `try: x except Exception: ...`: `none` if it raised. -/
def tryExc (x : M U α) : M U (Option α) := tryX (do return some (← x)) fun e => if W.isExc "Exception" e = true then some (pure none) else none
/-- `[x for x in o if p(x)]` -/
def filterX (n : Nat) (o : O) (p : O → M U Bool) : M U (List O) := do
  let it ← W.call "iter(_)" [o]
  forX W (fun l x => do
    let b ← p x
    return if b = true then l ++ [x] else l) it n []
/-- What a pass of the loop of `_check_for_nested_attribute` does in its `with suppress(Exception)`, :1831-1846: a text to return, or nothing. -/
def nestedPass (obj wrong name : O) : M U (Option O) := do
  let c ← W.call "getattr_static(_, _, _)" [W.typ obj, name, W.sentinel]
  let desc ← if W.same c W.sentinel = true then pure false else W.test "hasattr(_, '__get__')" [c]
  if desc = true then return none
  let l ← W.truth (← W.call "_is_lazy_import(_, _)" [obj, name])
  if l = true then return none
  let a ← W.call "getattr(_, _)" [obj, name]
  let l ← W.truth (← W.call "_is_lazy_import(_, _)" [a, wrong])
  if l = true then return none
  let s ← W.call "getattr_static(_, _, _)" [a, wrong, W.sentinel]
  if W.same s W.sentinel = true then return none
  return some (W.str ((← W.text name) ++ cs "." ++ (← W.text wrong)))
def nestedLoop (obj wrong : O) : List O → M U O
  | [] => pure W.none
  | x :: r => do
    match ← tryExc W (nestedPass W obj wrong x) with
    | some (some t) => return t
    | _ => nestedLoop obj wrong r
/-- `_check_for_nested_attribute(obj, wrong_name, attrs)`, :1814-1848 -/
def checkNested (n : Nat) (obj wrong attrs : O) : M U O := do
  let _ ← W.call "from inspect import getattr_static" []
  let l ← filterX W n attrs fun x => do return !(← W.truth (← W.call "_.startswith(_)" [x, W.str (cs "_")]))
  nestedLoop W obj wrong (l.take 20)
/-- `_CROSS_LANGUAGE_HINTS`, :1749-1787: the wrong name, with the types, the hints, and whether the hint is a sentence. -/
def useSet : String := "Did you mean to use a 'set' object?"
def useList : String := "Did you mean to use a 'list' object?"
def useInt : String := "Did you mean to use an 'int' object? Bitwise operators are not supported by 'float'."
def hints : List (String × List (String × String × Bool)) := [
  ("push", [("list", "append", false)]), ("concat", [("list", "extend", false)]), ("addAll", [("list", "extend", false)]), ("contains", [("list", "Use 'x in list'.", true)]),
  ("add", [("list", useSet, true), ("frozenset", useSet, true)]), ("toUpperCase", [("str", "upper", false)]), ("toLowerCase", [("str", "lower", false)]),
  ("trimStart", [("str", "lstrip", false)]), ("trimEnd", [("str", "rstrip", false)]), ("keySet", [("dict", "keys", false)]), ("entrySet", [("dict", "items", false)]),
  ("entries", [("dict", "items", false)]), ("putAll", [("dict", "update", false)]), ("put", [("dict", "Use d[k] = v.", true)]), ("append", [("tuple", useList, true)]),
  ("extend", [("tuple", useList, true)]), ("insert", [("tuple", useList, true)]), ("remove", [("tuple", useList, true), ("frozenset", useSet, true)]), ("discard", [("frozenset", useSet, true)]),
  ("update", [("frozenset", useSet, true), ("frozendict", "Did you mean to use a 'dict' object?", true)]), ("__or__", [("float", useInt, true)]), ("__and__", [("float", useInt, true)]),
  ("__xor__", [("float", useInt, true)]), ("__lshift__", [("float", useInt, true)]), ("__rshift__", [("float", useInt, true)])]
def hintText (h : String × Bool) : T := if h.2 = true then cs h.1 else cs "Did you mean '." ++ cs h.1 ++ cs "'?"
/-- `for check_type, hint, is_raw in entries:`, :1861-1866 -/
def hintLoop (obj : O) : List (String × String × Bool) → M U O
  | [] => pure W.none
  | (t, h) :: r => do
    let b ← W.test s!"isinstance(_, {t})" [obj]
    if b = true then return W.str (hintText h) else hintLoop obj r
/-- `_get_cross_language_hint(obj, wrong_name)`, :1851-1866, for a `wrong_name` that is a text -/
def crossHint (obj : O) (wrong : T) : M U O :=
  match hints.find? fun p => cs p.1 = wrong with
  | none => pure W.none
  | some p => hintLoop W obj p.2
/-- `_get_safe___dir__(obj)`, :1869-1879 -/
def safeDir (n : Nat) (obj : O) : M U O := do
  let d ← tryX (W.call "_.__dir__()" [obj]) fun e => if W.isExc "TypeError" e = true then some (W.call "_.__dir__(_)" [W.typ obj, obj]) else none
  let l ← filterX W n d fun x => do
    let s ← W.test "isinstance(_, str)" [x]
    if s = true then return !(← W.truth (← W.call "_is_lazy_import(_, _)" [obj, x])) else return false
  W.call "sorted(_)" [W.lst l]

/-! ### `_compute_suggestion_error` -/

/-- `x[:1] != '_'` -/
def public_ (x : O) : M U Bool := do W.test "_ != _" [← W.call "_[:_]" [x, W.int 1], W.str (cs "_")]
/-- `while tb.tb_next is not None: tb = tb.tb_next` -/
def lastTb (n : Nat) (tb : O) : M U O := whileX (fun tb => do
  let x ← W.attr "tb_next" tb
  if W.isNone x = true then return .inr tb else return .inl (← W.attr "tb_next" tb)) n tb
/-- `'self' in frame.f_locals`, and `frame.f_locals['self']` -/
def hasSelf (frame : O) : M U Bool := do W.test "_ in _" [W.str (cs "self"), ← W.attr "f_locals" frame]
def getSelf (frame : O) : M U O := do W.call "_[_]" [← W.attr "f_locals" frame, W.str (cs "self")]
/-- The names for an AttributeError, :1895-1904 -/
def attrNames (n : Nat) (obj tb wrong : O) : M U O := do
  let d ← W.call "_get_safe___dir__(_)" [obj]
  let hide ← public_ W wrong
  let hide ← if hide = true ∧ W.isNone tb = false then do
      let frame ← W.attr "tb_frame" (← lastTb W n tb)
      let s ← hasSelf W frame
      if s = true then pure (!W.same (← getSelf W frame) obj) else pure true
    else pure hide
  if hide = true then return W.lst (← filterX W n d (public_ W)) else return d
/-- The names for a ModuleNotFoundError, :1909-1916 -/
def moduleNames (n : Nat) (wrong : O) : M U O := do
  let name ← item W (← W.call "_.rpartition(_)" [wrong, W.str (cs ".")]) 0
  let t ← W.truth name
  let parent ← if t = true then W.call "importlib.util.find_spec(_)" [name] else pure W.none
  let it ← W.call "iter(_)" [← W.call "sys.meta_path" []]
  let l ← forX W (fun l finder => do
    let disc ← W.call "getattr(_, 'discover', None)" [finder]
    let t ← W.truth disc
    if t = true then
      let it ← W.call "iter(_)" [← W.call "_(_)" [disc, parent]]
      forX W (fun l spec => do return l ++ [← W.attr "name" spec]) it n l
    else return l) it n []
  return W.lst l
/-- The names for another ImportError, :1921-1924 -/
def importNames (n : Nat) (exc wrong : O) : M U O := do
  let d ← W.call "_get_safe___dir__(_)" [← W.call "__import__(_)" [← W.attr "name" exc]]
  let p ← public_ W wrong
  if p = true then return W.lst (← filterX W n d (public_ W)) else return d
/-- The names for a NameError, `inr`, or what is returned at once, `inl`, :1931-1954 -/
def nameNames (n : Nat) (tb wrong : O) (changed : Bool) : M U (O ⊕ O) := do
  if W.isNone tb = true then return .inl W.none
  else
    let frame ← W.attr "tb_frame" (← lastTb W n tb)
    let a ← W.call "list(_)" [← W.attr "f_locals" frame]
    let b ← W.call "list(_)" [← W.attr "f_globals" frame]
    let ab ← add W a b
    let c ← W.call "list(_)" [← W.attr "f_builtins" frame]
    let l ← filterX W n (← add W ab c) fun x => W.test "isinstance(_, str)" [x]
    let known ← if changed = true then W.test "_ in _" [wrong, W.lst l] else pure false
    if known = true then return .inl wrong
    else
      let s ← hasSelf W frame
      if s = true then
        let me ← getSelf W frame
        let h ← tryX (W.test "hasattr(_, _)" [me, wrong]) fun e => if W.isExc "Exception" e = true then some (pure false) else none
        if h = true then return .inl (W.str (cs "self." ++ (← W.text wrong))) else return .inr (W.lst l)
      else return .inr (W.lst l)
/-- `for possible_name in d:`, :1978-1991, with `best_distance` and `suggestion` -/
def bestPass (wrong : O) (len : Int) (b : Int × O) (x : O) : M U (Int × O) := do
  let e ← W.test "_ == _" [x, wrong]
  if e = true then return b
  else
    let k ← W.num "len(_)" [x]
    let most := min (Int.fdiv ((k + len + 3) * moveCost) 6) (b.1 - 1)
    let d ← W.num "_levenshtein_distance(_, _, _)" [wrong, x, W.int most]
    if d > most then return b
    else
      let t ← W.truth b.2
      return if t = false ∨ d < b.1 then (d, x) else b
/-- What follows the names, :1958-2000 -/
def choose (n : Nat) (exc wrong d : O) (changed : Bool) : M U O := do
  let known ← if changed = true then W.test "_ in _" [wrong, d] else pure false
  if known = true then return wrong
  else
    let c ← tryX (do let _ ← W.call "import _suggestions" []; return true) fun e => if W.isExc "ImportError" e = true then some (pure false) else none
    let s ← if c = true then W.call "_suggestions._generate_suggestions(_, _)" [d, wrong] else pure W.none
    let t ← if c = true then W.truth s else pure false
    if t = true then return s
    else
      let k ← W.num "len(_)" [d]
      if k > 750 then return W.none
      else
        let len ← W.num "len(_)" [wrong]
        if len > maxString then return W.none
        else
          let it ← W.call "iter(_)" [d]
          let b ← forX W (bestPass W wrong len) it n (len, W.none)
          let t ← W.truth b.2
          let a ← if t = true then pure false else W.test "isinstance(_, AttributeError)" [exc]
          let r ← if a = true then tryExc W (do
              let x ← W.call "_check_for_nested_attribute(_, _, _)" [← W.attr "obj" exc, wrong, d]
              return if (← W.truth x) = true then some x else none)
            else pure none
          match r with
          | some (some x) => return x
          | _ => return b.2
/-- `_compute_suggestion_error(exc_value, tb, wrong_name)`, :1882-2000 -/
def computeSuggestion (n : Nat) (exc tb wrong : O) : M U O := do
  let s ← if W.isNone wrong = true then pure false else W.test "isinstance(_, str)" [wrong]
  if s = false then return W.none
  else
    let ascii ← W.truth (← W.call "_.isascii()" [wrong])
    let p ← if ascii = true then pure (wrong, false) else (do
      let _ ← W.call "from unicodedata import normalize" []
      let x ← W.call "normalize(_, _)" [W.str (cs "NFKC"), wrong]
      let c ← W.test "_ != _" [x, wrong]
      return (if c = true then (x, true) else (wrong, false) : O × Bool) : M U (O × Bool))
    let (wrong, changed) := p
    let go (d : Option (O ⊕ O)) : M U O := match d with
      | none => return W.none
      | some (.inl r) => return r
      | some (.inr d) => choose W n exc wrong d changed
    let a ← W.test "isinstance(_, AttributeError)" [exc]
    if a = true then
      let obj ← W.attr "obj" exc
      go (← tryExc W (do return .inr (← attrNames W n obj tb wrong)))
    else
      let m ← W.test "isinstance(_, ModuleNotFoundError)" [exc]
      if m = true then go (← tryExc W (do return .inr (← moduleNames W n wrong)))
      else
        let i ← W.test "isinstance(_, ImportError)" [exc]
        if i = true then go (← tryExc W (do return .inr (← importNames W n exc wrong)))
        else
          let ne ← W.test "isinstance(_, NameError)" [exc]
          if ne = false then raise (.assertionError "")
          else go (← tryExc W (nameNames W n tb wrong changed))

/-- `_find_incompatible_extension_module(module_name)`, :2064-2090 -/
def findIncompatible (n : Nat) (name : O) : M U O := do
  let _ ← W.call "import importlib.machinery" []
  let _ ← W.call "import importlib.resources.readers" []
  let t ← W.truth name
  let some_ ← if t = true then do W.truth (← W.call "importlib.machinery.EXTENSION_SUFFIXES" []) else pure false
  if some_ = false then return W.none
  else
    let suffix ← item W (← W.call "importlib.machinery.EXTENSION_SUFFIXES" []) (-1)
    let nt ← W.test "os.name == 'nt'" []
    let suffix ← if nt = true then W.call "_.removeprefix(_)" [suffix, W.str (cs "_d")] else pure suffix
    let p ← W.triple (← W.call "_.rpartition(_)" [name, W.str (cs ".")])
    let t ← W.truth p.1
    let tr ← if t = true then W.call "importlib.resources.files(_)" [p.1] else do
      let f ← W.call "filter(os.path.isdir, _)" [← W.call "sys.path" []]
      W.call "importlib.resources.readers.MultiplexedPath(*_)" [← W.call "map(pathlib.Path, _)" [f]]
    let it ← W.call "iter(_)" [← W.call "_.iterdir()" [tr]]
    findPass p.2.2 suffix it n
where
  /-- `for entry in traversable.iterdir():`, :2088-2090 -/
  findPass (child suffix it : O) : Nat → M U O
    | 0 => raise .modelFuel
    | n + 1 => do
      match ← W.next it with
      | none => return W.none
      | some e =>
        let nm ← W.attr "name" e
        let a ← W.truth (← W.call "_.startswith(_)" [nm, ← add W child (W.str (cs "."))])
        let b ← if a = true then do W.truth (← W.call "_.endswith(_)" [← W.attr "name" e, suffix]) else pure false
        if b = true then W.attr "name" e else findPass child suffix it n
end
end PyLean.TextLibs.Tb
