import PyLean.Pickle.PAtomsMore

/-!
`whichmodule(obj, name)` (`Lib/pickle.py:336-370`, 3.15.2) over user callbacks, as in
`PModel.lean`: `getattr` on objects and modules, `repr(obj)`, `__import__`, `str(exc)` and
formatting the module name are actions that may raise and re-enter; `sys.modules.copy()` is a
snapshot of the state when it is read, and `sys.modules[module_name]` is read after the import.

Scope (stated, not proven): `name` is a `str` and `sys.modules`' keys are exact `str`s
(`module_name == '__main__'` runs no code); `__import__`'s and the lookup's errors are
classified by `isImpErr` (`ImportError`, `ValueError`, `KeyError` and subclasses); exceptions
are compared without `__context__`.
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- What `whichmodule` asks of objects, modules and the import system. -/
structure WEnv where
  /-- `getattr(x, name)`. -/
  ga : Nat → String → PM Nat
  /-- `isinstance(e, AttributeError)`. -/
  isAttr : PyExc → Bool
  /-- `repr(obj)`. -/
  repr : Nat → PM String
  /-- `sys.modules.copy().items()` in the state it is read in: the key, the module (`0` is
  `None`), and whether the key is `'__main__'` or `'__mp_main__'`. -/
  mods : PS → List (Nat × Nat × Bool)
  /-- `__import__(module_name, level=0)`. -/
  imp : Nat → PM Unit
  /-- `sys.modules[module_name]` in the state it is read in (`none`: missing). -/
  modsGet : PS → Nat → Option Nat
  /-- The `KeyError` a missing key raises. -/
  keyErr : Nat → PyExc
  /-- `isinstance(e, (ImportError, ValueError, KeyError))`. -/
  isImpErr : PyExc → Bool
  /-- `str(exc)`. -/
  excStr : PyExc → PM String
  /-- `format(module_name)` in an f-string. -/
  fmt : Nat → PM String
  /-- The constant `'__main__'`. -/
  mainStr : Nat

def splitAux : List Char → List Char → List String
  | [], cur => [String.ofList cur.reverse]
  | c :: r, cur => if c = '.' then String.ofList cur.reverse :: splitAux r [] else splitAux r (c :: cur)

/-- `name.split('.')`: every `.` separates, empty parts kept. -/
def splitDots (name : String) : List String := splitAux name.toList []

/-- `_getattribute(obj, dotted_path)` (:331-334): `getattr` along the path. -/
def wGetattribute (W : WEnv) (o : Nat) : List String → PM Nat
  | [] => fun s => .ok o s
  | p :: ps => fun s =>
    match W.ga o p s with
    | .error e s1 => .error e s1
    | .ok o' s1 => wGetattribute W o' ps s1

/-- The `for` over the snapshot (:345-355): skip `__main__`, `__mp_main__` and `None`
modules; return the first key whose module has `obj` at the path; an `AttributeError` (any
subclass) skips the module, anything else propagates. -/
def wScan (W : WEnv) (obj : Nat) (path : List String) : List (Nat × Nat × Bool) → PM (Option Nat)
  | [] => fun s => .ok none s
  | (k, m, isMain) :: rest => fun s =>
    if isMain ∨ m = noneId then wScan W obj path rest s
    else
      match wGetattribute W m path s with
      | .ok r s1 => if r = obj then .ok (some k) s1 else wScan W obj path rest s1
      | .error e s1 => if W.isAttr e.exc then wScan W obj path rest (dropErr e s1) else .error e s1

/-- `raise PicklingError(f"Can't pickle {obj!r}: ...")`: `repr(obj)` first. -/
def wFail (W : WEnv) (obj : Nat) (tail : PM String) : PM Nat := fun s =>
  match W.repr obj s with
  | .error e s1 => .error e s1
  | .ok r s1 =>
    match tail s1 with
    | .error e s2 => .error e s2
    | .ok t s2 => .error ⟨picklingError ("Can't pickle " ++ r ++ ": " ++ t), [], []⟩ s2

/-- `f"{module_name}.{name}"`. -/
def wDotted (W : WEnv) (mn : Nat) (name pre : String) : PM String := fun s =>
  match W.fmt mn s with
  | .error e s1 => .error e s1
  | .ok m s1 => .ok (pre ++ m ++ "." ++ name) s1

/-- `whichmodule(obj, name)` (:336-370). -/
def pWhichmodule (W : WEnv) (obj : Nat) (name : String) : PM Nat := fun s =>
  let path := splitDots name
  let r0 : EStateM.Result PErr PS Nat :=
    match W.ga obj "__module__" s with
    | .ok m s1 => .ok m s1
    | .error e s1 => if W.isAttr e.exc then .ok noneId (dropErr e s1) else .error e s1
  match r0 with
  | .error e s1 => .error e s1
  | .ok mn0 s1 =>
    if "<locals>" ∈ path then
      match W.repr obj s1 with
      | .error e s2 => .error e s2
      | .ok r s2 => .error ⟨picklingError ("Can't pickle local object " ++ r), [], []⟩ s2
    else
      let r1 : EStateM.Result PErr PS (Option Nat) :=
        if mn0 = noneId then
          match wScan W obj path (W.mods s1) s1 with
          | .error e s2 => .error e s2
          | .ok (some k) s2 => .ok (some k) s2
          | .ok none s2 => .ok none s2
        else .ok none s1
      match r1 with
      | .error e s2 => .error e s2
      | .ok (some k) s2 => .ok k s2
      | .ok none s2 =>
        let mn := if mn0 = noneId then W.mainStr else mn0
        let r2 : EStateM.Result PErr PS Nat :=
          match W.imp mn s2 with
          | .error e s3 => .error e s3
          | .ok _ s3 =>
            match W.modsGet s3 mn with
            | some m => .ok m s3
            | none => .error ⟨W.keyErr mn, [], []⟩ s3
        match r2 with
        | .error e s3 =>
          if W.isImpErr e.exc then wFail W obj (W.excStr e.exc) s3 else .error e s3
        | .ok m s3 =>
          match wGetattribute W m path s3 with
          | .error e s4 =>
            if W.isAttr e.exc then wFail W obj (wDotted W mn name "it's not found as ") s4 else .error e s4
          | .ok r s4 =>
            if r = obj then .ok mn s4
            else wFail W obj (wDotted W mn name "it's not the same object as ") s4

end PyLean.Pickle.P
