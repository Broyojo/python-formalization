import PyLean.ImportSys.Base

/-!
`importlib.reload(module)`, `Lib/importlib/__init__.py:94-136` (`_RELOADING` at `:91`), CPython
3.15.2.

The state is `sys.modules`, `importlib._RELOADING` and everything else (`St.u`, of any type).
Every attribute lookup and call the body makes is a fallible, state-changing callback (`Ops`):
`module.__spec__.name`, `module.__name__`, `parent.__path__`, `_bootstrap._find_spec(name,
pkgpath, target)`, the assignment `module.__spec__ = spec` and `_bootstrap._exec(spec, module)`.
They may raise, change `sys.modules` and `_RELOADING`, and call `reload` again (re-entrancy:
the difftest's `_exec` does).

Scope:
* objects are compared by identity (`Nat`); a `sys.modules` value is `none` for `None`;
* the name read from the module is a `Val` (`str`, `int`, `None` or a `SimpleNamespace`,
  unhashable), so the non-`str` paths (`rpartition` on an `int`, `dict` lookups with an
  unhashable key) are part of the model; keys compare with `==` of those types; a `str` subclass
  overriding `rpartition`, `__hash__` or `__eq__` is out of scope;
* `except AttributeError` / `except KeyError` catch the builtin classes (user subclasses are out of
  scope); `sys.modules` and `_RELOADING` are dicts (`sys.modules` may be mutated, not rebound);
* `raise ... from None` sets `__cause__` / `__suppress_context__`, which the outcome does not
  record.
-/

namespace PyLean.ImportSys.Reload

open PyLean.ImportSys

/-- An exception: class, `str()` of it, and `ImportError.name` (any object), `none` when not
set. -/
structure RExc where
  cls : String
  msg : String
  name : Option Val := none
  deriving Repr, DecidableEq

abbrev PyE := Except RExc

/-- `sys.modules` (key ↦ value, `none` the object `None`), `importlib._RELOADING` (key ↦ module)
and the rest of the interpreter state. -/
structure St (U : Type) where
  modules : List (Val × Option Nat)
  reloading : List (Val × Nat)
  u : U

/-- Code that runs on the state and returns a value or raises; changes made before an exception
stay. -/
abbrev RM (U α : Type) := St U → St U × PyE α

/-- `d.get(k)` / `k in d` / `d[k]` for a dict with keys of the types above: the first key `==` to
`k` (a dict holds one such key). -/
def lookupK {β : Type} (k : Val) : List (Val × β) → Option β
  | [] => none
  | (k', v) :: r => if k'.pyEq k then some v else lookupK k r

/-- `d[k] = v`: an existing key keeps its place, a new key goes last. -/
def setK {β : Type} (k : Val) (v : β) : List (Val × β) → List (Val × β)
  | [] => [(k, v)]
  | (k', w) :: r => if k'.pyEq k then (k', v) :: r else (k', w) :: setK k v r

/-- `del d[k]` when present. -/
def delK {β : Type} (k : Val) (l : List (Val × β)) : List (Val × β) :=
  l.filter (fun p => !p.1.pyEq k)

/-- `hash(k)` for the key types above: a `SimpleNamespace` is unhashable; the message is the one
`dict.get` raises (`Objects/dictobject.c`, 3.15). -/
def hashErr : Val → Option RExc
  | .ns _ | .ns0 => some { cls := "TypeError", msg :=
      "cannot use 'types.SimpleNamespace' as a dict key (unhashable type: 'types.SimpleNamespace')" }
  | _ => none

def isAttrErr (e : RExc) : Bool := e.cls == "AttributeError"

/-- The callbacks, over the state type `U`, spec objects `Sp` and `__path__` values `P`. -/
structure Ops (U Sp P : Type) where
  /-- `module.__spec__.name` (`:101`): both lookups, either may raise. -/
  specName : Nat → RM U Val
  /-- `module.__name__` (`:104`). -/
  getName : Nat → RM U Val
  /-- `parent.__path__` (`:122`), for the `sys.modules` value of the parent. -/
  getPath : Option Nat → RM U P
  /-- `_bootstrap._find_spec(name, pkgpath, target)` (`:126`). -/
  findSpec : String → Option P → Nat → RM U (Option Sp)
  /-- `module.__spec__ = spec` (`:126`). -/
  setSpec : Nat → Option Sp → RM U Unit
  /-- `_bootstrap._exec(spec, module)` (`:129`). -/
  exec : Sp → Nat → RM U Unit

def parentErr (pn : String) : RExc :=
  { cls := "ImportError", msg := s!"parent {reprStr pn} not in sys.modules", name := some (.str pn) }

def notFoundErr (n : String) : RExc :=
  { cls := "ModuleNotFoundError", msg := s!"spec not found for the module {reprStr n}",
    name := some (.str n) }

def notInModulesErr (v : Val) : RExc :=
  { cls := "ImportError", msg := s!"module {v.fmt} not in sys.modules", name := some v }

def noRpartition (v : Val) : RExc :=
  { cls := "AttributeError", msg := s!"'{v.tpName}' object has no attribute 'rpartition'" }

def typeErrNotModule : RExc := { cls := "TypeError", msg := "reload() argument must be a module" }

/-- `:100-106`: `name = module.__spec__.name`; on `AttributeError`, `name = module.__name__`; on
`AttributeError` again, `TypeError("reload() argument must be a module") from None`. -/
def reloadName {U Sp P : Type} (O : Ops U Sp P) (module : Nat) : RM U Val := fun s =>
  match O.specName module s with
  | (s1, .ok v) => (s1, .ok v)
  | (s1, .error e) =>
    if isAttrErr e then
      match O.getName module s1 with
      | (s2, .ok v) => (s2, .ok v)
      | (s2, .error e2) => if isAttrErr e2 then (s2, .error typeErrNotModule) else (s2, .error e2)
    else (s1, .error e)

/-- `:125-131` once `pkgpath` is known: `spec = module.__spec__ = _bootstrap._find_spec(name,
pkgpath, target)` (the call, then the attribute assignment), `ModuleNotFoundError` for `None`
(after the assignment), `_bootstrap._exec(spec, module)`, and `return sys.modules[name]` (read
again: the module may have replaced itself). -/
def reloadTail {U Sp P : Type} (O : Ops U Sp P) (n : String) (pkgpath : Option P)
    (module : Nat) : RM U (Option Nat) := fun s =>
  match O.findSpec n pkgpath module s with
  | (s1, .error e) => (s1, .error e)
  | (s1, .ok spec) =>
    match O.setSpec module spec s1 with
    | (s2, .error e) => (s2, .error e)
    | (s2, .ok ()) =>
      match spec with
      | none => (s2, .error (notFoundErr n))
      | some sp =>
        match O.exec sp module s2 with
        | (s3, .error e) => (s3, .error e)
        | (s3, .ok ()) =>
          match lookupK (.str n) s3.modules with
          | some v => (s3, .ok v)
          | none => (s3, .error { cls := "KeyError", msg := reprStr n })

/-- The `try` body, `:113-131`: `parent_name = name.rpartition('.')[0]` (`AttributeError` for a
non-`str` name); a non-empty parent must be in `sys.modules` (`KeyError` becomes
`ImportError("parent " + repr(parent_name) + " not in sys.modules", name=parent_name) from None`)
and `pkgpath = parent.__path__`; no parent gives `pkgpath = None`. -/
def reloadTry {U Sp P : Type} (O : Ops U Sp P) (name : Val) (module : Nat) :
    RM U (Option Nat) := fun s =>
  match name with
  | .str n =>
    let parentName := rpartition0 n
    if parentName.isEmpty then reloadTail O n none module s
    else
      match lookupK (.str parentName) s.modules with
      | none => (s, .error (parentErr parentName))
      | some parent =>
        match O.getPath parent s with
        | (s1, .error e) => (s1, .error e)
        | (s1, .ok p) => reloadTail O n (some p) module s1
  | v => (s, .error (noRpartition v))

/-- `importlib.reload(module)`, `Lib/importlib/__init__.py:94-136`:
* `:100-106` the name (`reloadName`);
* `:108-109` `sys.modules.get(name) is not module` (hashing the name first): `ImportError(f"module
  {name} not in sys.modules", name=name)`;
* `:110-111` `name in _RELOADING`: return `_RELOADING[name]`, the module being reloaded;
* `:112` `_RELOADING[name] = module`, then the `try` body (`reloadTry`);
* `:132-136` `finally`: `del _RELOADING[name]`, its `KeyError` ignored; the outcome of the body
  stands. -/
def reload {U Sp P : Type} (O : Ops U Sp P) (module : Nat) : RM U (Option Nat) := fun s =>
  match reloadName O module s with
  | (s1, .error e) => (s1, .error e)
  | (s1, .ok name) =>
    match hashErr name with
    | some e => (s1, .error e)
    | none =>
      if lookupK name s1.modules ≠ some (some module) then
        (s1, .error (notInModulesErr name))
      else
        match lookupK name s1.reloading with
        | some m' => (s1, .ok (some m'))
        | none =>
          let r := reloadTry O name module { s1 with reloading := setK name module s1.reloading }
          ({ r.1 with reloading := delK name r.1.reloading }, r.2)

end PyLean.ImportSys.Reload
