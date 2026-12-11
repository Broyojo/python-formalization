import PyLean.Pickle.UMore

/-!
`_Unpickler.find_class` and the handlers that look objects up or build them
(`Lib/pickle.py`, 3.15.2): `find_class` with `_getattribute`, `load_global`,
`load_stack_global`, `get_extension` with `load_ext1/2/4`, `_instantiate` with `load_inst`
and `load_obj`. User code runs at every step (audit hooks, `__import__`, `getattr`,
`klass(*args)`, `cls.__new__`, an overriding `find_class`): each is any action on the
unpickler state, `sys.modules`, `_extension_cache` and `copyreg._inverted_registry`; it may
raise and re-enter.

Scope (stated): `self.find_class` is a parameter (`fc`, the default is `uFindClass`), but
`self._instantiate` is the default method; `str(err)` of a caught exception is its message
(one-argument exceptions); `isinstance(klass, type)` and `Py_UNICODE_ISPRINTABLE` (for
`repr` of non-ASCII names) are parameters; the `_compat_pickle` tables are parameters (they
are module globals that `find_class` reads at call time); `_inverted_registry` maps codes to
`(module, name)` pairs as `copyreg.add_extension` stores them.
-/

namespace PyLean.Pickle.U

open PyLean PyLean.Pickle

/-! ## `repr` of a `str` (`Objects/unicodeobject.c:12707-12800`) -/

def hexL (width n : Nat) : String :=
  String.ofList ((List.range width).reverse.map fun i => Char.ofNat (hexDigit (n / 16 ^ i % 16)).toNat)

/-- One character of `unicode_repr`; `pr` is `Py_UNICODE_ISPRINTABLE` (consulted for
`ch > 0x7f` only). -/
def reprCh (pr : Nat → Bool) (quote : Nat) (ch : Nat) : String :=
  if ch = quote ∨ ch = 0x5c then "\\" ++ (Char.ofNat ch).toString
  else if ch = 0x09 then "\\t"
  else if ch = 0x0d then "\\r"
  else if ch = 0x0a then "\\n"
  else if ch < 0x20 ∨ ch = 0x7f then "\\x" ++ hexL 2 ch
  else if ch < 0x7f then (Char.ofNat ch).toString
  else if pr ch then (Char.ofNat ch).toString
  else if ch < 0x100 then "\\x" ++ hexL 2 ch
  else if ch < 0x10000 then "\\u" ++ hexL 4 ch
  else "\\U" ++ hexL 8 ch

/-- `repr(s)`: double quotes when `s` has `'` and no `"`, else single quotes. -/
def strRepr (pr : Nat → Bool) (s : List Nat) : String :=
  let quote := if s.contains 0x27 ∧ ¬ s.contains 0x22 then 0x22 else 0x27
  (Char.ofNat quote).toString ++ String.join (s.map (reprCh pr quote)) ++ (Char.ofNat quote).toString

/-! ## `find_class` (:1709-1726) and `_getattribute` (:331-334) -/

/-- The code `find_class` runs and the tables it reads. -/
structure FEnv where
  /-- `sys.audit('pickle.find_class', module, name)`: the audit hooks. -/
  audit : List Nat → List Nat → UM Unit
  /-- `__import__(module, level=0)` (`builtins.__import__`, replaceable). -/
  imp : List Nat → UM Unit
  /-- `getattr(obj, name)`. -/
  ga : UV → List Nat → UM UV
  /-- `isinstance(e, AttributeError)`. -/
  isAttr : PyExc → Bool
  /-- `_compat_pickle.NAME_MAPPING`. -/
  nameMap : List ((List Nat × List Nat) × (List Nat × List Nat))
  /-- `_compat_pickle.IMPORT_MAPPING`. -/
  importMap : List (List Nat × List Nat)
  /-- `Py_UNICODE_ISPRINTABLE`. -/
  pr : Nat → Bool

/-- `name.split('.')`. -/
def splitDot : List Nat → List (List Nat)
  | [] => [[]]
  | c :: r =>
    if c = 46 then [] :: splitDot r
    else match splitDot r with
      | p :: ps => (c :: p) :: ps
      | [] => [[c]]

/-- `_getattribute(obj, dotted_path)` (:331-334): `getattr` along the path. -/
def getPath (ga : UV → List Nat → UM UV) : UV → List (List Nat) → UM UV
  | o, [] => pure o
  | o, p :: ps => do
    let o' ← ga o p
    getPath ga o' ps

/-- `sys.modules[module]`. -/
def modLookup (pr : Nat → Bool) (module : List Nat) : UM UV := do
  match (← get).mods.lookup module with
  | some m => pure m
  | none => throw (.keyError (strRepr pr module))

/-- The `_compat_pickle` renaming (:1712-1716). -/
def compatMap (E : FEnv) (module name : List Nat) : List Nat × List Nat :=
  match E.nameMap.lookup (module, name) with
  | some mn => mn
  | none =>
    match E.importMap.lookup module with
    | some m => (m, name)
    | none => (module, name)

/-- `find_class` (:1709-1726). `self.proto` and `self.fix_imports` are state, read after the
audit hooks ran (:1712, which may rebind either), and `self.proto` again after `__import__`
ran (:1718). -/
def uFindClass (E : FEnv) (module name : List Nat) : UM UV := do
  E.audit module name
  let s ← get
  let mn := if s.proto < 3 ∧ s.fix then compatMap E module name else (module, name)
  let module := mn.1
  let name := mn.2
  E.imp module
  if (← get).proto ≥ 4 ∧ 46 ∈ name then
    tryCatch (do getPath E.ga (← modLookup E.pr module) (splitDot name))
      (fun e => if E.isAttr e then
          throw (attributeError s!"Can't resolve path {strRepr E.pr name} on module {strRepr E.pr module}")
        else throw e)
  else
    E.ga (← modLookup E.pr module) name

/-! ## Handlers that call `self.find_class` -/

/-- `bytes.decode("utf-8")` (strict). -/
def decUtf8 (b : Bytes) : Py (List Nat) :=
  match utf8Dec false b with
  | some s => .ok s
  | none => .error unicodeDecodeError

/-- `load_global` (:1664-1668); `fc` is `self.find_class`. Each line is decoded before the
next is read. -/
def uLoadGlobal (F : File) (fc : List Nat → List Nat → UM UV) : UM Unit := do
  let module ← liftPy (decUtf8 (← uReadline F).dropLast)
  let name ← liftPy (decUtf8 (← uReadline F).dropLast)
  let klass ← fc module name
  push klass

/-- `load_stack_global` (:1671-1676): `self.append` is looked up before `find_class` runs. -/
def uLoadStackGlobal (fc : List Nat → List Nat → UM UV) : UM Unit := do
  let name ← popFrom (← get).sid
  let module ← popFrom (← get).sid
  match name, module with
  | .str n, .str m =>
    let t := (← get).aid
    let v ← fc m n
    pushTo t v
  | _, _ => throw (unpicklingError "STACK_GLOBAL requires str")

/-- `_extension_cache[code] = obj` (a dict store). -/
def extSet (code : Int) (v : UV) (m : List (Int × UV)) : List (Int × UV) := memoSet code v m

/-- `get_extension` (:1694-1707). -/
def uGetExtension (fc : List Nat → List Nat → UM UV) (code : Int) : UM Unit := do
  match (← get).extCache.lookup code with
  | some obj => push obj
  | none =>
    match (← get).invReg.lookup code with
    | none =>
      if code ≤ 0 then throw (unpicklingError "EXT specifies code <= 0")
      else throw (.valueError s!"unregistered extension code {code}")
    | some (m, n) =>
      let obj ← fc m n
      modify fun s => { s with extCache := extSet code obj s.extCache }
      push obj

/-- `load_ext1` (:1679-1681). -/
def uLoadExt1 (F : File) (fc : List Nat → List Nat → UM UV) : UM Unit := do
  let code ← uRead1 F
  uGetExtension fc code

/-- `load_ext2` (:1684-1686): `unpack('<H', ...)`. -/
def uLoadExt2 (F : File) (fc : List Nat → List Nat → UM UV) : UM Unit := do
  let code := leNat (← uUnpack F 2)
  uGetExtension fc code

/-- `load_ext4` (:1689-1691): `unpack('<i', ...)`, signed. -/
def uLoadExt4 (F : File) (fc : List Nat → List Nat → UM UV) : UM Unit := do
  let code := leInt (← uUnpack F 4)
  uGetExtension fc code

/-! ## `_instantiate` (:1623-1633), `load_inst` (:1635-1639), `load_obj` (:1642-1646) -/

/-- The code `_instantiate` runs. -/
structure IEnv where
  /-- `klass(*args)`. -/
  call : UV → List UV → UM UV
  /-- `klass.__new__(klass)`. -/
  new0 : UV → UM UV
  /-- `isinstance(klass, type)`. -/
  isType : UV → Bool
  /-- `getattr(obj, name)` (for `hasattr` and `klass.__name__`). -/
  ga : UV → List Nat → UM UV
  /-- `isinstance(e, AttributeError)`. -/
  isAttr : PyExc → Bool
  /-- `isinstance(e, TypeError)`. -/
  isTypeErr : PyExc → Bool
  /-- `str(obj)` (`%s` formatting). -/
  str : UV → UM String
  /-- `Py_UNICODE_ISPRINTABLE`. -/
  pr : Nat → Bool

def nameGIA : List Nat := "__getinitargs__".toList.map Char.toNat
def nameName : List Nat := "__name__".toList.map Char.toNat

/-- `hasattr(obj, name)`: `True` if `getattr` answers, `False` on an `AttributeError`, any
other exception propagates. -/
def hasAttr (I : IEnv) (o : UV) (name : List Nat) : UM Bool :=
  tryCatch (do let _ ← I.ga o name; pure true) (fun e => if I.isAttr e then pure false else throw e)

/-- The `TypeError` `_instantiate` raises (:1629-1630): its two arguments are the message
and the traceback, so its `str` is the tuple's `repr` (the traceback's address elided). -/
def ctorError (pr : Nat → Bool) (msg : String) : PyExc :=
  .typeError s!"({strRepr pr (msg.toList.map Char.toNat)}, <traceback object>)"

/-- The test of `_instantiate` (:1624-1625), evaluated left to right with short-circuit. -/
def uInstCond (I : IEnv) (klass : UV) (a : Nat) : UM Bool := do
  if (← get).list a ≠ [] then pure true
  else if ¬ I.isType klass then pure true
  else hasAttr I klass nameGIA

/-- The value of `_instantiate` (:1624-1632). -/
def uInstValue (I : IEnv) (klass : UV) (a : Nat) (cond : Bool) : UM UV :=
  if cond then
    tryCatch (do I.call klass ((← get).list a).reverse) (fun err =>
      if I.isTypeErr err then do
        let nm ← I.str (← I.ga klass nameName)
        throw (ctorError I.pr s!"in constructor for {nm}: {err.message}")
      else throw err)
  else I.new0 klass

/-- `_instantiate(klass, args)` (:1623-1633) with `args` the list with id `a`. -/
def uInstantiate (I : IEnv) (klass : UV) (a : Nat) : UM Unit := do
  let cond ← uInstCond I klass a
  let value ← uInstValue I klass a cond
  push value

/-- `load_inst` (:1635-1639); `self.pop_mark()` runs after `find_class`. -/
def uLoadInst (F : File) (fc : List Nat → List Nat → UM UV) (I : IEnv) : UM Unit := do
  let module ← liftPy (decodeAscii (← uReadline F).dropLast)
  let name ← liftPy (decodeAscii (← uReadline F).dropLast)
  let klass ← fc module name
  let a ← uPopMark
  uInstantiate I klass a

/-- `args.pop(0)` on the list with id `a` (Python order; the model stores it top first). -/
def popFirst (a : Nat) : UM UV := do
  let s ← get
  match (s.list a).reverse with
  | v :: r => set { s with lists := setList a r.reverse s.lists }; pure v
  | [] => throw (.indexError "pop from empty list")

/-- `load_obj` (:1642-1646). -/
def uLoadObj (I : IEnv) : UM Unit := do
  let a ← uPopMark
  let cls ← popFirst a
  uInstantiate I cls a

end PyLean.Pickle.U
