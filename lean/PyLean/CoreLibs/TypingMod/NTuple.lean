import PyLean.CoreLibs.TypingMod.TDict
import PyLean.CoreLibs.TypingMod.Proto

/-! Lib/typing.py, CPython 3.15.2: `NamedTuple`, :3009-3146. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env)

/-- `collections.namedtuple(name, fields, defaults=, module=)`; `α` is the type of a class. -/
abbrev Mk (α : Type) := PStr → List PStr → List Ob → Option PStr → R α
/-- An `__annotate__` function by its outcome for each format. -/
abbrev Annot := Nat → R Ns
/-- `_make_nmtuple`, :3009-3013: the class, and what is assigned to `__annotate__` of it and of its `__new__`. -/
def makeNm {α : Type} (mk : Mk α) (name : PStr) (fields : List PStr) (annotate : Annot) (module : Option PStr) (defaults : List Ob) : R (α × Annot) := do pure (← mk name fields defaults module, annotate)
def fieldMsg (k : PStr) : PStr := cs "field " ++ k ++ cs " annotation must be a type"
/-- `{key: _type_check(val, f"field {key} annotation must be a type") for key, val in ...}`. -/
def checkFields (l : Ns) : R Ns := l.mapM fun p => do pure (p.1, ← typeCheck E p.2 { msg := fieldMsg p.1 })
/-- `_make_eager_annotate`, :3016-3027; `texts` is `annotationlib.annotations_to_string(types)`. -/
def eager (types : Ns) (texts : R Ns) : R Annot := do
  let c ← checkFields E types
  pure fun f => if f = 1 ∨ f = 3 then .ok c else if f = 4 then texts else .error ("NotImplementedError", cs (toString f))
/-- `NamedTuple(typename, fields)`, :3116-3140: `fields` is what the pairs of the argument are; the result has `__orig_bases__` too. -/
def namedTuple {α : Type} (mk : Mk α) (self : Ob) (texts : Ns → R Ns) (caller : R (Option PStr)) (name : PStr) (fields : R Ns) : R ((α × Annot) × List Ob) := do
  let types := upd [] (← checkFields E (← fields))
  let a ← eager E types (texts types)
  let m ← caller
  pure (← makeNm mk name (types.map (·.1)) a m [], [self])
/-- `_namedtuple_mro_entries`, :3144-3146; `self` is NamedTuple and `cls` is `_NamedTuple`. -/
def ntMro (self cls : Ob) (bases : List Ob) : R (List Ob) := if self ∈ bases then .ok [cls] else .error ("AssertionError", [])
/-- A base of a class statement: `_NamedTuple`, Generic, or another one. -/
inductive NB where
  | nt | generic | other
  deriving DecidableEq
/-- An item of the namespace: its value; the call of `__set_name__` of the type of the value, if there is one. -/
structure Item where
  key : PStr
  val : Ob
  setName : Option (Option Er)
/-- The annotations of the class body: `__annotations__` with their texts, a function, or none. -/
inductive Own where
  | dict (l : Ns) (texts : R Ns)
  | fn (f : Annot)
  | none
def prohibited : List PStr := ["__new__", "__init__", "__slots__", "__getnewargs__", "_fields", "_field_defaults", "_make", "_replace", "_asdict", "_source"].map cs
def special : List PStr := ["__module__", "__name__", "__annotations__", "__annotate__", "__annotate_func__", "__annotations_cache__"].map cs
/-- The names of the fields and the new `__annotate__`, :3049-3075. -/
def ownFields : Own → R (List PStr × Annot)
  | .dict l t => do pure (l.map (·.1), ← eager E l t)
  | .fn f => do
    let l ← f 3
    let _ ← l.mapM fun p => typeCheck E p.2 { msg := cs "field annotation must be a type" }
    pure (l.map (·.1), fun k => do let a ← f k; if k ≠ 4 then checkFields E a else pure a)
  | .none => .ok ([], fun _ => .ok [])
/-- The loop for the defaults, :3076-3084; `ds` are the names with a default so far. -/
def defaultsF (ns : List Item) : List PStr → List PStr → R (List PStr)
  | [], ds => .ok ds
  | n :: l, ds => if ns.any (·.key = n) then defaultsF ns l (ds ++ [n])
    else if ds ≠ [] then tErr (cs "Non-default namedtuple field " ++ n ++ cs " cannot follow default field" ++ (if ds.length > 1 then cs "s" else []) ++ cs " " ++ joinS ds)
    else defaultsF ns l ds
/-- The loop over the namespace, :3093-3115: the names that are assigned to the class, those whose `__set_name__` is called, and the exception. -/
def fill (fields : List PStr) : List Item → List PStr × List PStr × Option Er
  | [] => ([], [], none)
  | i :: l =>
    if i.key ∈ prohibited then ([], [], some ("AttributeError", cs "Cannot overwrite NamedTuple attribute " ++ i.key))
    else if i.key ∈ special then fill fields l
    else
      let a := if i.key ∈ fields then [] else [i.key]
      match i.setName with
      | some (some e) => (a, [i.key], some e)
      | some none => let r := fill fields l; (a ++ r.1, i.key :: r.2.1, r.2.2)
      | none => let r := fill fields l; (a ++ r.1, r.2)
/-- The new class: what `_make_nmtuple` gives; that Generic is a base after tuple, which also gives `__class_getitem__` and the call of `__init_subclass__`; the assigned names and those of the calls. -/
structure NC (α : Type) where
  cls : α × Annot
  bases : List NB
  assigned : List PStr
  named : List PStr
/-- `NamedTupleMeta.__new__`, :3040-3113: `cell` is that there is a `__classcell__`, `module` is `ns['__module__']`, `init` the call of `__init_subclass__`. In the bases `nt` stands for tuple in the end. -/
def ntNew {α : Type} (mk : Mk α) (init : R Unit) (name : PStr) (bases : List NB) (cell : Bool) (module : R (Option PStr)) (own : Own) (ns : List Item) : R (NC α) :=
  if .nt ∉ bases then .error ("AssertionError", [])
  else if cell then tErr (cs "uses of super() and __class__ are unsupported in methods of NamedTuple subclasses")
  else if .other ∈ bases then tErr (cs "can only inherit from a NamedTuple type and Generic")
  else do
    let f ← ownFields E own
    let ds ← defaultsF ns f.1 []
    let m ← module
    let c ← makeNm mk name f.1 f.2 m (ds.filterMap fun d => (ns.find? (·.key = d)).map (·.val))
    let r := fill f.1 ns
    match r.2.2 with
    | some e => .error e
    | none => if .generic ∈ bases then (do let _ ← init; pure ⟨c, bases, r.1, r.2.1⟩) else pure ⟨c, bases, r.1, r.2.1⟩
end PyLean.CoreLibs.TypingMod
