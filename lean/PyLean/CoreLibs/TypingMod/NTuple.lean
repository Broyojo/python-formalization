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
/-- A class of `_make_nmtuple`: the class of `collections.namedtuple`, `__annotate__` of it, and `__annotate__` of its `__new__`. -/
abbrev Nm (α : Type) := α × Annot × Annot
/-- `_make_nmtuple`, :3009-3013. -/
def makeNm {α : Type} (mk : Mk α) (name : PStr) (fields : List PStr) (annotate : Annot) (module : Option PStr) (defaults : List Ob) : R (Nm α) := do pure (← mk name fields defaults module, annotate, annotate)
def fieldMsg (k : PStr) : PStr := cs "field " ++ k ++ cs " annotation must be a type"
/-- `{key: _type_check(val, f"field {key} annotation must be a type") for key, val in ...}`. -/
def checkFields (l : Ns) : R Ns := l.mapM fun p => do pure (p.1, ← typeCheck E p.2 { msg := fieldMsg p.1 })
/-- `_make_eager_annotate`, :3016-3027; `texts` is `annotationlib.annotations_to_string(types)`. -/
def eager (types : Ns) (texts : R Ns) : R Annot := do
  let c ← checkFields E types
  pure fun f => if f = 1 ∨ f = 3 then .ok c else if f = 4 then texts else .error ("NotImplementedError", cs (toString f))
/-- The argument `fields` as the comprehension reads it: the pairs up to its end, or up to an exception, of the iterator or of an item that is no pair. -/
abbrev Pairs := Ns × Option Er
/-- The comprehension: a pair is checked before the next one is read. -/
def checkPairs (p : Pairs) : R Ns := do
  let c ← checkFields E p.1
  match p.2 with
  | some e => .error e
  | none => pure c
/-- `NamedTuple(typename, fields)`, :3116-3140; the result has `__orig_bases__` too. -/
def namedTuple {α : Type} (mk : Mk α) (self : Ob) (texts : Ns → R Ns) (caller : R (Option PStr)) (name : PStr) (fields : Pairs) : R (Nm α × List Ob) := do
  let types := upd [] (← checkPairs E fields)
  let a ← eager E types (texts types)
  let m ← caller
  pure (← makeNm mk name (types.map (·.1)) a m [], [self])
/-- `_namedtuple_mro_entries`, :3144-3146; `self` is NamedTuple and `cls` is `_NamedTuple`. -/
def ntMro (self cls : Ob) (bases : List Ob) : R (List Ob) := if self ∈ bases then .ok [cls] else .error ("AssertionError", [])
/-- A base: `_NamedTuple`, Generic, or another one; `tup` is the class tuple in the bases of the new class. -/
inductive NB where
  | nt | generic | other | tup
  deriving DecidableEq
/-- `type(val).__set_name__`: an AttributeError; another exception of the look-up; or a function, with the exception of its call. -/
inductive Look where
  | absent | fails (e : Er) | call (o : Option Er)
  deriving DecidableEq
/-- An item of the namespace: its value; `type(val).__name__`; `type(val).__set_name__`. -/
structure Item where
  key : PStr
  val : Ob
  tname : PStr
  setName : Look
/-- The annotations of the class body: `__annotations__` with their texts, a function, or none. -/
inductive Own where
  | dict (l : Ns) (texts : R Ns)
  | fn (f : Annot)
  | none
def prohibited : List PStr := ["__new__", "__init__", "__slots__", "__getnewargs__", "_fields", "_field_defaults", "_make", "_replace", "_asdict", "_source"].map cs
def special : List PStr := ["__module__", "__name__", "__annotations__", "__annotate__", "__annotate_func__", "__annotations_cache__"].map cs
/-- The names of the fields and the new `__annotate__`, :3050-3073. -/
def ownFields : Own → R (List PStr × Annot)
  | .dict l t => do pure (l.map (·.1), ← eager E l t)
  | .fn f => do
    let l ← f 3
    let _ ← l.mapM fun p => typeCheck E p.2 { msg := cs "field annotation must be a type" }
    pure (l.map (·.1), fun k => do let a ← f k; if k ≠ 4 then checkFields E a else pure a)
  | .none => .ok ([], fun _ => .ok [])
/-- The loop for the defaults, :3074-3082; `ds` are the names with a default so far. -/
def defaultsF (ns : List Item) : List PStr → List PStr → R (List PStr)
  | [], ds => .ok ds
  | n :: l, ds => if ns.any (·.key = n) then defaultsF ns l (ds ++ [n])
    else if ds ≠ [] then tErr (cs "Non-default namedtuple field " ++ n ++ cs " cannot follow default field" ++ (if ds.length > 1 then cs "s" else []) ++ cs " " ++ joinS ds)
    else defaultsF ns l ds
/-- The text of `e.add_note(...)`, :3105-3108. -/
def noteOf (typename : PStr) (i : Item) : PStr := cs "Error calling __set_name__ on " ++ E.sRep i.tname ++ cs " instance " ++ E.sRep i.key ++ cs " in " ++ E.sRep typename
/-- The loop over the namespace, :3091-3109, for the new class `c`: the attributes that are assigned to it, with their values; the arguments of each call of a `__set_name__`; and the exception that ends the loop, with the note that is added to it. -/
def fill {α : Type} (c : α) (typename : PStr) (fields : List PStr) : List Item → List (PStr × Ob) × List (Ob × α × PStr) × Option (Er × Option PStr)
  | [] => ([], [], none)
  | i :: l =>
    if i.key ∈ prohibited then ([], [], some (("AttributeError", cs "Cannot overwrite NamedTuple attribute " ++ i.key), none))
    else if i.key ∈ special then fill c typename fields l
    else
      let a := if i.key ∈ fields then [] else [(i.key, i.val)]
      match i.setName with
      | .absent => let r := fill c typename fields l; (a ++ r.1, r.2)
      | .fails e => (a, [], some (e, none))
      | .call (some e) => (a, [(i.val, c, i.key)], some (e, some (noteOf E typename i)))
      | .call none => let r := fill c typename fields l; (a ++ r.1, (i.val, c, i.key) :: r.2.1, r.2.2)
/-- `classmethod(f)` for a function of typing.py. -/
inductive ClassMethod where
  | of (name : String)
  deriving DecidableEq
/-- The new class: what `_make_nmtuple` gives; `__bases__`; `__class_getitem__`, if it is assigned before the loop; the attributes that the loop assigns; the arguments of the calls of `__set_name__`; that `__init_subclass__` of it is called in the end. -/
structure NC (α : Type) where
  cls : Nm α
  bases : List NB
  getitem : Option ClassMethod
  assigned : List (PStr × Ob)
  named : List (Ob × α × PStr)
  inited : Bool
/-- The outcome after the class is made: the class, or an exception of a `__set_name__` with a note that is added to it. -/
inductive Made (α : Type) where
  | cls (c : NC α)
  | noted (e : Er) (note : PStr)
/-- `NamedTupleMeta.__new__`, :3040-3113: `cell` is that there is a `__classcell__`, `module` is `ns['__module__']`, `init c` the call of `c.__init_subclass__`. -/
def ntNew {α : Type} (mk : Mk α) (init : α → R Unit) (name : PStr) (bases : List NB) (cell : Bool) (module : R (Option PStr)) (own : Own) (ns : List Item) : R (Made α) :=
  if .nt ∉ bases then .error ("AssertionError", [])
  else if cell then tErr (cs "uses of super() and __class__ are unsupported in methods of NamedTuple subclasses")
  else if bases.any (fun b => b ≠ .nt ∧ b ≠ .generic) then tErr (cs "can only inherit from a NamedTuple type and Generic")
  else do
    let bases := bases.map fun b => if b = .nt then .tup else b
    let f ← ownFields E own
    let ds ← defaultsF ns f.1 []
    let m ← module
    let c ← makeNm mk name f.1 f.2 m (ds.filterMap fun d => (ns.find? (·.key = d)).map (·.val))
    let getitem := if .generic ∈ bases then some (.of "_generic_class_getitem") else none
    let r := fill E c.1 name f.1 ns
    match r.2.2 with
    | some (e, none) => .error e
    | some (e, some n) => pure (.noted e n)
    | none => if .generic ∈ bases then (do let _ ← init c.1; pure (.cls ⟨c, bases, getitem, r.1, r.2.1, true⟩)) else pure (.cls ⟨c, bases, getitem, r.1, r.2.1, false⟩)
end PyLean.CoreLibs.TypingMod
