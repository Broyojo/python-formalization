import PyLean.CoreLibs.InspectMod.Outside

/-! Lib/inspect.py, CPython 3.15.2: `_ParameterKind` and `Parameter`, :2632-2830. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-- The four slots of a `Parameter`, `none` for one that is not set yet. The inner `none` of the last two is `_empty`. -/
structure Slots (U : Type) where
  name : Option PStr := none
  kind : Option Kind := none
  dflt : Option (Option U) := none
  ann : Option (Option U) := none
  deriving DecidableEq, Repr
def Param.slots {U : Type} (p : Param U) : Slots U := ⟨some p.name, some p.kind, some p.dflt, some p.ann⟩

/-- `name` as a caller gives it: `_empty`, a str, or another object. -/
inductive NameV (U : Type) where
  | empty | str (s : PStr) | other (u : U)
  deriving DecidableEq, Repr
/-- `kind`: a member, or another object. -/
inductive KindV (U : Type) where
  | mem (k : Kind) | other (u : U)
  deriving DecidableEq, Repr

/-- `_ParameterKind.__new__(cls, description)`, :2647-2652, in a class with `n` members: the int, `_value_` and `description`. -/
def kindNew {D : Type} (n : Nat) (d : D) : Nat × Nat × D := (n, n, d)
/-- `self.name` of a member. -/
def Kind.name : Kind → PStr
  | .posOnly => cs "POSITIONAL_ONLY" | .posKw => cs "POSITIONAL_OR_KEYWORD" | .varPos => cs "VAR_POSITIONAL" | .kwOnly => cs "KEYWORD_ONLY" | .varKw => cs "VAR_KEYWORD"
/-- `_ParameterKind.__str__`, :2654-2655. -/
def kindStr (k : Kind) : PStr := k.name
/-- `repr` of a member, that of `enum.IntEnum`. -/
def kindRepr (k : Kind) : PStr := cs "<_ParameterKind." ++ k.name ++ cs ": " ++ [48 + k.num] ++ cs ">"

/-- `str.isdigit`, `str.isidentifier`, `keyword.iskeyword`. -/
def isDigits (s : PStr) : Bool := UnicodeObj.unicodeIsDigit s
def isIdent (s : PStr) : Bool := UnicodeObj.pyUnicodeIsIdentifier s
def kwds : List PStr := Misc.Keyword.kwlist.map cs
def isKeyword (s : PStr) : Bool := kwds.contains s

section
variable {ω U : Type} (W : World ω U)

/-- The object that `__init__` or `__setstate__` changes, and the outside. -/
abbrev PM (ω U α : Type) := XM (Exc U) (Slots U × ω) α
def out {α : Type} (m : M ω U α) : PM ω U α := fun s => ((m s.2).1, (s.1, (m s.2).2))
def upd (f : Slots U → Slots U) : PM ω U Unit := fun s => (.ok (), (f s.1, s.2))

/-- `_ParameterKind(kind)` in its `try`, :2698-2701. -/
def getKind : KindV U → M ω U Kind
  | .mem k => pure k
  | .other u => tryX (W.toKind u) fun e => if W.isValueError e then some (do
      let r ← W.repr u
      err "ValueError" (cs "value " ++ r ++ cs " is not a valid Parameter.kind")) else none
/-- The kind and the name that are stored for a str, or the exception, :2717-2740. -/
def checkName (k : Kind) (s : PStr) : Except (Exc U) (Kind × PStr) :=
  match s with
  | [] => .error (.py "IndexError" (cs "string index out of range"))
  | c :: r =>
    if c = 46 ∧ isDigits r then
      if k ≠ .posKw then .error (.py "ValueError" (cs "implicit arguments must be passed as positional or keyword arguments, not " ++ k.desc))
      else valid .posOnly (cs "implicit" ++ r)
    else if s = cs ".format" then valid k (cs "format")
    else valid k s
where
  valid (k : Kind) (s : PStr) : Except (Exc U) (Kind × PStr) :=
    if (isKeyword s ∧ k ≠ .posOnly) ∨ isIdent s = false then .error (.py "ValueError" (repr s ++ cs " is not a valid parameter name")) else .ok (k, s)
/-- `Parameter.__init__`, :2697-2742. The kind that `.0` gets is stored before the check of the name. -/
def pInit (i : NameV U × KindV U × Option U × Option U) : PM ω U Unit := do
  let k ← out (getKind W i.2.1)
  upd fun p => { p with kind := some k }
  if i.2.2.1 ≠ none ∧ (k = .varPos ∨ k = .varKw) then err "ValueError" (k.desc ++ cs " parameters cannot have default values")
  else
    upd fun p => { p with dflt := some i.2.2.1, ann := some i.2.2.2 }
    match i.1 with
    | .empty => err "ValueError" (cs "name is a required attribute for Parameter")
    | .other u => err "TypeError" (cs "name must be a str, not a " ++ W.typeName u)
    | .str s =>
      match checkName k s with
      | .ok (k, s) => upd fun p => { p with kind := some k, name := some s }
      | .error e => do
        upd fun p => if s.head? = some 46 ∧ isDigits s.tail ∧ k = .posKw then { p with kind := some .posOnly } else p
        raise e

/-- `self._x` for a slot. -/
def slot {σ A : Type} (n : String) : Option A → XM (Exc U) σ A
  | some a => pure a
  | none => err "AttributeError" (cs ("'inspect.Parameter' object has no attribute '" ++ n ++ "'"))
/-- `name`, `default`, `annotation`, `kind`, :2755-2768. -/
def pName (p : Slots U) : M ω U PStr := slot "_name" p.name
def pDefault (p : Slots U) : M ω U (Option U) := slot "_default" p.dflt
def pAnnotation (p : Slots U) : M ω U (Option U) := slot "_annotation" p.ann
def pKind (p : Slots U) : M ω U Kind := slot "_kind" p.kind

/-- `__reduce__`, :2744-2748: the class, the arguments, and the state as the dict of `_default` and `_annotation`. -/
def pReduce (p : Slots U) : M ω U ((PStr × Kind) × List (PStr × Option U)) := do
  let n ← slot "_name" p.name
  let k ← slot "_kind" p.kind
  let d ← slot "_default" p.dflt
  let a ← slot "_annotation" p.ann
  pure ((n, k), [(cs "_default", d), (cs "_annotation", a)])
/-- `state[k]` of a dict. -/
def item {σ A : Type} (k : String) (d : List (PStr × A)) : XM (Exc U) σ A := match d.lookup (cs k) with
  | some a => pure a
  | none => err "KeyError" (repr (cs k))
/-- `__setstate__`, :2750-2752. -/
def pSetstate (d : List (PStr × Option U)) : PM ω U Unit := do
  let a ← item "_default" d
  upd fun p => { p with dflt := some a }
  let a ← item "_annotation" d
  upd fun p => { p with ann := some a }

/-- `Parameter(name, kind, default=default, annotation=annotation)`. -/
def pNew (i : NameV U × KindV U × Option U × Option U) : M ω U (Slots U) := fun s => match pInit W i ({}, s) with
  | (.ok _, p, s) => (.ok p, s)
  | (.error e, _, s) => (.error e, s)
/-- An argument of `replace`, or the slot if it is `_void`. -/
def orSlot {σ A : Type} (n : String) (sl : Option A) : Option A → XM (Exc U) σ A
  | some a => pure a
  | none => slot n sl
/-- `replace`, :2770-2786; an argument that is not given is `none`. -/
def pReplace (i : Slots U × Option (NameV U) × Option (KindV U) × Option (Option U) × Option (Option U)) : M ω U (Slots U) := do
  let n ← orSlot "_name" (i.1.name.map .str) i.2.1
  let k ← orSlot "_kind" (i.1.kind.map .mem) i.2.2.1
  let a ← orSlot "_annotation" i.1.ann i.2.2.2.1
  let d ← orSlot "_default" i.1.dflt i.2.2.2.2
  pNew W (n, k, d, a)

/-- `'{}: {}'.format(formatted, annotation)`, :2796-2799. -/
def annPart (q : Bool) (f : PStr) : Option U → M ω U PStr
  | none => pure f
  | some a => do
    let t ← W.fmtAnn q a
    pure (f ++ cs ": " ++ t)
/-- `'{} = {}'.format(formatted, repr(default))`, :2801-2805. -/
def dfltPart (annotated : Bool) (f : PStr) : Option U → M ω U PStr
  | none => pure f
  | some d => do
    let t ← W.repr d
    pure (f ++ (if annotated then cs " = " else cs "=") ++ t)
/-- :2807-2810. -/
def starred (f : PStr) : Kind → PStr | .varPos => 42 :: f | .varKw => 42 :: 42 :: f | _ => f
/-- `_format`, :2791-2812. -/
def pFormat (i : Slots U × Bool) : M ω U PStr := do
  let k ← slot "_kind" i.1.kind
  let f ← slot "_name" i.1.name
  let a ← slot "_annotation" i.1.ann
  let f ← annPart W i.2 f a
  let d ← slot "_default" i.1.dflt
  let f ← dfltPart W a.isSome f d
  pure (starred f k)
/-- `__str__`, :2788-2789; `__repr__`, :2816-2817, with the name of the class. -/
def pStr (p : Slots U) : M ω U PStr := pFormat W (p, true)
def pRepr (i : Slots U × PStr) : M ω U PStr := do
  let t ← pStr W i.1
  pure (cs "<" ++ i.2 ++ cs " \"" ++ t ++ cs "\">")
/-- The hash of a slot. -/
def hashO : Option U → M ω U Int
  | none => pure W.emptyHash
  | some u => W.hash u
/-- `__hash__`, :2819-2820. -/
def pHash (p : Slots U) : M ω U Int := do
  let n ← slot "_name" p.name
  let k ← slot "_kind" p.kind
  let a ← slot "_annotation" p.ann
  let d ← slot "_default" p.dflt
  let a ← hashO W a
  let d ← hashO W d
  pure (W.tupHash [W.strHash n, k.num, a, d])

/-- `a == b` of two slots. -/
def eqO : Option U → Option U → M ω U (Res U)
  | none, none => pure (.bool true)
  | a, b => W.eq a b
/-- `bool(r)`. -/
def truthR : Res U → M ω U Bool
  | .bool b => pure b
  | .obj u => W.truth u
  | .notImpl => err "TypeError" (cs "NotImplemented should not be used in a boolean context")
/-- The other operand of `==`: the same object, another `Parameter`, or no `Parameter`. -/
inductive Other (A : Type) where
  | self | of (a : A) | foreign
  deriving DecidableEq
/-- `__eq__`, :2822-2830: the last comparison that `and` gets to, as it is. -/
def pEq (i : Slots U × Other (Slots U)) : M ω U (Res U) := match i.2 with
  | .self => pure (.bool true)
  | .foreign => pure .notImpl
  | .of q => do
    let n ← slot "_name" i.1.name
    let m ← slot "_name" q.name
    if n ≠ m then pure (.bool false)
    else
      let k ← slot "_kind" i.1.kind
      let l ← slot "_kind" q.kind
      if k ≠ l then pure (.bool false)
      else
        let d ← slot "_default" i.1.dflt
        let e ← slot "_default" q.dflt
        let r ← eqO W d e
        if ← truthR W r then
          let a ← slot "_annotation" i.1.ann
          let b ← slot "_annotation" q.ann
          eqO W a b
        else pure r
end
end PyLean.CoreLibs.InspectMod
