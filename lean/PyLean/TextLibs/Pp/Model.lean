import PyLean.CoreLibs.Cli.Steps
import PyLean.Core

/-!
Bodies of Lib/pprint.py, CPython 3.15.2: the module functions, `_safe_key`, the parts of `PrettyPrinter` that every printer uses, and
`_wrap_bytes_repr`. `O` is the type of all objects, and what an operation on one does is any function of the state (`World`). The methods of `self`
are any code too (`Meths`), as a subclass can override each.
-/

namespace PyLean.TextLibs.Pp

open PyLean PyLean.CoreLibs.Cli

abbrev T := List Nat

/-- The attributes of a `PrettyPrinter`, and everything else. -/
structure PS (U O : Type) where
  depth : O
  indentPer : Int := 1
  width : Int := 80
  stream : O
  compact : Bool := false
  expand : Bool := false
  sort : O
  underscore : O
  pending : Int := 0
  readable : Bool := true
  recursive : Bool := false
  u : U

abbrev M (U O α : Type) := XM PyExc (PS U O) α

/-- What the operations on objects do. -/
structure World (U O : Type) where
  none : O
  bool : Bool → O
  int : Int → O
  str : T → O
  isNone : O → Bool
  /-- `id(o)`, which runs nothing. -/
  id : O → Int
  /-- The truth test of `if`, `and` and `not`. -/
  truth : O → M U O Bool
  /-- `int(o)` -/
  toInt : O → M U O Int
  /-- `o <= 0`, and its truth -/
  leZero : O → M U O Bool
  /-- `len(o)` -/
  len : O → M U O Int
  /-- `a < b` -/
  lt : O → O → M U O O
  /-- `str(type(o))` and `type(o).__name__` -/
  typeStr : O → M U O T
  typeName : O → M U O T
  /-- `o.data` -/
  data : O → M U O O
  /-- `o[0]` and `o[1]` -/
  item : O → Nat → M U O O
  stdout : M U O O
  /-- A new `io.StringIO()`, and its `getvalue()` -/
  newText : M U O O
  getvalue : O → M U O O
  /-- `stream.write(text)` -/
  write : O → O → M U O Unit
  /-- `{}`; `k in context`; `context.copy()`; `context[k] = 1`; `del context[k]` -/
  newDict : M U O O
  has : O → Int → M U O Bool
  copy : O → M U O O
  add : O → Int → M U O Unit
  del : O → Int → M U O Unit
  /-- `self._dispatch.get(type(o).__repr__)`: the printer that is there, if any, as what it does with an object, a stream, `indent`, `allowance`,
  `context` and `level`. -/
  dispatch : O → M U O (Option (O → O → Int → Int → O → Int → M U O Unit))
  /-- The five tests of the `elif` for a dataclass, in their order: `is_dataclass(o)`, `isinstance(o, type)`, `o.__dataclass_params__.repr`,
  `hasattr(o.__repr__, "__wrapped__")`, `"__create_fn__" in o.__repr__.__wrapped__.__qualname__`, each with its truth. -/
  isDataclass : O → M U O Bool
  isType : O → M U O Bool
  paramsRepr : O → M U O Bool
  hasWrapped : O → M U O Bool
  isGenerated : O → M U O Bool
  /-- `except TypeError` -/
  isTypeError : PyExc → Bool

/-- The methods of `self`. `format` and what is like it give a triple of objects. -/
structure Meths (U O : Type) where
  safeRepr : O → O → O → Int → M U O (O × O × O)
  format : O → O → O → Int → M U O (O × O × O)
  repr : O → O → Int → M U O O
  format_ : O → O → Int → Int → O → Int → M U O Unit
  dataclass : O → O → Int → Int → O → Int → M U O Unit

section
variable {U O α : Type}
def get (f : PS U O → α) : M U O α := fun s => (.ok (f s), s)
def put (f : PS U O → PS U O) : M U O Unit := fun s => (.ok (), f s)
def spaces (n : Int) : T := List.replicate n.toNat 32
def dec (n : Int) : T := cs (toString n)

/-! ### `_safe_key`, `_recursion` -/

/-- `a < b` of two `str`. -/
def ltT : T → T → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: r, b :: q => if a < b then true else if b < a then false else ltT r q
/-- `(s, i) < (t, j)`. -/
def ltPair (s : T) (i : Int) (t : T) (j : Int) : Bool := if s = t then decide (i < j) else ltT s t

/-- `except TypeError: h`. -/
def exceptX (m : M U O α) (p : PyExc → Bool) (h : M U O α) : M U O α := fun s => match m s with
  | (.error e, s) => if p e then h s else (.error e, s)
  | r => r

/-- `_safe_key.__lt__`, :101-106, of the keys for `a` and `b` -/
def safeLt (W : World U O) (a b : O) : M U O O := exceptX (W.lt a b) W.isTypeError do
  let s ← W.typeStr a
  let t ← W.typeStr b
  return W.bool (ltPair s (W.id a) t (W.id b))

/-- `_safe_tuple`, :109-111; a `_safe_key` is what is in its slot, which `__init__`, :98-99, fills. -/
def safeTuple (W : World U O) (t : O) : M U O (O × O) := do
  let a ← W.item t 0
  let b ← W.item t 1
  return (a, b)

/-- `_recursion`, :952-954 -/
def recursion (W : World U O) (o : O) : M U O O := do
  let n ← W.typeName o
  return W.str (cs "<Recursion on " ++ n ++ cs " with id=" ++ dec (W.id o) ++ cs ">")

/-! ### `PrettyPrinter` -/

/-- The arguments of `PrettyPrinter`. -/
structure Args (O : Type) where
  indent : O
  width : O
  depth : O
  stream : O
  compact : O
  expand : O
  sort : O
  underscore : O

/-- `__init__`, :115-170 -/
def initB (W : World U O) (a : Args O) : M U O Unit := do
  let indent ← W.toInt a.indent
  let width ← W.toInt a.width
  if indent < 0 then raise (.valueError "indent must be >= 0")
  else
    let bad ← if W.isNone a.depth then pure false else W.leZero a.depth
    if bad = true then raise (.valueError "depth must be > 0")
    else if width = 0 then raise (.valueError "width must be != 0")
    else
      let c ← W.truth a.compact
      let both ← if c = true then W.truth a.expand else pure false
      if both = true then raise (.valueError "compact and expand are incompatible")
      else
        put fun s => { s with depth := a.depth }
        put fun s => { s with indentPer := indent }
        put fun s => { s with width := width }
        if W.isNone a.stream then
          let o ← W.stdout
          put fun s => { s with stream := o }
        else put fun s => { s with stream := a.stream }
        let c ← W.truth a.compact
        put fun s => { s with compact := c }
        let e ← W.truth a.expand
        put fun s => { s with expand := e }
        put fun s => { s with sort := a.sort }
        put fun s => { s with underscore := a.underscore }

/-- `pprint`, :172-175 -/
def pprintB (W : World U O) (S : Meths U O) (o : O) : M U O Unit := do
  let st ← get (·.stream)
  if W.isNone st then return
  else
    let st ← get (·.stream)
    let d ← W.newDict
    S.format_ o st 0 0 d 0
    let st ← get (·.stream)
    W.write st (W.str [10])

/-- `pformat`, :177-180 -/
def pformatB (W : World U O) (S : Meths U O) (o : O) : M U O O := do
  let sio ← W.newText
  let d ← W.newDict
  S.format_ o sio 0 0 d 0
  W.getvalue sio

/-- `isrecursive`, :182-183 -/
def isrecursiveB (W : World U O) (S : Meths U O) (o : O) : M U O O := do
  let d ← W.newDict
  let r ← S.format o d (W.int 0) 0
  return r.2.2

/-- `isreadable`, :185-187 -/
def isreadableB (W : World U O) (S : Meths U O) (o : O) : M U O O := do
  let d ← W.newDict
  let r ← S.format o d (W.int 0) 0
  if (← W.truth r.2.1) = true then return W.bool (!(← W.truth r.2.2)) else return r.2.1

/-- `format`, :658-663 -/
def formatB (S : Meths U O) (o ctx maxlevels : O) (level : Int) : M U O (O × O × O) := S.safeRepr o ctx maxlevels level

/-- `_repr`, :649-656 -/
def reprB (W : World U O) (S : Meths U O) (o ctx : O) (level : Int) : M U O O := do
  let c ← W.copy ctx
  let d ← get (·.depth)
  let r ← S.format o c d level
  if (← W.truth r.2.1) = false then put fun s => { s with readable := false }
  if (← W.truth r.2.2) = true then put fun s => { s with recursive := true }
  return r.1

/-- The `elif` of `_format`, :213-218 -/
def dataclassTest (W : World U O) (o : O) : M U O Bool := do
  if (← W.isDataclass o) = true then
    if (← W.isType o) = true then return false
    else if (← W.paramsRepr o) = true then
      if (← W.hasWrapped o) = true then W.isGenerated o else return false
    else return false
  else return false

/-- `_format`, :189-223 -/
def formatMB (W : World U O) (S : Meths U O) (o st : O) (indent allowance : Int) (ctx : O) (level : Int) : M U O Unit := do
  let pre ← get (·.pending)
  put fun s => { s with pending := 0 }
  if (← W.has ctx (W.id o)) = true then
    W.write st (← recursion W o)
    put fun s => { s with recursive := true }
    put fun s => { s with readable := false }
  else
    let rep ← S.repr o ctx level
    let width ← get (·.width)
    if (← W.len rep) > width - indent - pre - allowance then
      match ← W.dispatch o with
      | some p =>
        W.add ctx (W.id o)
        p o st indent allowance ctx (level + 1)
        W.del ctx (W.id o)
      | none =>
        if (← dataclassTest W o) = true then
          W.add ctx (W.id o)
          S.dataclass o st indent allowance ctx (level + 1)
          W.del ctx (W.id o)
        else W.write st rep
    else W.write st rep

/-- `_format_block_start` and `_format_block_end`, :225-228, :230-233 -/
def blockStart (t : T) (indent : Int) : M U O T := do
  if (← get (·.expand)) = true then return t ++ [10] ++ spaces indent else return t
def blockEnd (t : T) (indent : Int) : M U O T := do
  if (← get (·.expand)) = true then return [10] ++ spaces indent ++ t else return t
/-- `_child_indent`, :235-238 -/
def childIndent (indent pre : Int) : M U O Int := do
  if (← get (·.expand)) = true then return indent else return indent + pre
/-- `_format_child`, :245-254 -/
def formatChild (S : Meths U O) (o st : O) (indent allowance : Int) (ctx : O) (level pre : Int) : M U O Unit := do
  if (← get (·.expand)) = true then put fun s => { s with pending := pre }
  finallyX (S.format_ o st indent allowance ctx level) (put fun s => { s with pending := 0 })
/-- `_write_indent_padding`, :256-261, with `write` the method of `st` -/
def writePadding (W : World U O) (st : O) : M U O Unit := do
  if (← get (·.expand)) = true then
    let n ← get (·.indentPer)
    if n > 0 then W.write st (W.str (spaces n)) else return
  else
    let n ← get (·.indentPer)
    if n > 1 then W.write st (W.str (spaces (n - 1))) else return
/-- `_pprint_user_dict`, `_pprint_user_list` and `_pprint_user_string`, :748-749, :753-754, :758-759: three equal bodies -/
def userB (W : World U O) (S : Meths U O) (o st : O) (indent allowance : Int) (ctx : O) (level : Int) : M U O Unit := do
  let d ← W.data o
  S.format_ d st indent allowance ctx (level - 1)

/-! ### The functions of the module -/

/-- The class `PrettyPrinter` and the function `pprint`, as globals that the functions call. -/
structure Front (U O : Type) where
  make : Args O → M U O O
  pprint : O → O → M U O Unit
  pformat : O → O → M U O O
  safeRepr : O → O → O → O → Int → M U O (O × O × O)
  /-- `pprint(*args, **kwargs)` -/
  call : List O → List (T × O) → M U O Unit

/-- `pprint(object, stream, indent, width, depth, *, ...)`, :46-54, and `pformat`, :57-63 -/
def pprintF (F : Front U O) (o : O) (a : Args O) : M U O Unit := do
  let p ← F.make a
  F.pprint p o
def pformatF (W : World U O) (F : Front U O) (o : O) (a : Args O) : M U O O := do
  let p ← F.make { a with stream := W.none }
  F.pformat p o
/-- `pp`, :66-68 -/
def ppF (F : Front U O) (o : O) (args : List O) (sort : O) (kw : List (T × O)) : M U O Unit := F.call (o :: args) ((cs "sort_dicts", sort) :: kw)
/-- `PrettyPrinter()`, by the signature at :115-117 -/
def plainArgs (W : World U O) : Args O := ⟨W.int 1, W.int 80, W.none, W.none, W.bool false, W.bool false, W.bool true, W.bool false⟩
/-- What `saferepr`, `isreadable` and `isrecursive`, :71-83, have in common. -/
def tripleF (W : World U O) (F : Front U O) (o : O) : M U O (O × O × O) := do
  let p ← F.make (plainArgs W)
  let d ← W.newDict
  F.safeRepr p o d W.none 0
def safereprF (W : World U O) (F : Front U O) (o : O) : M U O O := do return (← tripleF W F o).1
def isreadableF (W : World U O) (F : Front U O) (o : O) : M U O O := do return (← tripleF W F o).2.1
def isrecursiveF (W : World U O) (F : Front U O) (o : O) : M U O O := do return (← tripleF W F o).2.2
end

/-! ### `_wrap_bytes_repr` -/

/-- `object[i: i+4]` for `i` in `range(0, len(object), 4)`. -/
def parts : T → List T
  | a :: b :: c :: d :: r => [a, b, c, d] :: parts r
  | [] => []
  | r => [r]

/-- The loop, :960-970, from `i` on, and :971-972: the pieces whose `repr`s are given. `rep` is `repr`. -/
def wrapGo (rep : T → T) (last allowance : Int) : Int → Int → T → List T → List T
  | _, _, cur, [] => if cur = [] then [] else [cur]
  | i, width, cur, p :: r =>
    let width := if i = last then width - allowance else width
    if (rep (cur ++ p)).length > width then (if cur = [] then [] else [cur]) ++ wrapGo rep last allowance (i + 4) width p r
    else wrapGo rep last allowance (i + 4) width (cur ++ p) r

/-- `_wrap_bytes_repr`, :957-972: the bytes of which it gives the `repr`, one after another. -/
def wrapBytes (rep : T → T) (o : T) (width allowance : Int) : List T := wrapGo rep (o.length / 4 * 4) allowance 0 width [] (parts o)

end PyLean.TextLibs.Pp
