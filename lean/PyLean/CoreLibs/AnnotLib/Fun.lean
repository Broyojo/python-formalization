import PyLean.CoreLibs.AnnotLib.Conv

/-! Lib/annotationlib.py, second part: `call_annotate_function`, `get_annotations` and the functions around them, :725-1220. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)

/-! ### Outside -/

/-- `__module__`, `__self__` and `__qualname__` of a class or a function. -/
structure Self where
  isType : Bool
  /-- `obj.__module__` and `type(obj).__module__`. -/
  own : R V
  ofType : R V
structure Named where
  module : R V
  /-- `getattr(value, '__self__', None)`. -/
  self : R (Option Self)
  qual : R PStr
/-- What the functions use of a function: code, names and cells of its closure, the number of its globals, its defaults. -/
structure Fn where
  code : V
  freevars : List PStr
  closure : List Nat
  globals : Nat
  defaults : V
  kwdefaults : V
  deriving DecidableEq
/-- A cell for a new function: one that exists, or a new one with this content. -/
inductive Cl where
  | old (n : Nat) | new (v : V)
  deriving DecidableEq
/-- The outside for a state `St × τ`: the heap of stringifiers, and anything else. The functions that Python code can run get the whole state and may change it. -/
structure World (τ : Type) where
  /-- Is an exception of this class caught by `except base`? -/
  isa : String → String → Bool
  isType : V → Bool
  isModule : V → Bool
  callable : V → Bool
  /-- `isinstance(x, str)` for an object that is no plain str. -/
  isStr : V → Bool
  /-- `bool(x)`. -/
  truthy : V → St × τ → Bool
  /-- `isinstance(x, dict)`, and its items. -/
  asDict : V → St × τ → Option (List (V × V))
  /-- For a class, a function or a builtin function. -/
  named : V → Option Named
  fn : V → Option Fn
  /-- The exception of `x.name` for an object that is no function. -/
  noAttr : V → PStr → Er
  /-- `format(x, '')` in an f-string. -/
  str : V → M (St × τ) PStr
  repr : V → M (St × τ) PStr
  unparse : A → M (St × τ) PStr
  parse : PStr → R A
  /-- `getattr(x, name, default)`; none is an AttributeError. -/
  getattr : V → PStr → M (St × τ) (Option V)
  /-- `type.__dict__['__annotations__'].__get__(x)`. -/
  baseAnn : V → M (St × τ) V
  /-- `x(*args)`. -/
  call : V → List V → M (St × τ) V
  /-- `x.items()`, all of them. -/
  items : V → M (St × τ) (List (V × V))
  /-- `types.FunctionType(code, globals, closure=, argdefs=, kwdefaults=)`, where `globals` is the `_StringifierDict` of this number. -/
  mkFunc : V → Nat → Option (List Cl) → V → V → M (St × τ) V
  /-- `cell.cell_contents`; none if it is empty. -/
  cell : Nat → St × τ → Option V
  /-- `{**annotate.__builtins__, **annotate.__globals__}`. -/
  builtins : V → St × τ → Names
  globalsOf : Nat → St × τ → Names
  /-- `ref.evaluate(format=format)`. -/
  evaluate : Nat → Nat → M (St × τ) V
  /-- `sys.modules.get(name, None)`. -/
  module : V → St × τ → Option V
  /-- `dict(vars(x))`. -/
  vars : V → M (St × τ) V
  /-- `isinstance(x, functools.partial)`; false if functools is not in `sys.modules`. -/
  isPartial : V → St × τ → Bool
  /-- `{param.__name__: param for param in params} | locals`, where None is `{}`. -/
  withParams : V → Option V → M (St × τ) V
  /-- `eval(text, globals, locals)`. -/
  eval : PStr → Option V → Option V → M (St × τ) V

variable {τ : Type} (W : World τ)

def throw {σ α : Type} (e : Er) : M σ α := fun s => (.error e, s)
def valueErr {σ α : Type} (m : PStr) : M σ α := throw ("ValueError", m)
def heap {α : Type} (f : St → R α × St) : M (St × τ) α := fun s => let r := f s.1; (r.1, r.2, s.2)
/-- `x == n` for a format. An int or a bool; everything else is no format. -/
def fmtIs (v : V) (n : Nat) : Bool := match v with
  | .k (.int i) => i = (n : Int)
  | .k (.bool b) => b && n = 1
  | _ => false
def fmtV (n : Nat) : V := .k (.int n)

/-! ### Texts -/

/-- `_rewrite_star_unpack`, :1161-1168. -/
def rewriteStar (arg : PStr) : PStr := if (arg.dropWhile isSpace).head? = some 42 then cs "(" ++ arg ++ cs ",)[0]" else arg
/-- `ast.unparse(_template_to_ast(value))`. -/
def tmplText (l : List V) : M (St × τ) PStr := do
  let t ← lift (tmplAst { parse := W.parse, unparse := fun _ _ => .ok [], repr := fun _ _ => .ok [] } l); W.unparse t
/-- `module` of `type_repr`, :1131-1138. -/
def moduleOf (n : Named) : R V := match n.module with
  | .error e => .error e
  | .ok x => if x = .k .none then (match n.self with
      | .error e => .error e
      | .ok none => .ok x
      | .ok (some o) => if o.isType then o.own else o.ofType)
    else .ok x
/-- `type_repr`, :1122-1147. -/
def typeRepr (v : V) : M (St × τ) PStr := match W.named v with
  | some n => do
    let m ← lift (moduleOf n)
    if m = .k .none ∨ m = .k (.str (cs "builtins")) then lift n.qual
    else do let a ← W.str m; let q ← lift n.qual; pure (a ++ cs "." ++ q)
  | none => match v with
    | .tmpl l => tmplText W l
    | .k .ell => pure (cs "...")
    | v => W.repr v
/-- `isinstance(x, str)`. -/
def isStrV : V → Bool
  | .k (.str _) => true
  | v => W.isStr v
/-- The last two branches of `_stringify_single`, :925-928. -/
def singleText : V → M (St × τ) PStr
  | .tmpl l => tmplText W l
  | v => W.repr v
/-- `_stringify_single`, :919-928. -/
def stringifySingle (v : V) : M (St × τ) V :=
  if v = .k .ell then pure (.k (.str (cs "...")))
  else if isStrV W v then pure v
  else do let t ← singleText W v; pure (.k (.str t))
/-- A dict comprehension: `f` for each value, under the key. -/
def mapVals (f : V → M (St × τ) V) : List (V × V) → M (St × τ) (List (V × V))
  | [] => pure []
  | (k, v) :: l => do let x ← f v; let r ← mapVals f l; pure ((k, x) :: r)
/-- `annotations_to_string`, :1150-1158. -/
def toStrings (ann : V) : M (St × τ) V := do
  let l ← W.items ann
  let r ← mapVals (fun t => if isStrV W t then pure t else do let x ← typeRepr W t; pure (.k (.str x))) l
  pure (.dict r)

/-! ### `call_annotate_function` -/

/-- One cell of `_build_closure`, :895-915. `contents` is what is in the cell. -/
def closeCell (contents : Nat → Option V) (globals : Nat) (owner : Option Nat) (isClass : V) (d : Nat) (allow : Bool) (name : PStr) (cell : Nat) (s : St) : Cl × St :=
  if allow ∧ (contents cell).isSome then (.old cell, s)
  else (.new (.st s.frs.length), (s.add { isRef := false, node := .name name, cell := .cell cell, owner := owner, globals := some globals, isClass := isClass, sd := some d }).setSd d { s.sd d with made := (s.sd d).made ++ [s.frs.length] })
def closeLoop (contents : Nat → Option V) (globals : Nat) (owner : Option Nat) (isClass : V) (d : Nat) (allow : Bool) : List (PStr × Nat) → St → List Cl × St
  | [], s => ([], s)
  | (n, c) :: l, s => let r := closeCell contents globals owner isClass d allow n c s; let q := closeLoop contents globals owner isClass d allow l r.2; (r.1 :: q.1, q.2)
/-- `_build_closure`, :889-916. A function has as many cells as free names, and each name once. -/
def buildClosure (contents : Nat → Option V) (f : Fn) (owner : Option Nat) (isClass : V) (d : Nat) (allow : Bool) (s : St) : (Option (List Cl) × Cell) × St :=
  if f.closure = [] then ((none, .none), s)
  else let r := closeLoop contents f.globals owner isClass d allow (f.freevars.zip f.closure) s; ((some r.1, .dict (f.freevars.zip f.closure)), r.2)
/-- A new `_StringifierDict`, and its number. -/
def newDict (d : SD) (s : St) : R Nat × St := (.ok s.sds.length, { s with sds := s.sds ++ [d] })
/-- `isinstance(owner, type)`. -/
def ownerIsType (owner : Option Nat) : Bool := match owner with | some o => W.isType (.obj o) | none => false
/-- The call of the new function, whose outcome is a value. -/
def callW (d : Nat) (c : Cell) (g : V) : M (St × τ) (Nat × Cell × R V) := fun s => (.ok (d, c, (W.call g [fmtV 2] s).1), (W.call g [fmtV 2] s).2)
/-- `_build_closure(annotate, owner, isinstance(owner, type), globals, allow_evaluation=allow)`. -/
def closeM (f : Fn) (owner : Option Nat) (d : Nat) (allow : Bool) : M (St × τ) (Option (List Cl) × Cell) := fun s => heap (fun h => let r := buildClosure (fun n => W.cell n s) f owner (.k (.bool (ownerIsType W owner))) d allow h; (.ok r.1, r.2)) s
/-- The dict, the closure, the new function and its call with VALUE_WITH_FAKE_GLOBALS. The number of the dict and the cells are given back with the outcome of the call, which is not raised here; an exception before the call passes. -/
def fakeCall (f : Fn) (sd : SD) (owner : Option Nat) (allow : Bool) : M (St × τ) (Nat × Cell × R V) := do
  let d ← heap (newDict sd)
  let c ← closeM W f owner d allow
  let g ← W.mkFunc f.code d c.1 f.defaults f.kwdefaults
  callW W d c.2 g
/-- An attribute of `annotate`, which has all of them if it is a function, and none if not. -/
def fnOf (annotate : V) (first : String) : M (St × τ) Fn := match W.fn annotate with
  | some f => pure f
  | none => throw (W.noAttr annotate (cs first))
/-- :772-808. -/
def callString (annotate : V) (owner : Option Nat) (isEval : Bool) : M (St × τ) V := fun s =>
  let rest : M (St × τ) V := do
    let f ← fnOf W annotate "__closure__"
    let r ← fakeCall W f (initD [] none none (.k (.bool false)) 4) owner false
    let annos ← lift r.2.2
    if isEval then stringifySingle W annos else do let l ← W.items annos; let l ← mapVals (stringifySingle W) l; pure (.dict l)
  match W.call annotate [fmtV 2] s with
  | (.ok _, s) => rest s
  | (.error e, s) => if W.isa e.1 "NotImplementedError" then (do let v ← W.call annotate [fmtV 1]; toStrings W v : M (St × τ) V) s
    else if W.isa e.1 "Exception" then rest s else (.error e, s)
/-- `val.evaluate(format=Format.FORWARDREF) if isinstance(val, ForwardRef) else val`. -/
def evalRef (v : V) : M (St × τ) V := fun s => match v with
  | .st j => if (s.1.fr j).isRef then W.evaluate j 3 s else (.ok v, s)
  | v => (.ok v, s)
/-- :809-879. -/
def callForward (annotate : V) (owner : Option Nat) (isEval : Bool) : M (St × τ) V := do
  let f ← fnOf W annotate "__builtins__"
  let ns ← (fun s => (.ok (upd (W.builtins annotate s) (W.globalsOf f.globals s)), s) : M (St × τ) Names)
  let cls := V.k (.bool (ownerIsType W owner))
  let r ← fakeCall W f (initD ns (some f.globals) owner cls 3) owner true
  let second : M (St × τ) V := do
    let r ← fakeCall W f (initD [] (some f.globals) owner cls 3) owner false
    let result ← lift r.2.2
    heap (fun h => (.ok (), transmogrify r.1 r.2.1 h))
    if isEval then evalRef W result else do let l ← W.items result; let l ← mapVals (evalRef W) l; pure (.dict l)
  match r.2.2 with
  | .ok v => do heap (fun h => (.ok (), transmogrify r.1 r.2.1 h)); pure v
  | .error e => if W.isa e.1 "NotImplementedError" then W.call annotate [fmtV 1] else if W.isa e.1 "Exception" then second else throw e
/-- `call_annotate_function`, :733-886. -/
def callAnnotate (annotate format : V) (owner : Option Nat) (isEval : Bool) : M (St × τ) V := fun s =>
  if fmtIs format 2 then valueErr (cs "The VALUE_WITH_FAKE_GLOBALS format is for internal use only") s
  else match W.call annotate [format] s with
    | (.ok v, s) => (.ok v, s)
    | (.error e, s) => if ¬ W.isa e.1 "NotImplementedError" then (.error e, s)
      else if fmtIs format 4 then callString W annotate owner isEval s
      else if fmtIs format 3 then callForward W annotate owner isEval s
      else if fmtIs format 1 then throw ("RuntimeError", cs "annotate function does not support VALUE format") s
      else (do let t ← W.repr format; valueErr (cs "Invalid format: " ++ t) : M (St × τ) V) s
/-- `call_evaluate_function`, :725-730. -/
def callEvaluate (evaluate format : V) (owner : Option Nat) : M (St × τ) V := callAnnotate W evaluate format owner true

/-! ### `get_annotations` -/

/-- `get_annotate_from_class_namespace`, :931-940, for `obj[key]` and `obj.get(key, default)`. -/
def fromNamespace {σ : Type} (isa : String → String → Bool) (item : PStr → M σ V) (get : PStr → V → M σ V) : M σ V := fun s =>
  match item (cs "__annotate__") s with
  | (.ok v, s) => (.ok v, s)
  | (.error e, s) => if isa e.1 "KeyError" then get (cs "__annotate_func__") (.k .none) s else (.error e, s)
/-- `getattr(x, name, None)`. -/
def getOr (x : V) (name : String) : M (St × τ) V := do let r ← W.getattr x (cs name); pure (r.getD (.k .none))
/-- `_get_dunder_annotations`, :1188-1209. None is `none`. -/
def dunder (obj : V) : M (St × τ) (Option V) := fun s =>
  let check (ann : V) : M (St × τ) (Option V) := fun s =>
    if (W.asDict ann s).isSome then (.ok (some ann), s) else (do let t ← W.repr obj; valueErr (t ++ cs ".__annotations__ is neither a dict nor None") : M (St × τ) (Option V)) s
  if W.isType obj then match W.baseAnn obj s with
    | (.ok ann, s) => check ann s
    | (.error e, s) => if W.isa e.1 "AttributeError" then (.ok none, s) else (.error e, s)
  else (do let ann ← getOr W obj "__annotations__"; if ann = .k .none then pure none else check ann : M (St × τ) (Option V)) s
/-- The object as an owner. -/
def ownerOf : V → Option Nat
  | .obj n => some n
  | _ => none
/-- `_get_and_call_annotate`, :1171-1182. -/
def getCall (obj format : V) : M (St × τ) (Option V) := do
  let annotate ← getOr W obj "__annotate__"
  if annotate = .k .none then pure none else do
    let ann ← callAnnotate W annotate format (ownerOf obj) false
    fun s => if (W.asDict ann s).isSome then (.ok (some ann), s) else (do let t ← W.repr obj; valueErr (t ++ cs ".__annotate__ returned a non-dict") : M (St × τ) (Option V)) s
/-- `dict(ann)`. -/
def copyD (ann : V) : M (St × τ) V := fun s => (.ok (.dict ((W.asDict ann s).getD [])), s)
/-- The first part of `get_annotations`, :1001-1044: the annotations, where `inl` is returned at once and `inr` goes on. -/
def findAnn (obj format : V) (evalStr : Bool) : M (St × τ) (V ⊕ Option V) := fun s =>
  if evalStr ∧ ¬ fmtIs format 1 then valueErr (cs "eval_str=True is only supported with format=Format.VALUE") s
  else if fmtIs format 1 then (do
    match ← dunder W obj with
    | some a => pure (.inr (some a))
    | none => do let a ← getCall W obj format; pure (.inr a) : M (St × τ) (V ⊕ Option V)) s
  else if fmtIs format 3 then
    let next : M (St × τ) (V ⊕ Option V) := do
      match ← getCall W obj format with
      | some a => pure (.inr (some a))
      | none => do let a ← dunder W obj; pure (.inr a)
    match dunder W obj s with
    | (.ok (some a), s) => (do let r ← copyD W a; pure (.inl r) : M (St × τ) (V ⊕ Option V)) s
    | (.ok none, s) => next s
    | (.error e, s) => if W.isa e.1 "Exception" then next s else (.error e, s)
  else if fmtIs format 4 then (do
    match ← getCall W obj format with
    | some a => do let r ← copyD W a; pure (.inl r)
    | none => do
      match ← dunder W obj with
      | some a => do let r ← toStrings W a; pure (.inl r)
      | none => pure (.inr none) : M (St × τ) (V ⊕ Option V)) s
  else if fmtIs format 2 then valueErr (cs "The VALUE_WITH_FAKE_GLOBALS format is for internal use only") s
  else (do let t ← W.repr format; valueErr (cs "Unsupported format " ++ t) : M (St × τ) (V ⊕ Option V)) s
/-- `modelFuel` is never an outcome of Python. -/
def fuelErr : Er := ("modelFuel", [])
/-- The loop of `get_annotations`, :1072-1094, with `seen` as the objects in `_seen_ids`. -/
def unwrapLoop : Nat → List V → V → M (St × τ) V
  | 0, _, _ => throw fuelErr
  | n + 1, seen, u => fun s =>
    match W.getattr u (cs "__wrapped__") s with
    | (.error e, s) => (.error e, s)
    | (.ok (some _), s) => (match W.getattr u (cs "__wrapped__") s with
      | (.error e, s) => (.error e, s)
      | (.ok none, s) => (.error (W.noAttr u (cs "__wrapped__")), s)
      | (.ok (some c), s) => if c ∈ seen then (.ok u, s) else unwrapLoop n (c :: seen) c s)
    | (.ok none, s) => if W.isPartial u s then (do
        match ← W.getattr u (cs "func") with
        | none => throw (W.noAttr u (cs "func"))
        | some c => if c ∈ seen then pure u else unwrapLoop n (c :: seen) c : M (St × τ) V) s
      else (.ok u, s)
def noneOr (v : V) : Option V := if v = .k .none then none else some v
/-- `obj_globals`, `obj_locals`, `unwrap` before the loop, :1047-1070. -/
def firstSpaces (obj : V) : M (St × τ) (Option V × Option V × Option V) :=
  if W.isType obj then do
    let name ← getOr W obj "__module__"
    let g ← (fun s => if W.truthy name s then match W.module name s with
        | some m => if W.truthy m s then (do let g ← getOr W m "__dict__"; pure (noneOr g) : M (St × τ) (Option V)) s else (.ok none, s)
        | none => (.ok none, s)
      else (.ok none, s) : M (St × τ) (Option V))
    let l ← W.vars obj
    pure (g, some l, some obj)
  else if W.isModule obj then do
    match ← W.getattr obj (cs "__dict__") with
    | none => throw (W.noAttr obj (cs "__dict__"))
    | some g => pure (noneOr g, none, none)
  else if W.callable obj then do let g ← getOr W obj "__globals__"; pure (noneOr g, none, some obj)
  else pure (none, none, none)
/-- `if hasattr(unwrap, "__globals__"): obj_globals = unwrap.__globals__`, :1095-1096. -/
def lastGlobals (u : V) (g : Option V) : M (St × τ) (Option V) := do
  match ← W.getattr u (cs "__globals__") with
  | none => pure g
  | some _ => do
    match ← W.getattr u (cs "__globals__") with
    | none => throw (W.noAttr u (cs "__globals__"))
    | some x => pure (noneOr x)
/-- The namespaces for `eval`, :1046-1101. -/
def spaces (fuel : Nat) (obj : V) (globals locals : Option V) : M (St × τ) (Option V × Option V) :=
  if globals.isSome ∧ locals.isSome then pure (globals, locals) else do
    let r ← firstSpaces W obj
    let g ← (match r.2.2 with
      | none => pure r.1
      | some u => do let u ← unwrapLoop W fuel [u] u; lastGlobals W u r.1 : M (St × τ) (Option V))
    pure (globals.or g, locals.or r.2.1)
/-- `value` or the value of its text, :1112-1118. -/
def evalOne (g l : Option V) : V → M (St × τ) V
  | .k (.str t) => W.eval (rewriteStar t) g l
  | v => if W.isStr v then do let t ← W.str v; W.eval (rewriteStar t) g l else pure v
/-- `get_annotations`, :943-1119. `eval_str` is its truth value. -/
def getAnnotations (fuel : Nat) (obj : V) (globals locals : Option V) (evalStr : Bool) (format : V) : M (St × τ) V := do
  match ← findAnn W obj format evalStr with
  | .inl r => pure r
  | .inr none => if W.isType obj ∨ W.callable obj then pure (.dict []) else do let t ← W.repr obj; throw ("TypeError", t ++ cs " does not have annotations")
  | .inr (some ann) => fun s =>
    let l := (W.asDict ann s).getD []
    if l = [] then (.ok (.dict []), s)
    else if evalStr = false then (.ok (.dict l), s)
    else (do
      let sp ← spaces W fuel obj globals locals
      let tp ← W.getattr obj (cs "__type_params__")
      let loc ← (fun s => match tp with
        | some tp => if W.truthy tp s then (do let l ← W.withParams tp sp.2; pure (some l) : M (St × τ) (Option V)) s else (.ok sp.2, s)
        | none => (.ok sp.2, s) : M (St × τ) (Option V))
      let r ← mapVals (evalOne W sp.1 loc) l
      pure (.dict r) : M (St × τ) V) s
end PyLean.CoreLibs.AnnotLib
