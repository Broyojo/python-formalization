import PyLean.CoreLibs.AnnotLib.Fun

/-! Lib/annotationlib.py, third part: ForwardRef, :54-359, and `_ExtraNameFixer`, :1212-1220. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)

/-- The locals for `eval`: the dict that the caller gave, itself, or a new dict; and what is in it. -/
structure Loc where
  given : Bool
  items : Names
  deriving DecidableEq
/-- What is hashed: the text, the module, the identity of the globals, `is_class`, the cell by its identity or the pairs of a dict of cells in the order of the names, the owner, the extra names in order or None. -/
structure HashKey where
  text : PStr
  module : V
  globals : Option Nat
  isClass : V
  cell : Cell
  owner : Option Nat
  extra : Option Names
  deriving DecidableEq
/-- More of the outside, for ForwardRef. A dict of globals is a number; its items are `globalsOf`. -/
structure RefWorld (τ : Type) extends World τ where
  /-- `getattr(x, name, None)` for `__dict__` and `__globals__`: a dict, or None. -/
  dictAttr : V → PStr → M (St × τ) (Option Nat)
  /-- `{}` as globals. -/
  newGlobals : M (St × τ) Nat
  /-- `getattr(owner, '__type_params__', None)`: a tuple, or None. -/
  typeParams : V → M (St × τ) (Option (List V))
  /-- `param.__name__`. -/
  paramName : V → M (St × τ) PStr
  /-- The items of `vars(x)`. -/
  varsOf : V → M (St × τ) Names
  /-- `arg.isidentifier() and not keyword.iskeyword(arg)`. -/
  ident : PStr → Bool
  /-- The attributes of the module builtins. -/
  builtin : St × τ → Names
  isLazy : V → Bool
  resolve : V → M (St × τ) V
  /-- `compile(text, '<string>', 'eval')`, a new code object by its number. -/
  compile : PStr → M (St × τ) Nat
  /-- `eval(code, globals, locals)` with a dict: the outcome, and what is then in the dict. -/
  evalDict : Nat → Nat → Loc → St × τ → (R V × Names) × (St × τ)
  /-- The same with the `_StringifierDict` of this number. -/
  evalFake : Nat → Nat → Nat → M (St × τ) V
  /-- `str(NotImplementedError(format))`. -/
  formatText : V → PStr
  /-- `ast.parse(text, mode='eval').body`. -/
  parseEval : PStr → R A
  /-- `x == y`. -/
  eq : V → V → M (St × τ) V
  /-- `bool(x)` for an object that `==` gives: it may raise, and may change the state. -/
  boolOf : V → M (St × τ) Bool
  /-- `x is y`. -/
  same : V → V → Bool
  hash : HashKey → M (St × τ) Int
  /-- `types.UnionType[a, b]`. -/
  union : V → V → M (St × τ) V
  /-- `typing._deprecation_warning_for_no_type_params_passed(name)`, `warnings._deprecated(name, message, remove=)`. -/
  warnParams : PStr → M (St × τ) Unit
  deprecated : PStr → PStr → Nat × Nat → M (St × τ) Unit
  /-- `typing.evaluate_forward_ref(ref, globals=, locals=, type_params=, _recursive_guard=)`. -/
  evalFwd : Nat → V → V → V → V → M (St × τ) V

variable {τ : Type} (W : RefWorld τ)

/-! ### Creation -/

/-- `arg, module, owner, is_argument, is_class`. -/
abbrev RefArgs := V × V × Option Nat × V × V
/-- The text of a str. -/
def strOf : V → M (St × τ) PStr | .k (.str t) => pure t | v => W.str v
/-- `__init__`, :69-98, on an object with the slots `f`. The slot `__stringifier_dict__` stays. The text of an `arg` of a subclass of str is `str(arg)`. -/
def initRef (f : Fr) (i : RefArgs) : M (St × τ) Fr :=
  if ¬ isStrV W.toWorld i.1 then do let t ← W.repr i.1; throw ("TypeError", cs "Forward reference must be a string -- got " ++ t)
  else do
    let t ← strOf W i.1
    pure { f with arg := some t, isArg := i.2.2.2.1, isClass := i.2.2.2.2, module := i.2.1, owner := i.2.2.1, globals := none, cell := .none, extra := none, code := none, node := .none, cache := none }
/-- `__init_subclass__`, :100-101. -/
def initSubclass {σ α : Type} (_args : List V) (_kwds : List (PStr × V)) : M σ α := throw ("TypeError", cs "Cannot subclass ForwardRef")

/-! ### The text and the code -/

def frM (i : Nat) : M (St × τ) Fr := fun s => (.ok (s.1.fr i), s)
def setM (i : Nat) (g : Fr → Fr) : M (St × τ) Unit := fun s => (.ok (), s.1.setFr i (g (s.1.fr i)), s.2)
/-- `__forward_arg__`, :267-276. -/
def argOf (i : Nat) : M (St × τ) PStr := do
  let f ← frM i
  match f.arg with
  | some t => pure t
  | none => match f.node with
    | .none => throw ("AssertionError", cs "Attempted to access '__forward_arg__' on an uninitialized ForwardRef")
    | .ast a => do let t ← W.unparse a; setM i (fun f => { f with arg := some t }); pure t
    | .name n => do let t ← W.unparse (.id n); setM i (fun f => { f with arg := some t }); pure t
/-- `_ExtraNameFixer.__init__`, :1214-1215: the attributes of the new object. -/
def initFixer (names : Names) : List (String × Names) := [("extra_names", names)]
/-- `_ExtraNameFixer.visit_Name`, :1217-1220. `node` is a Name with the identifier `n`. -/
def visitName (names : Names) (n : PStr) (node : A) : M (St × τ) A := match names.lookup n with
  | some v => do let t ← typeRepr W.toWorld v; pure (aName t)
  | none => pure node
mutual
/-- `NodeTransformer.visit` with that `visit_Name`: the fields in their order, the items of a list in theirs. -/
def visit (names : Names) : A → M (St × τ) A
  | .node "Name" [.id n, c] => visitName W names n (.node "Name" [.id n, c])
  | .node c l => do let l ← visitL names l; pure (.node c l)
  | .seq l => do let l ← visitL names l; pure (.seq l)
  | a => pure a
def visitL (names : Names) : List A → M (St × τ) (List A)
  | [] => pure []
  | a :: l => do let a ← visit names a; let l ← visitL names l; pure (a :: l)
end
/-- `__resolved_str__`, :278-294. -/
def resolvedStr (i : Nat) : M (St × τ) PStr := do
  let f ← frM i
  match f.cache with
  | some t => pure t
  | none => do
    let t ← argOf W i
    let f ← frM i
    let t ← (if f.extra.getD [] = [] then pure t else do let e ← lift (W.parseEval t); let e ← visit W (f.extra.getD []) e; W.unparse e : M (St × τ) PStr)
    setM i (fun f => { f with cache := some t })
    pure t
/-- `__forward_code__`, :296-305. -/
def codeOf (i : Nat) : M (St × τ) Nat := do
  let f ← frM i
  match f.code with
  | some c => pure c
  | none => do
    let t ← argOf W i
    fun s => match W.compile (rewriteStar t) s with
      | (.ok c, s) => (do setM i (fun f => { f with code := some c }); pure c : M (St × τ) Nat) s
      | (.error e, s) => if W.isa e.1 "SyntaxError" then (do let r ← W.repr (.k (.str t)); throw ("SyntaxError", cs "Forward reference must be an expression -- got " ++ r) : M (St × τ) Nat) s else (.error e, s)

/-! ### `evaluate` -/

def ownV : Option Nat → V | some o => .obj o | none => .k .none
/-- :141-145. -/
def classGlobals (name : V) : M (St × τ) (Option Nat) := fun s => if W.truthy name s then match W.module name s with
    | some m => if W.truthy m s then W.dictAttr m (cs "__dict__") s else (.ok none, s)
    | none => (.ok none, s)
  else (.ok none, s)
/-- The globals of the owner, :139-149. -/
def ownerGlobals (owner : Option Nat) : M (St × τ) (Option Nat) :=
  if W.isType (ownV owner) then getOr W.toWorld (ownV owner) "__module__" >>= classGlobals W
  else if W.isModule (ownV owner) then W.dictAttr (ownV owner) (cs "__dict__")
  else if W.callable (ownV owner) then W.dictAttr (ownV owner) (cs "__globals__")
  else pure none
/-- The `__dict__` of `sys.modules.get(module, None)`, :133-136; None without a module. -/
def moduleDict (f : Fr) : M (St × τ) (Option Nat) := fun s => if f.module = .k .none then (.ok none, s) else match W.module f.module s with
  | some m => W.dictAttr m (cs "__dict__") s
  | none => (.ok none, s)
/-- `globals`, :133-153. -/
def pickGlobals (f : Fr) (globals owner : Option Nat) : M (St × τ) Nat := match globals with
  | some g => pure g
  | none => moduleDict W f >>= fun g => match g with
    | some g => pure g
    | none => match f.globals with
      | some g => pure g
      | none => ownerGlobals W owner >>= fun g => match g with
        | some g => pure g
        | none => W.newGlobals
/-- `locals.setdefault(name, value)`. -/
def setdefault (l : Names) (n : PStr) (v : V) : Names := if (l.lookup n).isSome then l else l ++ [(n, v)]
def addParams : List V → Names → M (St × τ) Names
  | [], l => pure l
  | p :: ps, l => do let n ← W.paramName p; addParams ps (setdefault l n p)
def addCells : List (PStr × Nat) → Names → M (St × τ) Names
  | [], l => pure l
  | (n, c) :: cs, l => fun s => addCells cs (match W.cell c s with | some v => setdefault l n v | none => l) s
/-- :155-156. -/
def tpsM (tps : Option (List V)) (owner : Option Nat) : M (St × τ) (Option (List V)) := if tps = none ∧ owner ≠ none then W.typeParams (ownV owner) else pure tps
def isDict : Cell → Bool | .dict _ => true | _ => false
/-- :158-169. -/
def startM (f : Fr) (locals : Option Names) (tps : Option (List V)) (owner : Option Nat) : M (St × τ) Loc := match locals with
    | none => if W.isType (ownV owner) then W.varsOf (ownV owner) >>= fun l => pure ⟨false, l⟩ else pure ⟨false, []⟩
    | some l => pure ⟨!(tps.isSome || isDict f.cell || !(f.extra.getD []).isEmpty), l⟩
def cellsOf : Cell → List (PStr × Nat) | .dict l => l | _ => []
/-- `type_params` and `locals`, :155-190. -/
def pickLocals (f : Fr) (locals : Option Names) (tps : Option (List V)) (owner : Option Nat) : M (St × τ) Loc :=
  tpsM W tps owner >>= fun tps => startM W f locals tps owner >>= fun l => addParams W (tps.getD []) l.items >>= fun a => addCells W (cellsOf f.cell) a >>= fun a => pure ⟨l.given, upd a (f.extra.getD [])⟩
/-- A single name, :193-218. -/
def evalName (i : Nat) (fwd : Bool) (t : PStr) (g : Nat) (l : Names) : M (St × τ) V := fun s =>
  match ((l.lookup t).or ((W.globalsOf g s).lookup t)).or ((W.builtin s).lookup t) with
  | some v => if W.isLazy v then (match W.resolve v s with
      | (.error e, s) => if W.isa e.1 "Exception" ∧ fwd then (.ok (.st i), s) else (.error e, s)
      | r => r) else (.ok v, s)
  | none => if fwd then (.ok (.st i), s) else (.error ("NameError", cs "name '" ++ t.take 200 ++ cs "' is not defined"), s)
/-- The second evaluation, :229-242, in the state `s`; the locals have now the items `l`. -/
def again (i : Nat) (g c : Nat) (owner : Option Nat) (l : Names) (s : St × τ) : R V × (St × τ) :=
  let d := s.1.sds.length
  match W.evalFake c g d ({ s.1 with sds := s.1.sds ++ [initD (upd (upd (W.builtin s) (W.globalsOf g s)) l) (some g) owner (s.1.fr i).isClass 3] }, s.2) with
  | (.ok v, s) => (.ok v, transmogrify d (s.1.fr i).cell s.1, s.2)
  | (.error e, s) => if W.isa e.1 "Exception" then (.ok (.st i), s) else (.error e, s)
/-- After the first evaluation, :221-225. -/
def afterFirst (i : Nat) (fwd : Bool) (g c : Nat) (owner : Option Nat) : (R V × Names) × (St × τ) → R V × (St × τ)
  | ((.ok v, _), s) => (.ok v, s)
  | ((.error e, l), s) => if W.isa e.1 "Exception" ∧ fwd then again W i g c owner l s else (.error e, s)
/-- An expression, :220-242. -/
def evalExpr (i : Nat) (fwd : Bool) (g : Nat) (l : Loc) (owner : Option Nat) : M (St × τ) V := codeOf W i >>= fun c s => afterFirst W i fwd g c owner (W.evalDict c g l s)
/-- `globals, locals, type_params, owner, format`. -/
abbrev EvalArgs := Option Nat × Option Names × Option (List V) × Option Nat × V
/-- After the format and the single cell, :130-242. `fwd` is `is_forwardref_format`. -/
def evalRest (i : Nat) (a : EvalArgs) (fwd : Bool) : M (St × τ) V := do
  let f ← frM i
  let owner := a.2.2.2.1.or f.owner
  let g ← pickGlobals W f a.1 owner
  let f ← frM i
  let l ← pickLocals W f a.2.1 a.2.2.1 owner
  let t ← argOf W i
  if W.ident t then evalName W i fwd t g l.items else evalExpr W i fwd g l owner
/-- The contents of `__cell__`, if it is a single cell that is not empty. -/
def single (i : Nat) (s : St × τ) : Option V := match (s.1.fr i).cell with | .cell c => W.cell c s | _ => none
/-- :125-129. -/
def orCell (i : Nat) (k : M (St × τ) V) : M (St × τ) V := fun s => match single W i s with
  | some v => (.ok v, s)
  | none => k s
/-- `evaluate`, :103-242. -/
def evaluateRef (i : Nat) (a : EvalArgs) : M (St × τ) V :=
  if fmtIs a.2.2.2.2 4 then do let t ← resolvedStr W i; pure (.k (.str t))
  else if ¬ (fmtIs a.2.2.2.2 1 ∨ fmtIs a.2.2.2.2 3) then throw ("NotImplementedError", W.formatText a.2.2.2.2)
  else orCell W i (evalRest W i a (fmtIs a.2.2.2.2 3))
def deprecatedText : PStr := cs "{name} is a private API and is retained for compatibility, but will be removed in Python 3.16. Use ForwardRef.evaluate() or typing.evaluate_forward_ref() instead."
/-- `_evaluate`, :244-265. `type_params` none is the default. -/
def evaluateOld (i : Nat) (globals locals : V) (tps : Option V) (guard : V) : M (St × τ) V := do
  if tps = none then W.warnParams (cs "typing.ForwardRef._evaluate") else pure ()
  W.deprecated (cs "ForwardRef._evaluate") deprecatedText (3, 16)
  W.evalFwd i globals locals (tps.getD (.tup [])) guard

/-! ### Comparison, hash, `|`, repr -/

/-- `a <= b` of two str. -/
def leS : PStr → PStr → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => a < b || (a = b && leS l m)
def ins {β : Type} (p : PStr × β) : List (PStr × β) → List (PStr × β)
  | [] => [p]
  | q :: l => if leS p.1 q.1 then p :: q :: l else q :: ins p l
/-- `sorted(d.items())`. The names of a dict are different, so the values are not compared. -/
def sortN {β : Type} (l : List (PStr × β)) : List (PStr × β) := l.foldr ins []
/-- `tuple(sorted(names.items())) if names else None`. -/
def extraKey (n : Option Names) : Option Names := if n.getD [] = [] then none else some (sortN (n.getD []))
/-- `==` of two tuples of pairs: the first pair that differs decides, and then the length. An item is equal to itself without `==`. An exception of `==`, or of bool of its result, passes. -/
def pairsEq : Names → Names → M (St × τ) Bool
  | (n, v) :: l, (m, w) :: k => if n ≠ m then pure false else if W.same v w then pairsEq l k else do
      let e ← W.eq v w
      let b ← W.boolOf e
      if b = true then pairsEq l k else pure false
  | [], [] => pure true
  | _, _ => pure false
/-- Dicts of cells with the same names and cells, or else the same object. -/
def cellEq : Cell → Cell → Bool
  | .dict l, .dict m => l.length = m.length && l.all fun p => m.lookup p.1 = some p.2
  | .none, .none => true
  | .cell a, .cell b => a = b
  | _, _ => false
def boolV (b : Bool) : V := .k (.bool b)
/-- `x and rest`. An exception of `bool(x)` passes. -/
def andM (x : V) (rest : M (St × τ) V) : M (St × τ) V := W.boolOf x >>= fun b => if b = true then rest else pure x
/-- `__eq__`, :307-329. `none` is NotImplemented. -/
def eqRef (i : Nat) (other : V) : M (St × τ) (Option V) := fun s => match other with
  | .st j => if (s.1.fr j).isRef then (do
      let t ← argOf W i; let u ← argOf W j; let f ← frM i; let g ← frM j
      let r ← (if t ≠ u then pure (boolV false) else do
        let x ← W.eq f.module g.module
        andM W x (if f.globals ≠ g.globals then pure (boolV false) else do
          let x ← W.eq f.isClass g.isClass
          andM W x (if ¬ cellEq f.cell g.cell then pure (boolV false) else do
            let x ← W.eq (ownV f.owner) (ownV g.owner)
            andM W x (match extraKey f.extra, extraKey g.extra with
              | none, none => pure (boolV true)
              | some a, some b => do let r ← pairsEq W a b; pure (boolV r)
              | _, _ => pure (boolV false)))) : M (St × τ) V)
      pure (some r) : M (St × τ) (Option V)) s else (.ok none, s)
  | _ => (.ok none, s)
def cellKey : Cell → Cell | .dict l => .dict (sortN l) | c => c
/-- `__hash__`, :331-343. -/
def hashRef (i : Nat) : M (St × τ) Int := do
  let t ← argOf W i; let f ← frM i
  W.hash ⟨t, f.module, f.globals, f.isClass, cellKey f.cell, f.owner, extraKey f.extra⟩
/-- `__or__`, `__ror__`, :345-349. -/
def orRef (i : Nat) (other : V) : M (St × τ) V := W.union (.st i) other
def rorRef (i : Nat) (other : V) : M (St × τ) V := W.union other (.st i)
/-- `__repr__`, :351-359. -/
def reprRef (i : Nat) : M (St × τ) PStr := do
  let f ← frM i
  let a ← (if f.module ≠ .k .none then do let t ← W.repr f.module; pure (cs ", module=" ++ t) else pure [] : M (St × τ) PStr)
  let f ← frM i
  let b : PStr ← fun s => (.ok (if W.truthy f.isClass s then cs ", is_class=True" else []), s)
  let c ← (match f.owner with | some o => do let t ← W.repr (.obj o); pure (cs ", owner=" ++ t) | none => pure [] : M (St × τ) PStr)
  let t ← resolvedStr W i
  let t ← W.repr (.k (.str t))
  pure (cs "ForwardRef(" ++ t ++ a ++ b ++ c ++ cs ")")
end PyLean.CoreLibs.AnnotLib
