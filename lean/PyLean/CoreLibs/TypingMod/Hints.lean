import PyLean.CoreLibs.TypingMod.Eval
import PyLean.CoreLibs.TypingMod.Simple

/-! Lib/typing.py, CPython 3.15.2: `get_type_hints`, :2396-2514, and `no_type_check`, :2658-2691. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env) (O : Outer)

/-- What the function reads of a class of the MRO: what `annotationlib.get_annotations` gives for the format; the `__dict__` of its module, or `{}`; `vars(base)`; the names and objects of its `__type_params__`. -/
structure Base where
  ann : R Ns
  glob : Ns
  vars : Ns
  tps : Ns
/-- An object that is no class: `get_annotations`; that it is a module, callable, or has `__annotations__` or `__annotate__`; its repr; the globals; its type parameters. `glob` is the `__dict__` of a module. Of any other object `chain` has the objects that `__wrapped__` leads to, the object first, each by its identity and its `__globals__` (or `{}`), up to the last one or to the first that comes twice. -/
structure Fun where
  ann : R Ns
  isModule : Bool
  known : Bool
  repr : R PStr
  glob : Ns
  chain : List (Nat × Ns)
  tps : Ns
/-- The options: `globalns`, `localns`, `include_extras`, `format` (1 VALUE, 3 FORWARDREF, 4 STRING), and the object as an owner. -/
structure Opt where
  g : Option Ns
  l : Option Ns
  extras : Bool
  fmt : Nat
  owner : Option Nat
/-- The value for an annotation, :2458-2463 and :2502-2512. -/
def hintValue (n : Nat) (o : Opt) (isArg isCls : Bool) (g l : Ns) (v : Ob) : R Ob := do
  let v ← match v with | .str _ => makeFwd E v { isArg := isArg, isCls := isCls } none | v => pure v
  let v ← evalType E O n v { g := some g, l := some l, tps := some [], guard := [], fmt := some o.fmt, owner := o.owner, prefer := true } none
  pure (if v = .none then .cls 0 else v)
def upd (h : Ns) (l : Ns) : Ns := l.foldl (fun h p => dset h p.1 p.2) h
/-- `for name, value in ann.items(): ... hints[name] = value`. -/
def annLoop (f : Ob → R Ob) : Ns → Ns → R Ns
  | [], h => pure h
  | (k, v) :: l, h => do annLoop f l (dset h k (← f v))
/-- The two namespaces for a class, :2441-2456. -/
def baseNs (o : Opt) (b : Base) : Ns × Ns :=
  let g := o.g.getD b.glob
  let l := o.l.getD b.vars
  addParams true b.tps (if o.l.isNone ∧ o.g.isNone then (l, g) else (g, l))
def baseLoop (n : Nat) (o : Opt) : List Base → Ns → R Ns
  | [], h => pure h
  | b :: bs, h => do
    let ann ← b.ann
    if o.fmt = 4 then baseLoop n o bs (upd h ann)
    else
      let s := baseNs o b
      baseLoop n o bs (← annLoop (hintValue E O n o false true s.1 s.2) ann h)
def stripHints (h : Ns) : R Ns := h.mapM fun p => do pure (p.1, ← strip E (depth p.2) p.2)
/-- `noCheck` is the truth of `obj.__no_type_check__`. -/
def classHints (n : Nat) (noCheck : Bool) (o : Opt) (mro : List Base) : R Ns := do
  if noCheck then pure [] else
  let h ← baseLoop E O n o mro.reverse []
  if o.extras ∨ o.fmt = 4 then pure h else stripHints E h
/-- The loop over `__wrapped__`, :2488-2494. -/
def unwrap (repr : R PStr) : List Nat → List (Nat × Ns) → Ns → R Ns
  | _, [], g => pure g
  | seen, (i, g) :: l, _ => if i ∈ seen then do .error ("ValueError", cs "wrapper loop when unwrapping " ++ (← repr)) else unwrap repr (i :: seen) l g
/-- `globalns` of an object that is no class, :2482-2494. -/
def globF (o : Opt) (f : Fun) : R Ns := match o.g with
  | some g => pure g
  | none => if f.isModule then pure f.glob else unwrap f.repr [] f.chain []
def funHints (n : Nat) (noCheck : Bool) (o : Opt) (f : Fun) : R Ns := do
  if noCheck then pure [] else
  let h ← f.ann
  if h = [] ∧ ¬ f.isModule ∧ ¬ f.known then tErr ((← f.repr) ++ cs " is not a module, class, or callable.")
  else if o.fmt = 4 then pure h
  else
    let g ← globF o f
    let s := addParams false f.tps (g, o.l.getD g)
    let h ← annLoop (hintValue E O n o (!f.isModule) false s.1 s.2) h h
    if o.extras then pure h else stripHints E h

/-! ### `no_type_check` -/

/-- What an attribute is: a function, a bound method with the identity of its function, a class, or another object. -/
inductive NKind where
  | fn | meth (func : Nat) | cls | other
  deriving DecidableEq
/-- An object: its identity, its kind; `__qualname__` (None without one), `__name__`, `__module__`; the exception of the assignment, where `true` is for a TypeError; for an attribute of a class, the exception that ends its reading: of `getattr(arg, key)`, or of its `__qualname__`, `__name__` or `__module__`; the attributes in the order of `dir`. For a bound method the assignment is that to its function. -/
inductive Nt where
  | mk (id : Nat) (kind : NKind) (qual : Option PStr) (name : PStr) (module : Option PStr) (set : Set) (read : Option Er) (attrs : List Nt)
def Nt.id : Nt → Nat | .mk i .. => i
def Nt.kind : Nt → NKind | .mk _ k .. => k
def Nt.qual : Nt → Option PStr | .mk _ _ q .. => q
def Nt.name : Nt → PStr | .mk _ _ _ n .. => n
def Nt.module : Nt → Option PStr | .mk _ _ _ _ m .. => m
def Nt.set : Nt → Set | .mk _ _ _ _ _ s .. => s
def Nt.read : Nt → Option Er | .mk _ _ _ _ _ _ r _ => r
def Nt.attrs : Nt → List Nt | .mk _ _ _ _ _ _ _ l => l
/-- The attribute `m` is defined in the class with this qualified name and this module. -/
def own (qual : Option PStr) (module : Option PStr) (m : Nt) : Bool := match m.qual with
  | none => false
  | some q => q = qual.getD [] ++ cs "." ++ m.name ∧ m.module = module
/-- The assignments, in order: the identity of the object, the name of the attribute, the value; and the exception that ends the call. -/
abbrev Marked := List (Nat × PStr × Ob) × Option Er
mutual
def noTypeCheck : Nt → Marked
  | .mk i k q _ m s _ l =>
    let r := if k = .cls then marks q m l else ([], none)
    match r.2 with
    | some e => (r.1, some e)
    | none => match s with
      | none => (r.1 ++ [(i, cs "__no_type_check__", .val 1 1)], none)
      | some (c, e) => (r.1, if c then none else some e)
def marks (q m : Option PStr) : List Nt → Marked
  | [] => ([], none)
  | a :: l =>
    let r : Marked := match a.read with
      | some e => ([], some e)
      | none => if ¬ own q m a then ([], none) else match a.kind with
        | .fn => ([(a.id, cs "__no_type_check__", .val 1 1)], none)
        | .meth f => match a.set with
          | none => ([(f, cs "__no_type_check__", .val 1 1)], none)
          | some (_, e) => ([], some e)
        | .cls => noTypeCheck a
        | .other => ([], none)
    match r.2 with
    | some e => (r.1, some e)
    | none => let t := marks q m l; (r.1 ++ t.1, t.2)
end
/-- `no_type_check(arg)`: the assignments, and the object that comes back or the exception. -/
def noTypeCheckR (t : Nt) : List (Nat × PStr × Ob) × R Nat := match noTypeCheck t with
  | (l, none) => (l, .ok t.id)
  | (l, some e) => (l, .error e)
end PyLean.CoreLibs.TypingMod
