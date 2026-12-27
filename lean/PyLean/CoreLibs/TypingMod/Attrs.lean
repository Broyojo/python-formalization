import PyLean.CoreLibs.TypingMod.Hints
import PyLean.CoreLibs.TypingMod.Proto
import PyLean.CoreLibs.TypingMod.Lazy

/-! Lib/typing.py, CPython 3.15.2: what the bodies assign and give back around the parts in the other files: the attributes of a new alias, the decorator `_tp_cache`, the pairs of `Literal`, and the results of the decorators. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env)

/-! ### The attributes of a new alias -/

/-- The attributes that an `__init__` assigns, in order. -/
abbrev Attrs := List (PStr × Ob)
def strOr (n : Option PStr) : Ob := match n with
  | some s => .str s
  | none => .none
def boolOb (b : Bool) : Ob := .val (if b then 1 else 0) 1
/-- `_BaseGenericAlias.__init__`, :1271-1275. -/
def baseAttrs (origin : Ob) (inst : Bool) (name : Option PStr) : Attrs :=
  [(cs "_inst", boolOb inst), (cs "_name", strOr name), (cs "__origin__", origin), (cs "__slots__", .none)]
/-- `if not isinstance(args, tuple): args = (args,)`. -/
def tupArgs (args : Ob) : List Ob := match args with
  | .tup l => l
  | a => [a]
/-- `_GenericAlias.__init__`, :1391-1403; `module` is `origin.__module__`. -/
def genAttrs (origin args : Ob) (inst : Bool) (name : Option PStr) (module : R Ob) : R Attrs := do
  let a := baseAttrs origin inst name
  let l := tupArgs args
  let a := a ++ [(cs "__args__", .tup (l.map fun x => if x = typingEll then .ell else x))]
  let ps ← collect E (isGP origin) false l
  let a := a ++ [(cs "__parameters__", .tup ps)]
  if name.getD [] = [] then do pure (a ++ [(cs "__module__", ← module)]) else pure a
/-- `_AnnotatedAlias.__init__`, :2221-2226. -/
def annAttrs (origin : Ob) (md : List Ob) (module : R Ob) : R Attrs := do
  let (origin, md) := match origin with | .ann o m => (o, m ++ md) | o => (o, md)
  let a ← genAttrs E origin origin true (some (cs "Annotated")) module
  pure (a ++ [(cs "__metadata__", .tup md)])

/-! ### `_tp_cache` -/

/-- `functools.lru_cache(typed=typed)(func)`; functions are numbers. -/
structure Lru where
  func : Nat
  typed : Bool
  deriving DecidableEq
/-- `_caches`, and the caches whose `cache_clear` is in `_cleanups`. -/
structure Caches where
  caches : List (Nat × Lru)
  cleanups : List Lru
  deriving DecidableEq
/-- What `_tp_cache` gives: `inner` for `func`, with the attributes that `functools.wraps(wrapped)` copies; or the function `decorator` for this `typed`. -/
inductive Deco where
  | inner (func wrapped : Nat)
  | decorator (typed : Bool)
  deriving DecidableEq
def cset (d : List (Nat × Lru)) (k : Nat) (v : Lru) : List (Nat × Lru) := if d.any (·.1 = k) then d.map fun p => if p.1 = k then (k, v) else p else d ++ [(k, v)]
/-- `decorator`, :400-420. -/
def decorate (typed : Bool) (func : Nat) (s : Caches) : Deco × Caches :=
  let cache : Lru := ⟨func, typed⟩
  (.inner func func, { caches := cset s.caches func cache, cleanups := s.cleanups ++ [cache] })
/-- `_tp_cache`, :395-425. -/
def tpCache (func : Option Nat) (typed : Bool) (s : Caches) : Deco × Caches := match func with
  | some f => decorate typed f s
  | none => (.decorator typed, s)
/-- A call of `inner` for `func`: the cache is looked up in `_caches` at each call; `same typed` is that two arguments make one key. -/
def callInner {α β : Type} (hash : α → Option Er) (same : Bool → α → α → Bool) (f : Nat → Nat → α → R β) (s : Caches) (func : Nat) (cache : List (α × β)) (k : Nat) (a : α) : Option (R β × List (α × β) × Nat) :=
  (s.caches.lookup func).map fun c => tpInner hash (same c.typed) (f c.func) cache k a

/-! ### `_value_and_type_iter` -/

/-- `type(a)`: the types of the objects of the trees. A class has a metaclass, which for two classes that are equal, and so are one, is one. -/
inductive Ty where
  | none | ell | str | tup | lst | ann | ga | union | fwd | form | tv | ps | tvt | sga
  | mcls (n : Nat) | val (t : Nat) | gen (k : Kind)
  deriving DecidableEq
def tyOf : Ob → Ty
  | .cls n => .mcls n
  | .none => .none
  | .ell => .ell
  | .str _ => .str
  | .val _ t => .val t
  | .form _ => .form
  | .tv _ => .tv
  | .ps _ => .ps
  | .tvt _ => .tvt
  | .tup _ => .tup
  | .lst _ => .lst
  | .gen k .. => .gen k
  | .ann .. => .ann
  | .ga .. => .ga
  | .union _ => .union
  | .fwd .. => .fwd
  | .sga _ => .sga
/-- `_value_and_type_iter`, :1752-1753. -/
def valueAndType (ps : List Ob) : List (Ob × Ty) := ps.map fun p => (p, tyOf p)
/-- `==` of two such pairs. -/
def tyPairEq (p q : Ob × Ty) : Bool := oeq p.1 q.1 && p.2 = q.2
/-- `Literal`, :767-800, by the pairs: `_deduplicate(value_and_type_parameters, unhashable_fallback=True)`, and the values of what is left. -/
def literalPairs (self : String) (ps : List Ob) : R Ob := do
  let d ← dedup (fun p => hashErr E p.1) tyPairEq (valueAndType (flattenLit ps)) true
  let l : List (Ob × Ty) := match d with | .inl l | .inr l => l
  mkGen E .literal (.form self) (l.map (·.1))

/-! ### The results of the decorators, and options that are not given -/

/-- `runtime_checkable(cls)`: the assignments, and the class. -/
def runtimeCheckableR (cls : Nat) (generic prot : Bool) (rep : R PStr) (marked : Bool) (members : List (PStr × Except Exc Bool)) : Rc × R Nat :=
  let r := runtimeCheckable E generic prot rep marked members
  (r.1, match r.2 with | some e => .error e | none => .ok cls)
/-- What a decorator gives back: `_overload_dummy`, the function that it got, or None. -/
inductive Back where
  | dummy | func (id : Nat) | none
  deriving DecidableEq
/-- `overload(func)`, :2707-2744. The AttributeError of a function without one of the attributes is caught. -/
def overload (g : Reg) (f : Fn) : Reg × Back := (overloadF g f, .dummy)
/-- `if format is None: format = annotationlib.Format.VALUE`, and `isinstance(obj, type)`, :2437-2439. -/
def typeHints (O : Outer) (n : Nat) (noCheck : Bool) (o : Opt) (format : Option Nat) (obj : List Base ⊕ Fun) : R Ns :=
  let o := { o with fmt := format.getD 1 }
  match obj with
  | .inl mro => classHints E O n noCheck o mro
  | .inr f => funHints E O n noCheck o f

/-! ### `NewType.__or__` and `__ror__`, :3531-3535 -/

/-- A NewType as an object of the trees: a `val`, equal only to itself. -/
structure NewT where
  id : Nat
  ty : Nat
def NewT.ob (s : NewT) : Ob := .val s.id s.ty
def NewT.or (s : NewT) (other : Ob) : R Ob := unionGet E (.tup [s.ob, other])
def NewT.ror (s : NewT) (other : Ob) : R Ob := unionGet E (.tup [other, s.ob])

/-! ### `__getattr__` of the module -/

/-- `__getattr__(attr)`, :3880-3949: the object is stored in the globals under the name. -/
def getattrG (rep : PStr → PStr) (warn : Dep → R Unit) (g : Dict Lazy) (attr : PStr) : R Lazy × Dict Lazy := match moduleGetattr rep warn attr with
  | .ok o => (.ok o, dset g attr o)
  | .error e => (.error e, g)
/-- `typing.attr`: what is in the globals, or what `__getattr__` gives. -/
def access (rep : PStr → PStr) (warn : Dep → R Unit) (g : Dict Lazy) (attr : PStr) : R Lazy × Dict Lazy := match g.lookup attr with
  | some o => (.ok o, g)
  | none => getattrG rep warn g attr
end PyLean.CoreLibs.TypingMod
