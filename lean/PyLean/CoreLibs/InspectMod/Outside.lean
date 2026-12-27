import PyLean.CoreLibs.InspectMod.Bind
import PyLean.UnicodeObj.TextCase
import PyLean.CoreLibs.Misc.Keyword

/-!
Lib/inspect.py, CPython 3.15.2: the outside.

What an arbitrary object does when it is compared, hashed, printed or asked for its truth is any function of the state outside: it may raise any exception and answer
differently the next time. Two objects of the type `U` are equal in Lean if they are the same object.
-/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-- An exception: one of Python by its class and text, or one of the user. -/
inductive Exc (U : Type) where
  | py (cls : String) (msg : PStr) | user (u : U)
  deriving DecidableEq, Repr
/-- What a comparison gives: a bool, NotImplemented, or another object. -/
inductive Res (U : Type) where
  | bool (b : Bool) | notImpl | obj (u : U)
  deriving DecidableEq, Repr

abbrev M (ω U α : Type) := XM (Exc U) ω α
def err {σ U α : Type} (c : String) (m : PStr) : XM (Exc U) σ α := raise (.py c m)

structure World (ω U : Type) where
  /-- `_ParameterKind(o)` for an object that is no member, :2699; a ValueError for one that is no value of a member. `isinstance(e, ValueError)`. -/
  toKind : U → M ω U Kind
  isValueError : Exc U → Bool
  /-- `repr(o)`, also of a value in `BoundArguments.arguments`; `type(o).__name__`. -/
  repr : U → M ω U PStr
  reprArg : Arg U → M ω U PStr
  typeName : U → PStr
  /-- `a == b`, where `none` is the class `_empty`; `bool(o)`; `a is b or a == b`, as a bool, of two values in dicts. -/
  eq : Option U → Option U → M ω U (Res U)
  truth : U → M ω U Bool
  same : Arg U → Arg U → M ω U Bool
  /-- `hash(o)`, that of a str, of `_empty`, and of a tuple and a frozenset with items of these hashes. -/
  hash : U → M ω U Int
  strHash : PStr → Int
  emptyHash : Int
  tupHash : List Int → Int
  setHash : List Int → Int
  /-- `formatannotation(o, quote_annotation_strings=q)`. -/
  fmtAnn : Bool → U → M ω U PStr

/-- `S` is a statement about the outcome of a body: `S i s R k` says that `R` is the exception of the body, or that `k` holds of its value and the state after it. `Only S m`: from every state,
the outcome of `m` has it and no other outcome does. -/
def Only {E σ ι α : Type} (S : ι → σ → Out E σ α → (α → σ → Prop) → Prop) (m : ι → XM E σ α) : Prop := ∀ i s R, (S i s R fun v s => R = (.ok v, s)) ↔ R = m i s
theorem only {E σ ι α : Type} {S : ι → σ → Out E σ α → (α → σ → Prop) → Prop} {m : ι → XM E σ α} (h : ∀ i s R k, S i s R k ↔ Then (m i s) R k) : Only S m :=
  fun i s R => (h i s R _).trans (then_last ..)
/-- A function whose outcome differs in one place is wrong. -/
theorem notOnly {E σ ι α : Type} {S : ι → σ → Out E σ α → (α → σ → Prop) → Prop} {m m' : ι → XM E σ α} (h : Only S m) (i : ι) (s : σ) (hn : m' i s ≠ m i s) : ¬ Only S m' :=
  fun h' => hn ((h i s _).1 ((h' i s _).2 rfl))
/-- The same for a body that touches nothing outside. -/
def OnlyP {ι α : Type} (S : ι → α → Prop) (f : ι → α) : Prop := ∀ i r, S i r ↔ r = f i
theorem notOnlyP {ι α : Type} {S : ι → α → Prop} {f f' : ι → α} (h : OnlyP S f) (i : ι) (hn : f' i ≠ f i) : ¬ OnlyP S f' := fun h' => hn ((h i _).1 ((h' i _).2 rfl))

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse (by simp)
  | .error _, .ok _ => isFalse (by simp)

/-! ### A small outside for wrong functions -/

/-- The calls so far, and those that raise. -/
structure Sm where
  log : List (Nat × List Nat) := []
  fail : List Nat := []
  deriving DecidableEq
def op {α : Type} (c : Nat) (args : List Nat) (a : α) : M Sm Nat α := fun e =>
  if c ∈ e.fail then (.error (.user c), { e with log := e.log ++ [(c, args)] }) else (.ok a, { e with log := e.log ++ [(c, args)] })
def code : Option Nat → Nat | none => 99 | some n => n
def codeArg : Arg Nat → List Nat | .one n => [n] | .tup l => 100 :: l | .dict d => 200 :: d.flatMap fun x => x.2 :: x.1
/-- Objects are numbers: 0 to 4 stand for a kind, and 5 is no kind; 7 compares equal to everything, and the outcome of a comparison with 8 is the object 8, which is false. -/
def T : World Sm Nat where
  toKind u := match u with
    | 0 => op 1 [0] .posOnly | 1 => op 1 [1] .posKw | 2 => op 1 [2] .varPos | 3 => op 1 [3] .kwOnly | 4 => op 1 [4] .varKw
    | 5 => fun e => (.error (.py "ValueError" [120]), e)
    | _ => fun e => (.error (.py "TypeError" [121]), e)
  isValueError e := match e with | .py "ValueError" _ => true | _ => false
  repr u := op 2 [u] [60, 48 + u]
  reprArg a := op 3 (codeArg a) (60 :: codeArg a)
  typeName u := [84, 48 + u]
  eq a b := op 4 [code a, code b] (if a = some 8 ∨ b = some 8 then .obj 8 else .bool (a = b ∨ a = some 7 ∨ b = some 7))
  truth u := op 5 [u] (u ≠ 8)
  same a b := op 6 (codeArg a ++ codeArg b) (a = b)
  hash u := op 7 [u] (1000 + u)
  strHash s := s.sum
  emptyHash := 77
  tupHash l := l.foldl (fun h x => 31 * h + x) 1
  setHash l := l.sum
  fmtAnn q u := op 8 [q.toNat, u] [65, 48 + u]
end PyLean.CoreLibs.InspectMod
