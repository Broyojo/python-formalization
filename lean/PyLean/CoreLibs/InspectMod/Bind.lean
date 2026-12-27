import PyLean.CoreLibs.Cli.Steps

/-!
Lib/inspect.py, CPython 3.15.2: `Signature._bind` and `BoundArguments`.

A value of a caller is an object of any type `U`; binding never looks into one. `none` for a default or an annotation is the marker `inspect._empty`.
The parameters of a signature are `Parameter` objects, in the order of `signature.parameters`.
-/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-- `sep.join(l)`. -/
def join (sep : PStr) : List PStr → PStr
  | [] => []
  | [x] => x
  | x :: l => x ++ sep ++ join sep l
/-- `repr` of a str. -/
def repr (s : PStr) : PStr := UnicodeObj.unicodeRepr s

/-- `_ParameterKind`, :2640-2661. -/
inductive Kind where
  | posOnly | posKw | varPos | kwOnly | varKw
  deriving DecidableEq, Repr, Inhabited
/-- The value of the member. -/
def Kind.num : Kind → Nat
  | .posOnly => 0 | .posKw => 1 | .varPos => 2 | .kwOnly => 3 | .varKw => 4
/-- `description`. -/
def Kind.desc : Kind → PStr
  | .posOnly => cs "positional-only" | .posKw => cs "positional or keyword" | .varPos => cs "variadic positional"
  | .kwOnly => cs "keyword-only" | .varKw => cs "variadic keyword"

/-- A finished `Parameter`; `id` is its identity. -/
structure Param (U : Type) where
  id : Nat := 0
  name : PStr
  kind : Kind := .posKw
  dflt : Option U := none
  ann : Option U := none
  deriving DecidableEq, Repr, Inhabited

/-- A value in `BoundArguments.arguments`: that of a plain parameter, the tuple of `*args`, the dict of `**kwargs`. -/
inductive Arg (U : Type) where
  | one (u : U) | tup (l : List U) | dict (d : List (PStr × U))
  deriving DecidableEq, Repr, Inhabited

/-- `d[k] = v`: a new key goes to the end. -/
def put {A : Type} (k : PStr) (v : A) : List (PStr × A) → List (PStr × A)
  | [] => [(k, v)]
  | (k', v') :: l => if k' = k then (k', v) :: l else (k', v') :: put k v l
/-- `k in d`. -/
def has {A : Type} (k : PStr) (d : List (PStr × A)) : Bool := (d.lookup k).isSome
/-- `d.pop(k)`: what is left. -/
def del {A : Type} (k : PStr) (d : List (PStr × A)) : List (PStr × A) := d.filter fun x => x.1 ≠ k

section
variable {U : Type}

abbrev Args (U : Type) := List (PStr × Arg U)

def tooMany : PStr := cs "too many positional arguments"

/-- The first loop, :3121-3192: the arguments so far, the parameters left, with the one of `parameters_ex` in front, and `pos_only_param_in_kwargs`. The texts are those of
the TypeError. -/
def phase1 (part : Bool) (kw : List (PStr × U)) : List (Param U) → List U → Args U → List PStr → Except PStr (Args U × List (Param U) × List PStr)
  | [], [], ar, po => .ok (ar, [], po)
  | [], _ :: _, _, _ => .error tooMany
  | p :: ps, [], ar, po =>
    if p.kind = .varPos then .ok (ar, ps, po)
    else if has p.name kw then
      if p.kind = .posOnly then
        if p.dflt = none then .error (cs "missing a required positional-only argument: " ++ repr p.name)
        else phase1 part kw ps [] ar (po ++ [p.name])
      else .ok (ar, p :: ps, po)
    else if p.kind = .varKw ∨ p.dflt ≠ none then .ok (ar, p :: ps, po)
    else if part then .ok (ar, p :: ps, po)
    else .error (cs "missing a required" ++ (if p.kind = .kwOnly then cs " keyword-only" else []) ++ cs " argument: " ++ repr p.name)
  | p :: ps, a :: as, ar, po =>
    if p.kind = .varKw ∨ p.kind = .kwOnly then .error tooMany
    else if p.kind = .varPos then .ok (put p.name (.tup (a :: as)) ar, ps, po)
    else if has p.name kw ∧ p.kind ≠ .posOnly then .error (cs "multiple values for argument " ++ repr p.name)
    else phase1 part kw ps as (put p.name (.one a) ar) po

/-- The second loop, :3196-3227: the keywords left, the arguments, and the name of the `**kwargs` parameter. -/
def phase2 (part : Bool) : List (Param U) → List (PStr × U) → Args U → Option PStr → Except PStr (List (PStr × U) × Args U × Option PStr)
  | [], kw, ar, k => .ok (kw, ar, k)
  | p :: ps, kw, ar, k =>
    if p.kind = .varKw then phase2 part ps kw ar (some p.name)
    else if p.kind = .varPos then phase2 part ps kw ar k
    else match kw.lookup p.name with
      | some v => phase2 part ps (del p.name kw) (put p.name (.one v) ar) k
      | none =>
        if part = false ∧ p.dflt = none then .error (cs "missing a required argument: " ++ repr p.name)
        else phase2 part ps kw ar k

/-- What is left of the keywords, :3229-3247. -/
def finish (kw : List (PStr × U)) (ar : Args U) (k : Option PStr) (po : List PStr) : Except PStr (Args U) :=
  match kw with
  | [] => .ok ar
  | (n, _) :: _ => match k with
    | some k => .ok (put k (.dict kw) ar)
    | none =>
      if po ≠ [] then .error (cs "got some positional-only arguments passed as keyword arguments: " ++ repr (join (cs ", ") po))
      else .error (cs "got an unexpected keyword argument " ++ repr n)

/-- `_bind`, :3109-3249: the `arguments` of the `BoundArguments`, or the text of the TypeError. `bind` and `bind_partial` differ in `part`. -/
def bind (part : Bool) (ps : List (Param U)) (args : List U) (kw : List (PStr × U)) : Except PStr (Args U) :=
  match phase1 part kw ps args [] [] with
  | .error e => .error e
  | .ok (ar, rest, po) => match phase2 part rest kw ar none with
    | .error e => .error e
    | .ok (kw, ar, k) => finish kw ar k po

/-! ### `BoundArguments`, for `arguments` that `_bind` or `apply_defaults` made -/

/-- `args`, :2861-2881, where the entry of `*args` is a tuple. -/
def argsOf (ar : Args U) : List (Param U) → List U
  | [] => []
  | p :: ps =>
    if p.kind = .varKw ∨ p.kind = .kwOnly then []
    else match ar.lookup p.name with
      | none => []
      | some (.tup l) => l ++ argsOf ar ps
      | some (.one u) => u :: argsOf ar ps
      | some (.dict _) => argsOf ar ps
/-- `kwargs.update(d)`. -/
def update (d kw : List (PStr × U)) : List (PStr × U) := d.foldl (fun kw x => put x.1 x.2 kw) kw
/-- `kwargs`, :2884-2911, where no tuple of `*args` comes after a gap; `kwargsAll` in Kwargs.lean has that too. -/
def kwargsOf (ar : Args U) : List (Param U) → Bool → List (PStr × U) → List (PStr × U)
  | [], _, kw => kw
  | p :: ps, started, kw =>
    if started = false ∧ p.kind ≠ .varKw ∧ p.kind ≠ .kwOnly then kwargsOf ar ps (!has p.name ar) kw
    else match ar.lookup p.name with
      | some (.dict d) => kwargsOf ar ps true (update d kw)
      | some (.one u) => kwargsOf ar ps true (put p.name u kw)
      | _ => kwargsOf ar ps true kw
/-- `apply_defaults`, :2913-2939. -/
def withDefaults (ar : Args U) (ps : List (Param U)) : Args U :=
  ps.filterMap fun p => match ar.lookup p.name with
    | some a => some (p.name, a)
    | none => match p.dflt with
      | some d => some (p.name, .one d)
      | none => match p.kind with
        | .varPos => some (p.name, .tup [])
        | .varKw => some (p.name, .dict [])
        | _ => none

/-! ### A call of a function: Doc/reference/expressions.rst, Calls -/

/-- What a parameter gets: a value from the call, its default, or, only for a partial call, nothing yet. -/
inductive Slot (U : Type) where
  | given (a : Arg U) | dflt (a : Arg U) | open_
  deriving DecidableEq, Repr
/-- The names that a keyword of a call reaches. -/
def reach (ps : List (Param U)) : List PStr := (ps.filter fun p => p.kind = .posKw ∨ p.kind = .kwOnly).map (·.name)
/-- The keywords that reach no parameter. -/
def extra (ps : List (Param U)) (kw : List (PStr × U)) : List (PStr × U) := kw.filter fun x => x.1 ∉ reach ps
/-- Without a value: the default, else it is missing. -/
def unfilled (part : Bool) (p : Param U) : Option (Slot U) := match p.dflt with
  | some d => some (.dflt (.one d))
  | none => if part then some .open_ else none
/-- Its keyword, else its default. -/
def byKw (part : Bool) (kw : List (PStr × U)) (p : Param U) : Option (Slot U) := match kw.lookup p.name with
  | some v => some (.given (.one v))
  | none => unfilled part p
/-- The slots, from left to right: a positional parameter takes the next positional argument, and then no keyword may name it; else its keyword, if one may name it; else its default.
`*args` takes the positional arguments left, `**kwargs` the keywords left. Arguments that stay over are an error. -/
def slots (part : Bool) (kw ex : List (PStr × U)) : List (Param U) → List U → Option (List (PStr × Slot U))
  | [], [] => some []
  | [], _ :: _ => none
  | p :: ps, as => match p.kind, as with
    | .varPos, as => (slots part kw ex ps []).map ((p.name, if as.isEmpty then Slot.dflt (.tup []) else Slot.given (.tup as)) :: ·)
    | .varKw, [] => (slots part kw ex ps []).map ((p.name, if ex.isEmpty then Slot.dflt (.dict []) else Slot.given (.dict ex)) :: ·)
    | .varKw, _ :: _ => none
    | .kwOnly, _ :: _ => none
    | .kwOnly, [] => (byKw part kw p).bind fun s => (slots part kw ex ps []).map ((p.name, s) :: ·)
    | .posKw, [] => (byKw part kw p).bind fun s => (slots part kw ex ps []).map ((p.name, s) :: ·)
    | .posKw, a :: as => if has p.name kw then none else (slots part kw ex ps as).map ((p.name, .given (.one a)) :: ·)
    | .posOnly, [] => (unfilled part p).bind fun s => (slots part kw ex ps []).map ((p.name, s) :: ·)
    | .posOnly, a :: as => (slots part kw ex ps as).map ((p.name, .given (.one a)) :: ·)
/-- The outcome of a call `f(*args, **kw)` before the body of `f` runs; none is a TypeError. -/
def call (part : Bool) (ps : List (Param U)) (args : List U) (kw : List (PStr × U)) : Option (List (PStr × Slot U)) :=
  if extra ps kw ≠ [] ∧ (ps.all fun p => p.kind ≠ .varKw) then none else slots part kw (extra ps kw) ps args
/-- The parameters that the call itself gave a value. -/
def given : List (PStr × Slot U) → Args U
  | [] => []
  | (n, .given a) :: l => (n, a) :: given l
  | (_, .dflt _) :: l => given l
  | (_, .open_) :: l => given l
/-- The values of the parameters when the body begins. -/
def values : List (PStr × Slot U) → Args U
  | [] => []
  | (n, .given a) :: l => (n, a) :: values l
  | (n, .dflt a) :: l => (n, a) :: values l
  | (_, .open_) :: l => values l

/-- What the constructor of a signature ensures, :3009-3046, and the syntax of `def`: the kinds in order, at most one of each variadic kind, no name twice, no default for these. -/
structure Valid (ps : List (Param U)) : Prop where
  sorted : ps.Pairwise fun p q => p.kind.num ≤ q.kind.num ∧ (p.kind = q.kind → p.kind ≠ .varPos ∧ p.kind ≠ .varKw)
  names : (ps.map (·.name)).Nodup
  plain : ∀ p ∈ ps, p.kind = .varPos ∨ p.kind = .varKw → p.dflt = none
end
end PyLean.CoreLibs.InspectMod
