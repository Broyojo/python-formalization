import PyLean.CoreLibs.TypingMod.Hints

/-! Lib/typing.py, CPython 3.15.2: `TypedDict`, :3154-3407. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env)

/-- `_get_typeddict_qualifiers`, :3154-3173; the number bounds the nesting. -/
def unpackOne (l : List Ob) : R Ob := match l with
  | [a] => .ok a
  | [] => .error ("ValueError", cs "not enough values to unpack (expected 1, got 0)")
  | l => .error ("ValueError", cs "too many values to unpack (expected 1, got " ++ cs (toString l.length) ++ cs ")")
/-- The qualifiers that are yielded, and the exception of `(annotation_type,) = get_args(annotation_type)` that ends the generator. -/
abbrev Qs := List String × Option Er
def qualsF : Nat → Ob → Qs
  | 0, _ => ([], none)
  | n + 1, t =>
    let next (s : String) : Qs := match unpackOne (getArgs t) with
      | .ok a => let r := qualsF n a; (s :: r.1, r.2)
      | .error e => ([s], some e)
    match getOrigin E t with
    | .form "Annotated" => match getArgs t with
      | a :: _ => qualsF n a
      | [] => ([], none)
    | .form "Required" => next "Required"
    | .form "NotRequired" => next "NotRequired"
    | .form "ReadOnly" => next "ReadOnly"
    | _ => ([], none)
def qualsR (t : Ob) : Qs := qualsF E (depth t) t
def quals (t : Ob) : List String := (qualsR E t).1
/-- The four sets of keys, each as the question whether a name is in it. -/
structure K4 where
  req : PStr → Bool := fun _ => false
  opt : PStr → Bool := fun _ => false
  ro : PStr → Bool := fun _ => false
  mu : PStr → Bool := fun _ => false
/-- An `__annotate__` function by its outcome for each format. -/
abbrev Annot := Nat → R Ns
/-- The annotations of the class body: `__annotations__` with their texts, a function, or none. -/
inductive Own where
  | dict (l : Ns) (texts : R Ns)
  | fn (f : Annot)
  | none
/-- `own_annotations`, :3208-3217: the dict; what the function gives for FORWARDREF; no names. -/
def Own.now : Own → R Ns
  | .dict l _ => .ok l
  | .fn f => f 3
  | .none => .ok []
/-- A base: its metaclass is that of TypedDict; it is Generic; it is a subclass of Generic; the object; the sets in its `__dict__`, or empty ones; its `__annotate__`, unless that is None, called by `call_annotate_function(..., owner=base)`. -/
structure TB where
  isTD : Bool
  isG : Bool
  gen : Bool
  id : Ob
  keys : K4
  annotate : Option Annot := none
/-- One turn of the loop over the bases, :3225-3235. -/
def baseStep (s : K4) (b : TB) : K4 where
  req k := (s.req k || b.keys.req k) && !b.keys.opt k
  opt k := (s.opt k && !b.keys.req k) || b.keys.opt k
  ro k := s.ro k || b.keys.ro k
  mu k := s.mu k || b.keys.mu k
def add (f : PStr → Bool) (a : PStr) : PStr → Bool := fun k => k = a || f k
def drop (f : PStr → Bool) (a : PStr) : PStr → Bool := fun k => !decide (k = a) && f k
def isReq (total : R Bool) (t : Ob) : Bool := if "Required" ∈ quals E t then true else if "NotRequired" ∈ quals E t then false else total = .ok true
/-- What `set(_get_typeddict_qualifiers(...))` raises, or `if is_required` where `is_required` is `total`, :3238-3246. -/
def keyErr (total : R Bool) (t : Ob) : Option Er := match (qualsR E t).2, total with
  | some e, _ => some e
  | none, .error e => if "Required" ∈ quals E t ∨ "NotRequired" ∈ quals E t then none else some e
  | none, .ok _ => none
/-- One turn of the loop over the own annotations, :3237-3262. -/
def ownStep (total : R Bool) (s : K4) (p : PStr × Ob) : R K4 :=
  match keyErr E total p.2 with
  | some e => .error e
  | none =>
  let s := if isReq E total p.2 then { s with req := add s.req p.1, opt := drop s.opt p.1 } else { s with opt := add s.opt p.1, req := drop s.req p.1 }
  if "ReadOnly" ∈ quals E p.2 then
    if s.mu p.1 then tErr (cs "Cannot override mutable key " ++ E.sRep p.1 ++ cs " with read-only key")
    else .ok { s with ro := add s.ro p.1 }
  else .ok { s with mu := add s.mu p.1, ro := drop s.ro p.1 }
/-- The arguments: the bases; `closed` and its repr; `extra_items`, none for NoExtraItems; `total` and its truth; `__orig_bases__` of the class body, if it is there; the outcome of `type.__new__`; the annotations of the class body; the module and the new class as an owner. -/
structure TDin where
  bases : List TB
  closed : Ob
  closedRep : R PStr
  extra : Option Ob
  total : Ob
  totalB : R Bool
  orig : Option Ob
  made : R Unit
  own : Own
  module : Option PStr
  owner : Option Nat
abbrev dictT : Ob := .cls 10
/-- The new class: `__bases__`; `__orig_bases__`; the four sets; `own_checked_annotations`; `__total__`, `__closed__`, and `__extra_items__`, none for NoExtraItems; `__annotate__`, if it is assigned. -/
structure TD where
  bases : List Ob
  orig : Ob
  keys : K4
  checked : Ns
  total : Ob
  closed : Ob
  extra : Option Ob
  annotate : Option Annot
def tdMsg : PStr := cs "TypedDict('Name', {f0: t0, f1: t1, ...}); each t must be a type"
def checkAll (module : Option PStr) (owner : Option Nat) (l : Ns) : R Ns := l.mapM fun p => do pure (p.1, ← typeCheck E p.2 { msg := tdMsg, module := module, owner := owner })
/-- What the `__annotate__` that it makes reads, :3269-3295, for one format: the annotations of each base but Generic that has an `__annotate__`; what the own function gives, if there is one; the own annotations as texts; those of `own_checked_annotations`. -/
structure TA where
  bases : List (R Ns)
  own : Option (R Ns)
  texts : R Ns
  checked : Ns
  module : Option PStr
def ownAnnos (i : TA) (fmt : Nat) : R Ns := match i.own with
  | some r => do let l ← r; if fmt ≠ 4 then checkAll E i.module none l else pure l
  | none => if fmt = 4 then i.texts else if fmt = 3 ∨ fmt = 1 then .ok i.checked else .error ("NotImplementedError", cs (toString fmt))
def tdAnnotate (i : TA) (fmt : Nat) : R Ns := do
  let l ← i.bases.mapM id
  let o ← ownAnnos E i fmt
  pure (upd (l.foldl upd []) o)
/-- What the `__annotate__` of the class for the arguments `i`, with the checked annotations `l`, reads for one format: the `__annotate__` of each base that is not Generic and has one; the function of the class body; the texts of the annotations of the class body; `l`; the module of the class. -/
def taOf (i : TDin) (l : Ns) (fmt : Nat) : TA where
  bases := i.bases.filterMap fun b => if b.isG then none else b.annotate.map (· fmt)
  own := match i.own with | .fn f => some (f fmt) | _ => none
  texts := match i.own with | .dict _ t => t | _ => .ok []
  checked := l
  module := i.module
/-- `_TypedDictMeta.__new__`, :3177-3305. -/
def typedDict (i : TDin) : R TD :=
  if i.bases.any fun b => !b.isTD && !b.isG then tErr (cs "cannot inherit from both a TypedDict type and a non-TypedDict base class")
  else if i.closed ≠ .none ∧ i.extra ≠ none then (do let c ← i.closedRep; tErr (cs "Cannot combine closed=" ++ c ++ cs " and extra_items"))
  else do
    let _ ← i.made
    let own ← i.own.now
    let l ← checkAll E i.module i.owner own
    let k ← l.foldlM (ownStep E i.totalB) (i.bases.foldl baseStep {})
    pure ⟨if i.bases.any (·.gen) then [generic, dictT] else [dictT], i.orig.getD (.tup (i.bases.map (·.id))), k, l, i.total, i.closed, i.extra, some fun fmt => tdAnnotate E (taOf i l fmt) fmt⟩
/-- `_TypedDictMeta.__subclasscheck__`, :3309-3311. -/
def tdSub (_cls _other : Ob) : R Bool := tErr (cs "TypedDict does not support instance and class checks")
/-- `TypedDict(typename, fields, total=, closed=, extra_items=)`, :3316-3407: `fields` is what `dict(fields)` gives; `γ` is the type of the name and the three options; `new` is `_TypedDictMeta(...)` for the bases, `__annotations__`, `__module__` if there is one. The second result is `__orig_bases__`. -/
def typedDictCall {α γ : Type} (td : Ob) (new : γ → List Ob → Ns → Option PStr → R α) (opts : γ) (fields : R Ns) (caller : R (Option PStr)) : R (α × List Ob) := do
  let f ← fields
  let m ← caller
  let c ← new opts [] f m
  pure (c, [td])
end PyLean.CoreLibs.TypingMod
