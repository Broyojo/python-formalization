import PyLean.CoreLibs.InspectMod.CallArgs

/-! Lib/inspect.py, CPython 3.15.2: signatures from other things: `_signature_from_function`, `getfullargspec`, `_signature_bound_method`, `_signature_get_partial`. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

section
variable {ω U : Type}

/-! ### `_signature_from_function`, :2323-2417 -/

/-- `Parameter(name, kind=k, default=d, annotation=a)` for a str and a member, as a finished object. -/
def newP (k : Kind) (n : PStr) (d a : Option U) : Except (Exc U) (Param U) :=
  if d ≠ none ∧ (k = .varPos ∨ k = .varKw) then .error (.py "ValueError" (k.desc ++ cs " parameters cannot have default values"))
  else match checkName k n with
    | .ok (k, n) => .ok { name := n, kind := k, dflt := d, ann := a }
    | .error e => .error e
theorem newP_eq (W : World ω U) (k : Kind) (n : PStr) (d a : Option U) (s : ω) : pNew W (.str n, .mem k, d, a) s = ((newP k n d a).map Param.slots, s) := by
  unfold pNew pInit newP
  simp only [bind_run, getKind, out, pure_run, upd]
  by_cases h : d ≠ none ∧ (k = .varPos ∨ k = .varKw)
  · simp only [if_pos h]; rfl
  · simp only [if_neg h, bind_run, upd]
    cases (checkName k n : Except (Exc U) _) with
    | ok x => obtain ⟨k, n⟩ := x; rfl
    | error e => simp only [bind_run, upd, raise_run]; rfl
/-- What is read of a function: its code, the number of positional-only parameters, `__defaults__` and `__kwdefaults__` (empty for None), and `get_annotations(func)`. -/
structure Fun (U : Type) where
  code : Code
  nposonly : Nat
  defaults : List U
  kwdefaults : List (PStr × U)
  anns : List (PStr × U)
def seqE {A B : Type} (f : A → Except (Exc U) B) : List A → Except (Exc U) (List B)
  | [] => .ok []
  | a :: l => match f a with
    | .error e => .error e
    | .ok b => match seqE f l with
      | .error e => .error e
      | .ok r => .ok (b :: r)
/-- The loops over positional names with `posonly_left`, :2363-2383: the names, each with its default. -/
def posLoop (anns : List (PStr × U)) : List (PStr × Option U) → Nat → List (Kind × PStr × Option U × Option U)
  | [], _ => []
  | (n, d) :: l, left => (if left ≠ 0 then Kind.posOnly else Kind.posKw, n, d, anns.lookup n) :: posLoop anns l (if left ≠ 0 then left - 1 else left)
/-- Where `positional[:non_default_count]` ends in a tuple of `l` names, for `n` positional parameters and `d` defaults: with more defaults than parameters the count is negative and is taken from the end. -/
def cutAt (n d l : Nat) : Nat := if d ≤ n then n - d else l - (d - n)
/-- The arguments of all the calls of `Parameter`, in order. A name of the code that is not there is an IndexError. -/
def plan (g : Fun U) : Except (Exc U) (List (Kind × PStr × Option U × Option U)) :=
  let c := g.code
  let positional := c.names.take c.nargs
  let k := cutAt c.nargs g.defaults.length positional.length
  let pos := posLoop g.anns ((positional.take k).map (fun n => (n, none)) ++ ((positional.drop k).zip g.defaults).map fun x => (x.1, some x.2)) g.nposonly
  let kwo := ((c.names.drop c.nargs).take c.nkw).map fun n => (Kind.kwOnly, n, g.kwdefaults.lookup n, g.anns.lookup n)
  let i := c.nargs + c.nkw
  match (if c.varargs then (index c.names i).map some else .ok none), (if c.varkw then (index c.names (if c.varargs then i + 1 else i)).map some else .ok none) with
  | .ok va, .ok vk => .ok (pos ++ (va.map fun n => (Kind.varPos, n, none, g.anns.lookup n)).toList ++ kwo ++ (vk.map fun n => (Kind.varKw, n, none, g.anns.lookup n)).toList)
  | .error e, _ => .error e
  | _, .error e => .error e
/-- `_signature_from_function` after the test for a function, without `__text_signature__`; `duck` is whether the parameters are checked. -/
def fromFunction (g : Fun U) (duck : Bool) : Except (Exc U) (Sig U) :=
  match plan g with
  | .error e => .error e
  | .ok l => match seqE (fun x => newP x.1 x.2.1 x.2.2.1 x.2.2.2) l with
    | .error e => .error e
    | .ok ps => match (sInit (some ⟨ps, none⟩, g.anns.lookup (cs "return"), duck) {} : Out (Exc U) (SigS U) Unit) with
      | (.ok _, ⟨some ps, some r⟩) => .ok ⟨ps, r⟩
      | (.error e, _) => .error e
      | _ => .error (.py "modelFuel" [])

/-- The function that `def f(<ps>) -> ret` makes, with the local variables `rest`. -/
def funOf (ps : List (Param U)) (ret : Option U) (rest : List PStr) : Fun U :=
  let of (k : Kind) := ps.filter fun p => p.kind = k
  let pos := of .posOnly ++ of .posKw
  { code := ⟨(pos ++ of .kwOnly ++ of .varPos ++ of .varKw).map (·.name) ++ rest, pos.length, (of .kwOnly).length, !(of .varPos).isEmpty, !(of .varKw).isEmpty⟩
    nposonly := (of .posOnly).length
    defaults := pos.filterMap (·.dflt)
    kwdefaults := (of .kwOnly).filterMap fun p => p.dflt.map fun d => (p.name, d)
    anns := (ps.filterMap fun p => p.ann.map fun a => (p.name, a)) ++ (ret.map fun r => (cs "return", r)).toList }
/-- The names are identifiers and no keywords. -/
def Named_ (ps : List (Param U)) : Prop := ∀ p ∈ ps, isIdent p.name = true ∧ isKeyword p.name = false
/-- After a positional parameter with a default comes none without. -/
def Tail (ps : List (Param U)) : Prop := ps.Pairwise fun p q => plain p → plain q → p.dflt ≠ none → q.dflt ≠ none

/-! ### `getfullargspec`, :1300-1358 -/

structure Full (U : Type) where
  args : List PStr
  varargs : Option PStr
  varkw : Option PStr
  defaults : List U
  kwonly : List PStr
  kwdefaults : List (PStr × U)
  anns : List (PStr × U)
  deriving DecidableEq
structure FAcc (U : Type) where
  posonly : List PStr := []
  args : List PStr := []
  varargs : Option PStr := none
  varkw : Option PStr := none
  defaults : List U := []
  kwonly : List PStr := []
  kwdefaults : List (PStr × U) := []
  anns : List (PStr × U)
def fullStep (a : FAcc U) (p : Param U) : FAcc U :=
  let a := match p.kind with
    | .posOnly => { a with posonly := a.posonly ++ [p.name], defaults := a.defaults ++ p.dflt.toList }
    | .posKw => { a with args := a.args ++ [p.name], defaults := a.defaults ++ p.dflt.toList }
    | .varPos => { a with varargs := some p.name }
    | .kwOnly => { a with kwonly := a.kwonly ++ [p.name], kwdefaults := match p.dflt with | some d => put p.name d a.kwdefaults | none => a.kwdefaults }
    | .varKw => { a with varkw := some p.name }
  match p.ann with | some x => { a with anns := put p.name x a.anns } | none => a
/-- The fields for a signature; empty defaults stand for None. -/
def fullOf (s : Sig U) : Full U :=
  let a := s.params.foldl fullStep { anns := (s.ret.map fun r => (cs "return", r)).toList }
  ⟨a.posonly ++ a.args, a.varargs, a.varkw, a.defaults, a.kwonly, a.kwdefaults, a.anns⟩
/-- `getfullargspec`: `sig` is `_signature_from_callable(func, ...)`; every `Exception` of it becomes a TypeError. -/
def fullArgSpec (isException : Exc U → Bool) (sig : M ω U (Sig U)) : M ω U (Full U) := do
  let s ← tryX sig fun e => if isException e then some (err "TypeError" (cs "unsupported callable")) else none
  pure (fullOf s)

/-! ### `_signature_bound_method`, :2047-2070 -/

/-- `sig.replace(parameters=ps)`. -/
def withParams (s : Sig U) (ps : List (Param U)) : Except (Exc U) (Sig U) := (build none ps .posOnly false [] []).map fun ps => ⟨ps, s.ret⟩
def boundMethod (s : Sig U) : Except (Exc U) (Sig U) := match s.params with
  | [] => .error (.py "ValueError" (cs "invalid method signature"))
  | p :: ps =>
    if p.kind = .varKw ∨ p.kind = .kwOnly then .error (.py "ValueError" (cs "invalid method signature"))
    else if p.kind = .posKw ∨ p.kind = .posOnly then withParams s ps
    else if p.kind ≠ .varPos then .error (.py "ValueError" (cs "invalid argument type"))
    else withParams s (p :: ps)

/-! ### `_signature_get_partial`, :1956-2044 -/

variable [DecidableEq U]
abbrev PD (U : Type) := List (PStr × Param U)
def moveEnd (n : PStr) (d : PD U) : PD U := match d.lookup n with | some p => del n d ++ [(n, p)] | none => d
/-- `if transform_to_kwonly:`, :2032-2042. -/
def moved (t : Bool) (p : Param U) (d : PD U) : Except (Exc U) (PD U) :=
  if t = false then .ok d
  else match p.kind with
    | .posOnly => .error (.py "AssertionError" [])
    | .posKw => .ok (moveEnd p.name (match d.lookup p.name with | some q => put p.name { q with kind := .kwOnly, id := 0 } d | none => d))
    | .kwOnly | .varKw => .ok (moveEnd p.name d)
    | .varPos => .ok (del p.name d)
def one? : Arg U → Option U | .one v => some v | _ => none
/-- The loop, :1978-2042; `ph` is `functools.Placeholder`, `kw` the keywords of the partial, and `t` is `transform_to_kwonly`. -/
def partialLoop (ph : U) (kw : List (PStr × U)) (ar : Args U) : List (Param U) → PD U → Bool → Except (Exc U) (PD U)
  | [], d, _ => .ok d
  | p :: ps, d, t =>
    let on (d : PD U) (t : Bool) : Except (Exc U) (PD U) := match moved t p d with | .error e => .error e | .ok d => partialLoop ph kw ar ps d t
    match ar.lookup p.name with
    | none => on d t
    | some v => match p.kind with
      | .posOnly => partialLoop ph kw ar ps (if v = .one ph then put p.name { p with dflt := none, id := 0 } d else del p.name d) t
      | .posKw =>
        if has p.name kw then on (put p.name { p with dflt := one? v, id := 0 } d) true
        else partialLoop ph kw ar ps (if v = .one ph then put p.name { p with kind := .posOnly, dflt := none, id := 0 } d else del p.name d) t
      | .kwOnly => on (put p.name { p with dflt := one? v, id := 0 } d) t
      | _ => on d t
/-- `text` is the repr of the partial object, for the error. -/
def getPartial (ph : U) (text : PStr) (s : Sig U) (args : List U) (kw : List (PStr × U)) (extra : List U) : Except (Exc U) (Sig U) :=
  match bind true s.params (extra ++ args) kw with
  | .error _ => .error (.py "ValueError" (cs "partial object " ++ text ++ cs " has incorrect arguments"))
  | .ok ar => match partialLoop ph kw ar s.params (s.params.map fun p => (p.name, p)) false with
    | .error e => .error e
    | .ok d => withParams s (d.map (·.2))
end
end PyLean.CoreLibs.InspectMod
