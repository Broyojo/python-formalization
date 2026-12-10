import PyLean.ImportSys.MetaFix4

/-!
More of `importlib.metadata` (CPython 3.15.2): the module functions `distribution` and
`distributions` (`__init__.py:1067-1081`) and `_context.ExceptionTrap`'s `__init__` and
`__bool__` (`_context.py:44-70`). Each statement was run on 3.15.2.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-! ### `distribution`, `distributions` -/

/-- `distribution(distribution_name)`, `__init__.py:1067-1073`: `Distribution.from_name(name)` (the
module's class; the classmethod read without user code), i.e. `fromName` with that class. -/
def modDistribution (d : D S O) (distCls name : V O) : R S O (V O) := fromName d distCls name

/-- `distribution(name)` is `Distribution.from_name(name)` run: a false name (`''`, `None`) is
`ValueError('A distribution name is required.')` with nothing searched (1); the name's truth
raising propagates (2); a true name searches (`from_name`'s body, `fromNameBody`), a
`StopIteration` from it (no distribution found) becoming `PackageNotFoundError(name)` (3) and its
other exceptions propagating (4). `distributions(**kwargs)` is `Distribution.discover(**kwargs)`:
a `context` keyword goes to `discover`'s `context`, the rest to `Context(**rest)` (5); a true
context together with any other keyword is `ValueError('cannot accept context and kwargs')`
before `_discover_resolvers` is read (6); no keywords: `Context()` (7); keywords without a
context: `Context(**kwargs)`, then `_discover_resolvers()` and `iter()`, nothing else (8). Smoke on
3.15.2: `distribution('')` `ValueError A distribution name is required.`, `distribution('zzz-no')`
`PackageNotFoundError`, `distributions(context=Ctx(), name='x')` `ValueError cannot accept context
and kwargs`, `distributions(name='x')` an `itertools.chain`. -/
def DistFnRules : Prop :=
  (∀ (d : D S O) dc name (s s1 : S), d.truth name s = (s1, .ok false) →
    modDistribution d dc name s = (s1, .error (mkE "ValueError" "A distribution name is required."))) ∧
  (∀ (d : D S O) dc name (s s1 : S) e, d.truth name s = (s1, .error e) → modDistribution d dc name s = (s1, .error e)) ∧
  (∀ (d : D S O) dc name (s s1 s2 : S) e, d.truth name s = (s1, .ok true) → fromNameBody d dc name s1 = (s2, .error e) →
    e.isA "StopIteration" = true → modDistribution d dc name s = (s2, .error (mkPNF name))) ∧
  (∀ (d : D S O) dc name (s s1 s2 : S) r, d.truth name s = (s1, .ok true) → fromNameBody d dc name s1 = (s2, r) →
    (∀ e, r = .error e → e.isA "StopIteration" = false) → modDistribution d dc name s = (s2, r)) ∧
  (∀ (d : D S O) (M : MM S O) dc c kw, (∀ p ∈ kw, p.1 ≠ "context") →
    distributions d M dc (("context", c) :: kw) = discover d M dc c kw) ∧
  (∀ (d : D S O) (M : MM S O) dc c k v kw (s s1 : S), k ≠ "context" → (∀ p ∈ kw, p.1 ≠ "context") →
    d.truth c s = (s1, .ok true) →
    distributions d M dc (("context", c) :: (k, v) :: kw) s = (s1, .error (mkE "ValueError" "cannot accept context and kwargs"))) ∧
  (∀ (d : D S O) (M : MM S O) dc (s s1 s2 s3 : S) rs, d.truth .none s = (s1, .ok false) → d.truth .none s1 = (s2, .ok false) →
    callm d dc "_discover_resolvers" [] [] s2 = (s3, .ok rs) →
    distributions d M dc [] s = (do let it ← d.iter rs; pure ({ ctx := M.mkContext [], src := it } : Chain O)) s3) ∧
  (∀ (d : D S O) (M : MM S O) dc kw (s s1 s2 s3 : S) rs, kw ≠ [] → (∀ p ∈ kw, p.1 ≠ "context") →
    d.truth .none s = (s1, .ok false) → d.truth .none s1 = (s2, .ok false) →
    callm d dc "_discover_resolvers" [] [] s2 = (s3, .ok rs) →
    distributions d M dc kw s = (do let it ← d.iter rs; pure ({ ctx := M.mkContext kw, src := it } : Chain O)) s3)

theorem mr_lookup_ctx (kw : List (String × V O)) (h : ∀ p ∈ kw, p.1 ≠ "context") : kw.lookup "context" = none := by
  induction kw with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k, v⟩ := p
    have hk : k ≠ "context" := h (k, v) (by simp)
    have : ("context" == k) = false := by simp [beq_iff_eq]; exact fun e => hk e.symm
    simp [List.lookup, this, ih (fun q hq => h q (by simp [hq]))]

theorem mr_filter_ctx (kw : List (String × V O)) (h : ∀ p ∈ kw, p.1 ≠ "context") : kw.filter (·.1 != "context") = kw := by
  rw [List.filter_eq_self]
  intro p hp
  simp [h p hp]

theorem distFnRules_proven : DistFnRules (S := S) (O := O) := by
  refine ⟨fun d dc name s s1 h => by simp [modDistribution, fromName, h],
    fun d dc name s s1 e h => by simp [modDistribution, fromName, h],
    fun d dc name s s1 s2 e h h2 he => by simp [modDistribution, fromName, catchC, h, h2, he],
    fun d dc name s s1 s2 r h h2 hr => ?_,
    fun d M dc c kw hk => ?_,
    fun d M dc c k v kw s s1 hk hkw h => ?_,
    fun d M dc s s1 s2 s3 rs h h1 h2 => ?_,
    fun d M dc kw s s1 s2 s3 rs hne hkw h h1 h2 => ?_⟩
  · cases r with
    | error e => simp [modDistribution, fromName, catchC, h, h2, hr e rfl]
    | ok v => simp [modDistribution, fromName, catchC, h, h2]
  · simp [distributions, List.lookup, mr_filter_ctx kw hk]
  · have hkb : (k != "context") = true := by simp [hk]
    simp [distributions, List.lookup, mr_filter_ctx kw hkw, hkb, discover, h]
  · simp [distributions, List.lookup, discover, h, h1, h2]
  · have hl := mr_lookup_ctx kw hkw
    simp [distributions, hl, mr_filter_ctx kw hkw, discover, h, h1, h2, hne]

/-! ### `ExceptionTrap.__init__`, `__bool__` -/

/-- The signature of `ExceptionTrap.__init__(self, exceptions=(Exception,))` (`_context.py:44`). -/
def sigEtInit : Sig O := { qn := "ExceptionTrap.__init__", pos := [("self", none), ("exceptions", some (.tup [.cls "Exception"]))] }

/-- An `ExceptionTrap` instance: `self.exceptions`, and `exc_info` (the class attribute
`(None, None, None)`, `_context.py:42`, until `__exit__` stores the instance's own). -/
structure ET (O : Type) where
  exceptions : V O
  excInfo : List (V O)

/-- `ExceptionTrap(*args, **kw)`'s `__init__` (`_context.py:44-45`) on a new instance `self`: the
arguments bound (CPython's `TypeError`s for a surplus or repeated argument, nothing stored), then
`self.exceptions = exceptions` (a plain instance attribute: no user code); `exc_info` is still the
class default. -/
def etInit (self : V O) (args : List (V O)) (kw : List (String × V O)) : R S O (ET O) :=
  callBound sigEtInit (self :: args) kw (fun b =>
    match b.pos with
    | [_, ex] => pure { exceptions := ex, excInfo := [.none, .none, .none] }
    | _ => RE.raise fuelE)

/-- `ExceptionTrap.__init__` binds `exceptions` positionally or by keyword with the default
`(Exception,)` and keeps the class's `exc_info`: no argument (1), one positional (2), the keyword
(3); both is CPython's "got multiple values for argument 'exceptions'" `TypeError` (4); two
positional ones "takes from 1 to 2 positional arguments but 3 were given" (5). `__bool__` is the
truth of `exc_info[0]`: the default `(None, None, None)` is false with no user code (6); after
`__exit__` stored a matching `exc_info` (its type true), it is true when that type's truth is
true, the truth test (user code) run again (7); the truth raising propagates (8); an empty
`exc_info` is `IndexError` (9). Wrong-function test: an `__init__` ignoring the keyword fails 3; a
`__bool__` returning `exc_info is not default` fails 7/8 (a type whose truth raises); one reading
`exc_info[1]` (`value`) fails 7 when the type is true and the value false. Smoke on 3.15.2:
`ExceptionTrap().exceptions == (Exception,)`, `ExceptionTrap(exceptions=1).exceptions == 1`,
`ExceptionTrap(1, exceptions=2)` `TypeError ExceptionTrap.__init__() got multiple values for
argument 'exceptions'`, `ExceptionTrap(1, 2)` `TypeError ExceptionTrap.__init__() takes from 1 to
2 positional arguments but 3 were given`; `bool(ExceptionTrap())` is `False`, after `with t: raise
ValueError` `True`; `t.exc_info = (B(),)` with `B.__bool__` raising `KeyError` propagates it;
`t.exc_info = ()` gives `IndexError`. -/
def EtStateRules : Prop :=
  (∀ (self : V O) (s : S), etInit self [] [] s = (s, .ok { exceptions := .tup [.cls "Exception"], excInfo := [.none, .none, .none] })) ∧
  (∀ (self x : V O) (s : S), etInit self [x] [] s = (s, .ok { exceptions := x, excInfo := [.none, .none, .none] })) ∧
  (∀ (self x : V O) (s : S), etInit self [] [("exceptions", x)] s = (s, .ok { exceptions := x, excInfo := [.none, .none, .none] })) ∧
  (∀ (self x y : V O) (s : S), etInit self [x] [("exceptions", y)] s =
    (s, .error (multipleE "ExceptionTrap.__init__" "exceptions"))) ∧
  (∀ (self x y : V O) (s : S), etInit self [x, y] [] s = (s, .error (tooManyE (sigEtInit (O := O)) 3 0))) ∧
  (∀ (d : D S O) (s : S), d.truth .none s = (s, .ok false) →
    etBool d ([.none, .none, .none]) s = (s, .ok false)) ∧
  (∀ (d : D S O) issub ex ty rest cur (s s1 s2 s3 : S), d.truth ty s = (s1, .ok true) → issub ty ex s1 = (s2, .ok true) →
    etExit d issub ex (ty :: rest) cur s = (s2, .ok (.bool true, ty :: rest)) ∧
    (d.truth ty s2 = (s3, .ok true) → etBool d (ty :: rest) s2 = (s3, .ok true))) ∧
  (∀ (d : D S O) ty rest (s s1 : S) e, d.truth ty s = (s1, .error e) →
    etBool d (ty :: rest) s = (s1, .error e)) ∧
  (∀ (d : D S O) (s : S), etBool d ([]) s = (s, .error (mkE "IndexError" "tuple index out of range")))

theorem etStateRules_proven : EtStateRules (S := S) (O := O) := by
  refine ⟨fun self s => ?_, fun self x s => ?_, fun self x s => ?_, fun self x y s => ?_, fun self x y s => ?_,
    fun d s h => by simp [etBool, etField, h],
    fun d issub ex ty rest cur s s1 s2 s3 h h2 => ⟨by simp [etExit, h, h2], fun h3 => by simp [etBool, etField, h3]⟩,
    fun d ty rest s s1 e h => by simp [etBool, etField, h],
    fun d s => by simp [etBool, etField]⟩
  all_goals simp [etInit, callBound, bindArgs, sigEtInit, kwLoop, posOf]

end PyLean.ImportSys.Meta
