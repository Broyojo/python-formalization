import PyLean.ImportSys.Spec

/-!
Properties of `ModuleSpec`, the module reprs and `BuiltinImporter` (`ImportSys/Spec.lean`),
for every object type and every behaviour of `repr`, `format`, `bool` and `getattr` on it.
-/

namespace PyLean.ImportSys.Spec

open PyLean.ImportSys

/-- `ModuleSpec(name, loader, origin=o, loader_state=ls, is_package=p)` (of class `cls`),
`Lib/importlib/_bootstrap.py:583-643`, as its docstring describes it: an exception of `bool(p)`
propagates; otherwise the spec is a package iff `bool(p)`, `has_location` is `False`, `parent`
is the name itself for a package and `name.rpartition('.')[0]` otherwise (for a non-`str` name whatever that expression gives, an exception included:
`AttributeError` without an `rpartition` method, `TypeError` for `bytes`), the `has_location` setter stores `bool(value)` (its exception propagates), and
the repr is `cls(name=N, loader=L[, origin=O][, submodule_search_locations=[]])` with `origin`
shown iff it is not `None`, the reprs taken in that order and the first exception propagating. -/
def ModuleSpecBasics : Prop :=
  ∀ (α : Type) (O : Ops α) (rpartGen : α → PyE α) (cls : String) (n l o ls p : α),
    (∀ e, O.truthy p = .error e → specInit O cls n l o ls p = .error e) ∧
    ∀ b, O.truthy p = .ok b →
      ∃ s, specInit O cls n l o ls p = .ok s ∧
        s.cls = cls ∧ s.name = n ∧ s.loader = l ∧ s.origin = o ∧ s.loaderState = ls ∧
        s.smsl = (if b then .list [] else .none) ∧ s.uninitSub = [] ∧ s.cached = O.none ∧
        hasLocationGet O s = O.ofBool false ∧
        specParent O rpartGen s = (if b then .ok n else
          match O.asStr n with
          | some t => .ok (O.ofStr (rpartition0 t))
          | none => rpartGen n) ∧
        (∀ v e, O.truthy v = .error e → hasLocationSet O s v = .error e) ∧
        (∀ v c, O.truthy v = .ok c → ∃ s', hasLocationSet O s v = .ok s' ∧
          hasLocationGet O s' = O.ofBool c ∧ s'.smsl = s.smsl ∧ s'.name = s.name ∧
          s'.origin = s.origin) ∧
        specRepr O s = (do
          let rn ← O.repr n
          let rl ← O.repr l
          let ro ← if O.isNone o then pure [] else (fun r => ["origin=" ++ r]) <$> O.repr o
          pure (cls ++ "(" ++ ", ".intercalate (["name=" ++ rn, "loader=" ++ rl] ++ ro ++
            (if b then ["submodule_search_locations=[]"] else [])) ++ ")"))

theorem moduleSpecBasics_proven : ModuleSpecBasics := by
  intro α O rpartGen cls n l o ls p
  refine ⟨fun e he => by simp [specInit, he, bind, Except.bind], fun b hb => ?_⟩
  let s : ModuleSpec α := ⟨cls, n, l, o, ls, (if b then .list [] else .none), false, O.none, []⟩
  refine ⟨s, by simp [s, specInit, hb, bind, Except.bind, pure, Except.pure], rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · cases b <;> simp [s, specParent, pure, Except.pure]
    cases O.asStr n <;> rfl
  · intro v e he; simp [hasLocationSet, he, bind, Except.bind]
  · intro v c hc
    exact ⟨{ s with setFileattr := c },
      by simp [hasLocationSet, hc, bind, Except.bind, pure, Except.pure], rfl, rfl, rfl, rfl⟩
  · simp only [specRepr, s]
    cases hn : O.repr n <;> simp [bind, Except.bind]
    cases hl : O.repr l <;> simp [pure, Except.pure]
    by_cases ho : O.isNone o
    · cases b <;> simp [ho, listStr, List.mapM, List.mapM.loop, pure, Except.pure, bind,
        Except.bind, String.append_assoc]
    · cases hor : O.repr o <;> cases b <;>
        simp [ho, hor, Functor.map, Except.map, listStr, List.mapM, List.mapM.loop, pure,
          Except.pure, bind, Except.bind, String.append_assoc]

theorem rfindChar_spec (c : Char) : ∀ l : List Char,
    (rfindChar c l = none ∧ c ∉ l) ∨
    ∃ i, rfindChar c l = some i ∧ l = l.take i ++ c :: l.drop (i + 1) ∧ c ∉ l.drop (i + 1)
  | [] => .inl ⟨rfl, by simp⟩
  | x :: xs => by
    rcases rfindChar_spec c xs with ⟨h, hn⟩ | ⟨i, h, he, hn⟩
    · by_cases hx : x = c
      · subst hx; right; exact ⟨0, by simp [rfindChar, h], by simp, by simpa using hn⟩
      · left
        refine ⟨by simp [rfindChar, h, hx], ?_⟩
        simp only [List.mem_cons, not_or]; exact ⟨fun h => hx h.symm, hn⟩
    · right
      refine ⟨i + 1, by simp [rfindChar, h], ?_, by simpa using hn⟩
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg _ he

/-- **`ModuleSpec.parent` of any spec** (`Lib/importlib/_bootstrap.py:630-635`), whatever its
`submodule_search_locations` (an empty or non-empty list, any other object, or `None`): a spec
whose `submodule_search_locations` is not `None` (a package) answers its name itself (the same
object); otherwise a `str` name gives the text before its last `'.'` (`''` when it has none), and
a non-`str` name gives whatever `name.rpartition('.')[0]` gives, its exception included. -/
def SpecParentAny : Prop :=
  ∀ (α : Type) (O : Ops α) (rpartGen : α → PyE α) (s : ModuleSpec α),
    (∀ xs, s.smsl = .list xs → specParent O rpartGen s = .ok s.name) ∧
    (∀ x, s.smsl = .other x → specParent O rpartGen s = .ok s.name) ∧
    (s.smsl = .none →
      (∀ n, O.asStr s.name = some n → ∃ p, specParent O rpartGen s = .ok (O.ofStr p) ∧
        (('.' ∉ n.toList ∧ p = "") ∨
          ∃ q, n.toList = p.toList ++ '.' :: q ∧ '.' ∉ q)) ∧
      (O.asStr s.name = none → specParent O rpartGen s = rpartGen s.name))

theorem specParentAny_proven : SpecParentAny := by
  intro α O rpartGen s
  refine ⟨fun xs h => by simp [specParent, h, pure, Except.pure],
    fun x h => by simp [specParent, h, pure, Except.pure], fun h => ⟨fun n hn => ?_, fun hn => ?_⟩⟩
  · refine ⟨rpartition0 n, by simp [specParent, h, hn, pure, Except.pure], ?_⟩
    unfold rpartition0
    rcases rfindChar_spec '.' n.toList with ⟨h1, h2⟩ | ⟨i, h1, h2, h3⟩
    · rw [h1]; exact .inl ⟨h2, rfl⟩
    · rw [h1]; refine .inr ⟨n.toList.drop (i + 1), ?_, h3⟩
      simp only [String.toList_ofList]; exact h2
  · simp [specParent, h, hn]

/-- **`ModuleSpec.__repr__` of any spec** (`Lib/importlib/_bootstrap.py:596-602`), not only a fresh
one: `repr(name)`, then `repr(loader)`, then `repr(origin)` unless `origin is None`, then the
search locations unless `None`: a list prints as `str(list)`, `'[' + ', '.join(map(repr, xs)) +
']'` with the items' `repr` left to right, any other object as `format(x, '')`; the first of
these calls to raise is the result; the class name comes from `self.__class__.__name__`. -/
def SpecReprAny : Prop :=
  ∀ (α : Type) (O : Ops α) (s : ModuleSpec α),
    specRepr O s = (do
      let rn ← O.repr s.name
      let rl ← O.repr s.loader
      let ro ← if O.isNone s.origin then pure [] else (fun r => ["origin=" ++ r]) <$> O.repr s.origin
      let rs ← match s.smsl with
        | .none => pure []
        | .list xs => (fun rs => ["submodule_search_locations=" ++ "[" ++ ", ".intercalate rs ++ "]"]) <$> xs.mapM O.repr
        | .other x => (fun t => ["submodule_search_locations=" ++ t]) <$> O.fmt x
      pure (s.cls ++ "(" ++ ", ".intercalate (["name=" ++ rn, "loader=" ++ rl] ++ ro ++ rs) ++ ")"))

theorem specReprAny_proven : SpecReprAny := by
  intro α O s
  simp only [specRepr, listStr]
  cases O.repr s.name <;> simp [bind, Except.bind]
  cases O.repr s.loader <;> simp [pure, Except.pure]
  by_cases ho : O.isNone s.origin
  · cases hs : s.smsl with
    | none => simp [ho, hs, pure, Except.pure, bind, Except.bind]
    | list xs =>
      simp only [hs, ho]
      cases xs.mapM O.repr <;> simp [Functor.map, Except.map, pure, Except.pure, bind, Except.bind, String.append_assoc]
      all_goals (rw [← String.append_assoc]; rfl)
    | other x =>
      simp only [hs, ho]
      cases O.fmt x <;> simp [Functor.map, Except.map, pure, Except.pure, bind, Except.bind, String.append_assoc]
  · cases O.repr s.origin <;> cases hs : s.smsl with
    | none => simp [ho, hs, Functor.map, Except.map, pure, Except.pure, bind, Except.bind, String.append_assoc]
    | list xs =>
      simp only [hs, ho]
      cases xs.mapM O.repr <;> simp [Functor.map, Except.map, pure, Except.pure, bind, Except.bind, String.append_assoc]
      all_goals (rw [← String.append_assoc]; rfl)
    | other x =>
      simp only [hs, ho]
      cases O.fmt x <;> simp [Functor.map, Except.map, pure, Except.pure, bind, Except.bind, String.append_assoc]

/-! ### Module reprs -/

/-- The reference's rules for module reprs (5.6, "Module reprs") as `_module_repr`,
`Lib/importlib/_bootstrap.py:526-544`, implements them, for any module object `m` once
`getattr(m, '__loader__', None)` and `getattr(m, '__spec__', None)` have given `loader` and
`spec`: a truthy `__spec__` gives `_module_repr_from_spec(spec)`; otherwise `__name__` (or `'?'`
when missing) with `__file__` gives `<module NAME from FILE>`, without `__file__` a non-`None`
loader gives `<module NAME (LOADER)>`, else `<module NAME>`, reprs taken in that order.
`_module_repr_from_spec` (`:796-814`), for a spec whose `name`, `origin`, `loader` and
`has_location` read as `n`, `o`, `ld`, `hl`: with origin `None`, a `None` loader gives
`<module N>`, a `NamespaceLoader` `<module N (namespace) from [PATHS]>`, another loader
`<module N (LOADER)>`, where `N` is `repr(n)` or `'?'` for a `None` name; with an origin,
`has_location` true gives `<module N from ORIGIN>` and false `<module NAME (ORIGIN)>` with
`repr(n)` (`'None'` for a `None` name) and `format(origin)`. -/
def ModuleReprRules : Prop :=
  ∀ (α : Type) (O : Ops α) (m loader spec : α),
    getattrD O m "__loader__" = .ok loader → getattrD O m "__spec__" = .ok spec →
    (O.truthy spec = .ok true → moduleRepr O m = moduleReprFromSpec O spec) ∧
    (O.truthy spec = .ok false → ∀ nm0 : Option α, getattrOpt O m "__name__" = .ok nm0 →
      let name := nm0.getD (O.ofStr "?")
      (∀ f, getattrOpt O m "__file__" = .ok (some f) →
        moduleRepr O m = (do
          let rn ← O.repr name; let rf ← O.repr f
          pure ("<module " ++ rn ++ " from " ++ rf ++ ">"))) ∧
      (getattrOpt O m "__file__" = .ok none →
        moduleRepr O m = if O.isNone loader then (fun rn => "<module " ++ rn ++ ">") <$> O.repr name
          else (do
            let rn ← O.repr name; let rl ← O.repr loader
            pure ("<module " ++ rn ++ " (" ++ rl ++ ")>")))) ∧
    ∀ (sp n o ld hl : α), O.getattr sp "name" = .ok n → O.getattr sp "origin" = .ok o →
      O.getattr sp "loader" = .ok ld → O.getattr sp "has_location" = .ok hl →
      let nm := if O.isNone n then O.ofStr "?" else n
      (O.isNone o → O.isNone ld →
        moduleReprFromSpec O sp = (fun r => "<module " ++ r ++ ">") <$> O.repr nm) ∧
      (O.isNone o → O.isNone ld = false → ∀ p, O.nsPath ld = some p →
        moduleReprFromSpec O sp = (do
          let rn ← O.repr nm; let t ← p
          pure ("<module " ++ rn ++ " (namespace) from " ++ t ++ ">"))) ∧
      (O.isNone o → O.isNone ld = false → O.nsPath ld = none →
        moduleReprFromSpec O sp = (do
          let rn ← O.repr nm; let rl ← O.repr ld
          pure ("<module " ++ rn ++ " (" ++ rl ++ ")>"))) ∧
      (O.isNone o = false → O.truthy hl = .ok true →
        moduleReprFromSpec O sp = (do
          let rn ← O.repr nm; let ro ← O.repr o
          pure ("<module " ++ rn ++ " from " ++ ro ++ ">"))) ∧
      (O.isNone o = false → O.truthy hl = .ok false →
        moduleReprFromSpec O sp = (do
          let rn ← O.repr n; let fo ← O.fmt o
          pure ("<module " ++ rn ++ " (" ++ fo ++ ")>")))

theorem moduleReprRules_proven : ModuleReprRules := by
  intro α O m loader spec hL hS
  refine ⟨fun ht => by simp [moduleRepr, hL, hS, ht, bind, Except.bind], fun hf nm0 hn => ?_, ?_⟩
  · refine ⟨fun f hfile => ?_, fun hfile => ?_⟩
    · cases nm0 <;> simp [moduleRepr, hL, hS, hf, hn, hfile, bind, Except.bind, pure, Except.pure]
    · cases nm0 <;> cases hnone : O.isNone loader <;>
        simp [moduleRepr, hL, hS, hf, hn, hfile, hnone, bind, Except.bind, pure, Except.pure,
          Functor.map, Except.map] <;>
        split <;> rfl
  · intro sp n o ld hl hn ho hld hhl
    refine ⟨fun h1 h2 => ?_, fun h1 h2 p hp => ?_, fun h1 h2 hp => ?_, fun h1 h2 => ?_,
      fun h1 h2 => ?_⟩
    · simp [moduleReprFromSpec, hn, ho, hld, h1, h2, bind, Except.bind, Functor.map, Except.map]
      split <;> rfl
    · simp [moduleReprFromSpec, hn, ho, hld, h1, h2, hp, bind, Except.bind]
    · simp [moduleReprFromSpec, hn, ho, hld, h1, h2, hp, bind, Except.bind]
    · simp [moduleReprFromSpec, hn, ho, hld, hhl, h1, h2, bind, Except.bind]
    · simp [moduleReprFromSpec, hn, ho, hld, hhl, h1, h2, bind, Except.bind]

/-- The reference, 5.6: "If the module has a spec (`__spec__`), the import machinery will try to
generate a repr from it. If that fails or there is no spec, the import system will craft a default
repr using whatever information is available on the module." Stated for any module whose
attributes read without any exception other than `AttributeError` and whose attributes' reprs
succeed: when `_module_repr_from_spec(__spec__)` fails, `_module_repr` still returns a repr. -/
def ModuleReprFallback : Prop :=
  ∀ (α : Type) (O : Ops α) (m spec : α) (e : Exc),
    (∀ k e', O.getattr m k = .error e' → e'.cls = "AttributeError") →
    (∀ x, ∃ r, O.repr x = .ok r) →
    getattrD O m "__spec__" = .ok spec → moduleReprFromSpec O spec = .error e →
    ∃ r, moduleRepr O m = .ok r

/-- A module whose `__spec__` is a plain `object()` and an `object()` lacking every attribute:
the objects of the counterexample. -/
inductive Mini where
  | none | obj | mod | str (s : String) | bool (b : Bool)
  deriving DecidableEq

def miniOps : Ops Mini where
  repr
    | .none => .ok "None" | .obj => .ok "<object object>" | .mod => .ok "<module 'm'>"
    | .str s => .ok (reprStr s) | .bool b => .ok (if b then "True" else "False")
  fmt
    | .str s => .ok s
    | _ => .ok "?"
  truthy
    | .none => .ok false | .str s => .ok (!s.isEmpty) | .bool b => .ok b | _ => .ok true
  isNone x := x == .none
  getattr
    | .mod, "__spec__" => .ok .obj
    | .mod, "__name__" => .ok (.str "m")
    | .mod, "__loader__" => .ok .none
    | .mod, k => .error (.attrError s!"module 'm' has no attribute '{k}'")
    | .obj, k => .error (attrErr "object" k)
    | .none, k => .error (attrErr "NoneType" k)
    | .str _, k => .error (attrErr "str" k)
    | .bool _, k => .error (attrErr "bool" k)
  nsPath _ := none
  asStr | .str s => some s | _ => none
  tpName
    | .none => "NoneType" | .obj => "object" | .mod => "module" | .str _ => "str" | .bool _ => "bool"
  none := .none
  ofBool := .bool
  ofStr := .str

/-- `m = types.ModuleType('m'); m.__spec__ = object(); repr(m)` raises
`AttributeError: 'object' object has no attribute 'name'` instead of falling back to
`<module 'm'>`. -/
theorem moduleReprFallback_refuted : ¬ ModuleReprFallback := by
  intro H
  have hga : ∀ k e', miniOps.getattr .mod k = .error e' → e'.cls = "AttributeError" := by
    intro k e' h
    by_cases h1 : k = "__spec__"
    · subst h1; simp [miniOps] at h
    by_cases h2 : k = "__name__"
    · subst h2; simp [miniOps] at h
    by_cases h3 : k = "__loader__"
    · subst h3; simp [miniOps] at h
    simp [miniOps, h1, h2, h3] at h
    subst h; rfl
  have hr : ∀ x, ∃ r, miniOps.repr x = .ok r := by
    intro x; cases x <;> exact ⟨_, rfl⟩
  have hm : moduleRepr miniOps .mod = .error (attrErr "object" "name") := rfl
  obtain ⟨r, hr'⟩ := H Mini miniOps .mod .obj (attrErr "object" "name") hga hr rfl rfl
  rw [hm] at hr'
  cases hr'

/-! ### `BuiltinImporter` and `_requires_builtin` -/

theorem strIn_prefix {α : Type} (reflEq : α → String → PyE Bool) (x : α) (b : String)
    (post : List String) : ∀ pre : List String, (∀ p ∈ pre, reflEq x p = .ok false) →
    strIn reflEq x (pre ++ b :: post) = strIn reflEq x (b :: post)
  | [], _ => rfl
  | p :: pre, h => by
    have hp := h p (by simp)
    simp only [List.cons_append, strIn, hp, bind, Except.bind]
    exact strIn_prefix reflEq x b post pre (fun q hq => h q (by simp [hq]))

theorem strIn_false {α : Type} (reflEq : α → String → PyE Bool) (x : α) :
    ∀ bs : List String, (∀ p ∈ bs, reflEq x p = .ok false) → strIn reflEq x bs = .ok false
  | [], _ => rfl
  | p :: bs, h => by
    have hp := h p (by simp)
    simp only [strIn, hp, bind, Except.bind]
    exact strIn_false reflEq x bs (fun q hq => h q (by simp [hq]))

/-- The `ImportError` `_requires_builtin` and `create_module` raise for `x`:
`ImportError(f'{x!r} is not a built-in module', name=x)`, with `repr`'s exception propagating and
the exception's `name` the object `x` itself. -/
def notBuiltinErr {α β : Type} (O : Ops α) (x : α) : PyR α β :=
  match O.repr x with
  | .error e => .error (.exc e)
  | .ok r => .error (.importError (r ++ " is not a built-in module") x)

/-- `BuiltinImporter`, `Lib/importlib/_bootstrap.py:892-939`, and `_requires_builtin`, `:502-510`,
for any object `x`, the list `builtins` that is both the inittab and `sys.builtin_module_names`,
any `_imp.create_builtin`, any `spec_from_file_location` and any reflected `x.__eq__(item)` +
`bool()` (`reflEq`, fallible). Hypotheses (facts of the object model and of the class
`BuiltinImporter`): `bool(False)` is `False`, `bool('built-in')` is `True`, `'built-in'` is not
`None`, `None` is `None`, and `cls.is_package` can be looked up.
* `x in sys.builtin_module_names`: a `str` by value; for any other object the items in order, the
  first whose comparison is true answers `True`, an exception before it propagates, all false is
  `False`.
* `find_spec(x)`: a non-`str` is a `TypeError` from `_imp.is_builtin` (no comparison runs); a name
  not built in gives `None`; a built-in name gives `ModuleSpec(x, BuiltinImporter,
  origin='built-in')`, not a package, without location.
* `get_code`, `get_source`, `is_package` answer `None`, `None`, `False` when `x` is in the tuple,
  raise `ImportError(repr(x) + " is not a built-in module", name=x)` when it is not (the
  exception's `name` is `x` itself, a non-`str` object included; `repr`'s exception propagates),
  and propagate the membership test's exception. In particular a non-`str` `x` whose reflected
  `__eq__` is false for every item raises that `ImportError` with `name` the object `x`.
* `create_module(spec)` does the same with `spec.name` (an exception reading it propagates),
  calling `_imp.create_builtin(spec)` only for a member. -/
def BuiltinImporterRules : Prop :=
  ∀ (α : Type) (O : Ops α) (bootExt : Bool) (sffl : α → α → Option Bool → PyE α)
    (reflEq : α → String → PyE Bool) (builtins : List String) (cls x : α) (create : α → PyE α),
    O.truthy (O.ofBool false) = .ok false → O.truthy (O.ofStr "built-in") = .ok true →
    O.isNone (O.ofStr "built-in") = false → O.isNone O.none = true →
    (∃ v, O.getattr cls "is_package" = .ok v) →
    -- membership
    (∀ s, O.asStr x = some s → inBuiltins O reflEq builtins x = .ok (builtins.contains s)) ∧
    (O.asStr x = none → (∀ p ∈ builtins, reflEq x p = .ok false) →
      inBuiltins O reflEq builtins x = .ok false) ∧
    (O.asStr x = none → ∀ pre b post, builtins = pre ++ b :: post →
      (∀ p ∈ pre, reflEq x p = .ok false) →
      (reflEq x b = .ok true → inBuiltins O reflEq builtins x = .ok true) ∧
      (∀ e, reflEq x b = .error e → inBuiltins O reflEq builtins x = .error e)) ∧
    -- find_spec
    (O.asStr x = none →
      builtinFindSpec O bootExt sffl reflEq builtins cls x =
        .error (.exc (.typeError s!"is_builtin() argument must be str, not {clinicTp O x}"))) ∧
    (∀ s, O.asStr x = some s → s ∉ builtins →
      builtinFindSpec O bootExt sffl reflEq builtins cls x = .ok none) ∧
    (∀ s, O.asStr x = some s → s ∈ builtins →
      builtinFindSpec O bootExt sffl reflEq builtins cls x = .ok (some (.spec
        { cls := "ModuleSpec", name := x, loader := cls, origin := O.ofStr "built-in",
          loaderState := O.none, smsl := .none, setFileattr := false, cached := O.none }))) ∧
    -- `_requires_builtin` methods
    (inBuiltins O reflEq builtins x = .ok true →
      builtinGetCode O reflEq builtins x = .ok O.none ∧
      builtinGetSource O reflEq builtins x = .ok O.none ∧
      builtinIsPackage O reflEq builtins x = .ok (O.ofBool false)) ∧
    (inBuiltins O reflEq builtins x = .ok false →
      builtinGetCode O reflEq builtins x = notBuiltinErr O x ∧
      builtinGetSource O reflEq builtins x = notBuiltinErr O x ∧
      builtinIsPackage O reflEq builtins x = notBuiltinErr O x) ∧
    (O.asStr x = none → (∀ p ∈ builtins, reflEq x p = .ok false) → ∀ r, O.repr x = .ok r →
      builtinGetCode O reflEq builtins x = .error (.importError (r ++ " is not a built-in module") x) ∧
      builtinGetSource O reflEq builtins x = .error (.importError (r ++ " is not a built-in module") x) ∧
      builtinIsPackage O reflEq builtins x = .error (.importError (r ++ " is not a built-in module") x)) ∧
    (∀ e, inBuiltins O reflEq builtins x = .error e →
      builtinGetCode O reflEq builtins x = .error (.exc e) ∧
      builtinGetSource O reflEq builtins x = .error (.exc e) ∧
      builtinIsPackage O reflEq builtins x = .error (.exc e)) ∧
    -- create_module
    (∀ e, O.getattr x "name" = .error e →
      builtinCreateModule O reflEq builtins create x = .error (.exc e)) ∧
    (∀ n, O.getattr x "name" = .ok n →
      (inBuiltins O reflEq builtins n = .ok true →
        builtinCreateModule O reflEq builtins create x = liftR (create x)) ∧
      (inBuiltins O reflEq builtins n = .ok false →
        builtinCreateModule O reflEq builtins create x = notBuiltinErr O n) ∧
      (∀ e, inBuiltins O reflEq builtins n = .error e →
        builtinCreateModule O reflEq builtins create x = .error (.exc e)))

theorem builtinImporterRules_proven : BuiltinImporterRules := by
  intro α O bootExt sffl reflEq builtins cls x create hF hB hBn hN hIP
  obtain ⟨ipv, hIP⟩ := hIP
  refine ⟨fun s h => ?_, fun h hall => ?_, fun h pre b post hb hpre => ⟨fun ht => ?_, fun e he => ?_⟩,
    fun h => ?_, fun s h hs => ?_, fun s h hs => ?_, fun h => ?_, fun h => ?_,
    fun h hall r hr => ?_, fun e h => ?_,
    fun e h => ?_, fun n h => ⟨fun hi => ?_, fun hi => ?_, fun e hi => ?_⟩⟩
  · simp [inBuiltins, h, pure, Except.pure]
  · simp only [inBuiltins, h]; exact strIn_false reflEq x builtins hall
  · simp only [inBuiltins, h, hb, strIn_prefix reflEq x b post pre hpre, strIn, ht, bind,
      Except.bind]; rfl
  · simp only [inBuiltins, h, hb, strIn_prefix reflEq x b post pre hpre, strIn, he, bind,
      Except.bind]
  · simp [builtinFindSpec, impIsBuiltin, h, bind, Except.bind, liftR]; rfl
  · simp [builtinFindSpec, impIsBuiltin, h, hs, bind, Except.bind, pure, Except.pure, liftR]
  · have hin : inBuiltins O reflEq builtins x = .ok true := by
      simp [inBuiltins, h, hs, pure, Except.pure]
    simp [builtinFindSpec, impIsBuiltin, h, hs, bind, Except.bind, specFromLoader,
      builtinIsPackage, requiresBuiltin, hin, specInit, hF, hB, hBn, hN, pure, Except.pure,
      Functor.map, Except.map, liftR, hasattrO, hIP, sflOrigin]
  · simp [builtinGetCode, builtinGetSource, builtinIsPackage, requiresBuiltin, h, bind,
      Except.bind, pure, Except.pure, liftR]
  · simp only [builtinGetCode, builtinGetSource, builtinIsPackage, requiresBuiltin, h, notModule,
      notBuiltinErr, liftR, bind, Except.bind]
    cases O.repr x <;> simp [throw, throwThe, MonadExceptOf.throw]
  · have hin : inBuiltins O reflEq builtins x = .ok false := by
      simp only [inBuiltins, h]; exact strIn_false reflEq x builtins hall
    simp [builtinGetCode, builtinGetSource, builtinIsPackage, requiresBuiltin, hin, notModule,
      liftR, hr, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [builtinGetCode, builtinGetSource, builtinIsPackage, requiresBuiltin, h, bind,
      Except.bind, liftR]
  · simp [builtinCreateModule, h, bind, Except.bind, liftR]
  · simp [builtinCreateModule, h, hi, bind, Except.bind, liftR]
  · simp only [builtinCreateModule, h, hi, notBuiltinErr, liftR, bind, Except.bind]
    cases O.repr n <;> simp [throw, throwThe, MonadExceptOf.throw]
  · simp [builtinCreateModule, h, hi, bind, Except.bind, liftR]

/-- `_requires_frozen`, `Lib/importlib/_bootstrap.py:513-521`, through
`FrozenImporter.get_source` (`:1103-1107`): for any object `x` and any answer `isFrozen` of
`_imp.is_frozen`, a non-`str` is a `TypeError` from `_imp.is_frozen` (unlike
`_requires_builtin`, which raises `ImportError` for it), a `str` that is not frozen raises
`ImportError("X is not a frozen module", name=x)` with `name` the object `x`, and a frozen name
gives `None`. -/
def RequiresFrozenRules : Prop :=
  ∀ (α : Type) (O : Ops α) (isFrozen : String → Bool) (x : α),
    (O.asStr x = none → frozenGetSource O isFrozen x =
      .error (.exc (.typeError s!"is_frozen() argument must be str, not {clinicTp O x}"))) ∧
    (∀ s, O.asStr x = some s → isFrozen s = false → frozenGetSource O isFrozen x =
      match O.repr x with
      | .error e => .error (.exc e)
      | .ok r => .error (.importError (r ++ " is not a frozen module") x)) ∧
    (∀ s, O.asStr x = some s → isFrozen s = true → frozenGetSource O isFrozen x = .ok O.none)

theorem requiresFrozenRules_proven : RequiresFrozenRules := by
  intro α O isFrozen x
  refine ⟨fun h => ?_, fun s h hs => ?_, fun s h hs => ?_⟩
  · simp [frozenGetSource, requiresFrozen, h]; rfl
  · simp only [frozenGetSource, requiresFrozen, h, hs, notModule, liftR]
    cases O.repr x <;> simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp [frozenGetSource, requiresFrozen, h, hs, pure, Except.pure]

/-- `_object_name(obj)`, `Lib/importlib/_bootstrap.py:23-27`, for any object and any attribute
behaviour: `obj.__qualname__` when it can be read, `type(obj).__qualname__` when reading it raises
an `AttributeError`, and any other exception propagates. -/
def ObjectNameRules : Prop :=
  ∀ (α : Type) (O : Ops α) (typeQual : α → String) (obj : α),
    (∀ v, O.getattr obj "__qualname__" = .ok v → objectName O typeQual obj = .ok v) ∧
    (∀ e, O.getattr obj "__qualname__" = .error e → e.cls = "AttributeError" →
      objectName O typeQual obj = .ok (O.ofStr (typeQual obj))) ∧
    (∀ e, O.getattr obj "__qualname__" = .error e → e.cls ≠ "AttributeError" →
      objectName O typeQual obj = .error e)

theorem objectNameRules_proven : ObjectNameRules := by
  intro α O typeQual obj
  refine ⟨fun v h => ?_, fun e h hc => ?_, fun e h hc => ?_⟩
  · simp [objectName, h, pure, Except.pure]
  · simp [objectName, h, hc, pure, Except.pure]
  · simp [objectName, h, hc, throw, throwThe, MonadExceptOf.throw]

/-- `_verbose_message(message, *args, verbosity=1)`, `Lib/importlib/_bootstrap.py:494-499`, for
any `str` message, verbosity levels, `str.format` outcome and `sys.stderr.write` behaviour:
below the level nothing runs (no formatting, no write); otherwise the template is the message,
with `'# '` in front unless it starts with `'#'` or `'import '`, and it is that template (not the
formatted text) that is checked and formatted; a formatting error writes nothing and propagates;
then the text and `'\n'` are written in two calls, a failing write ending it. -/
def VerboseMessageRules : Prop :=
  ∀ (verbose verbosity : Int) (fmt : String → PyE String) (write : String → PyE Unit)
    (message : String),
    (verbose < verbosity → verboseMessage verbose verbosity fmt write message = ([], .ok ())) ∧
    (verbosity ≤ verbose →
      let tmpl := if message.startsWith "#" || message.startsWith "import " then message
        else "# " ++ message
      (∀ e, fmt tmpl = .error e → verboseMessage verbose verbosity fmt write message = ([], .error e)) ∧
      ∀ t, fmt tmpl = .ok t →
        (∀ e, write t = .error e → verboseMessage verbose verbosity fmt write message = ([], .error e)) ∧
        (write t = .ok () → ∀ e, write "\n" = .error e →
          verboseMessage verbose verbosity fmt write message = ([t], .error e)) ∧
        (write t = .ok () → write "\n" = .ok () →
          verboseMessage verbose verbosity fmt write message = ([t, "\n"], .ok ())))

theorem verboseMessageRules_proven : VerboseMessageRules := by
  intro verbose verbosity fmt write message
  refine ⟨fun h => ?_, fun h => ⟨fun e he => ?_, fun t ht => ⟨fun e hw => ?_, fun hw e hn => ?_,
    fun hw hn => ?_⟩⟩⟩
  · simp [verboseMessage, Int.not_le.mpr h]
  · simp only [verboseMessage, if_pos h, he]
  · simp only [verboseMessage, if_pos h, ht, hw]
  · simp only [verboseMessage, if_pos h, ht, hw, hn]
  · simp only [verboseMessage, if_pos h, ht, hw, hn]


end PyLean.ImportSys.Spec
