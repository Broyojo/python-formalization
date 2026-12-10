import PyLean.ImportSys.BootRestFix

/-!
Every statement of `FrozenImporter._fix_up_module(module)`, `Lib/importlib/_bootstrap.py:953-1020`
(CPython 3.15.2), pinned one branch at a time, raising paths included, over any module and spec
objects (reads, stores, `vars()`, list methods and `==` fallible and stateful, `FixOps`), any
frozen table (`_imp.is_frozen_package`, which may raise, e.g. `ImportError` for a name that is
not frozen) and any `cls._resolve_filename` (which may raise).

The vocabulary below says what one Python construct of the body does when it completes; the
theorems `FixUpFreshSteps` and `FixUpCheckSteps` walk the two branches in source order.
-/

namespace PyLean.ImportSys.Spec

open PyLean.ImportSys

section
variable {S α : Type} (O : Ops α) (F : FixOps S α)

/-- `hasattr(module, k)` in state `s` evaluates to `b`: `module.k` read (`True`), or raising
`AttributeError` (`False`). -/
def HasAttrM (s : S) (k : String) (b : Bool) : Prop :=
  (∃ v, F.getM s k = .ok v ∧ b = true) ∨
  (∃ e, F.getM s k = .error e ∧ e.cls = "AttributeError" ∧ b = false)

/-- `hasattr(module, k)` raises `e`: `module.k` raising anything but `AttributeError`. -/
def HasAttrErr (s : S) (k : String) (e : Exc) : Prop :=
  F.getM s k = .error e ∧ e.cls ≠ "AttributeError"

/-- `:970-976` completes, from state `s4` to `s6`: a package whose spec list `== []`, then
`pkgdir` false (nothing more) or true (`spec.submodule_search_locations` re-read and
`.insert(0, pkgdir)` done); or a module whose spec list `is None`. -/
def SpecPathFixed (spec : α) (ispkg : Bool) (path pd : α) (s4 s6 : S) : Prop :=
  (ispkg = true ∧ ∃ s5, F.eqB path (F.mkList []) s4 = (s5, .ok true) ∧
    ((O.truthy pd = .ok false ∧ s6 = s5) ∨
     (O.truthy pd = .ok true ∧ ∃ p2, F.getA s5 spec "submodule_search_locations" = .ok p2 ∧
        F.insert0 p2 pd s5 = (s6, .ok ())))) ∨
  (ispkg = false ∧ O.isNone path = true ∧ s6 = s4)

/-- `:979-984` completes, from `s6` to `s7`: `module.__file__` raising `AttributeError` (the
assert holds), then a false filename (no store), or a true one stored, the store done or
refused with `AttributeError` (passed over, its state changes kept). -/
def FileFixed (fn : α) (s6 s7 : S) : Prop :=
  (∃ e, F.getM s6 "__file__" = .error e ∧ e.cls = "AttributeError") ∧
  ((O.truthy fn = .ok false ∧ s7 = s6) ∨
   (O.truthy fn = .ok true ∧ (F.setM "__file__" fn s6 = (s7, .ok ()) ∨
      ∃ e, F.setM "__file__" fn s6 = (s7, .error e) ∧ e.cls = "AttributeError")))

/-- `:985-988` completes, from `s7` to `s8`: a module (nothing); a package whose
`module.__path__ != __path__` is false, or true with `module.__path__ == []` (re-read) and then
`module.__path__.extend(__path__)` (re-read) done. -/
def ModPathFixed (ispkg : Bool) (path : α) (s7 s8 : S) : Prop :=
  (ispkg = false ∧ s8 = s7) ∨
  (ispkg = true ∧ ∃ mp, F.getM s7 "__path__" = .ok mp ∧
    (F.neB mp path s7 = (s8, .ok false) ∨
     ∃ s8' mp2 s9 mp3, F.neB mp path s7 = (s8', .ok true) ∧ F.getM s8' "__path__" = .ok mp2 ∧
       F.eqB mp2 (F.mkList []) s8' = (s9, .ok true) ∧ F.getM s9 "__path__" = .ok mp3 ∧
       F.extend mp3 path s9 = (s8, .ok ())))

/-- `:996-1008` completes, from `s1` to `s4`, with `__file__` bound to `file` (`ispkg` is
`path is not None`; the default is `[]` for a package, `None` otherwise): a false
`state.origname`, `file = None`, `state.filename is None` and `__path__ ==` the default; or a
true one, `file, pkgdir = cls._resolve_filename(state.origname, spec.name, ispkg)`,
`state.filename == file`, and `__path__ == [pkgdir]` (true `pkgdir`) or the default. -/
def StateChecked (spec st path : α) (s1 s4 : S) (file : α) : Prop :=
  ∃ orn, F.getA s1 st "origname" = .ok orn ∧
   ((O.truthy orn = .ok false ∧ file = O.none ∧
      (∃ fl, F.getA s1 st "filename" = .ok fl ∧ O.isNone fl = true) ∧
      F.eqB path (if O.isNone path then O.none else F.mkList []) s1 = (s4, .ok true)) ∨
    (O.truthy orn = .ok true ∧ ∃ sn s2 pd fl s3, F.getA s1 spec "name" = .ok sn ∧
      F.resolve orn sn (!O.isNone path) s1 = (s2, .ok (file, pd)) ∧
      F.getA s2 st "filename" = .ok fl ∧ F.eqB fl file s2 = (s3, .ok true) ∧
      ((O.truthy pd = .ok true ∧ F.eqB path (F.mkList [pd]) s3 = (s4, .ok true)) ∨
       (O.truthy pd = .ok false ∧
          F.eqB path (if O.isNone path then O.none else F.mkList []) s3 = (s4, .ok true)))))

/-- `:1010-1014` completes, from `s4` to `s5`: a true `file` with `module.__file__` read twice
(`hasattr`, then the value) and `== file`; or a false one with `module.__file__` raising
`AttributeError`. -/
def FileChecked (file : α) (s4 s5 : S) : Prop :=
  (O.truthy file = .ok true ∧ ∃ v, F.getM s4 "__file__" = .ok v ∧ F.eqB v file s4 = (s5, .ok true)) ∨
  (O.truthy file = .ok false ∧ ∃ e, F.getM s4 "__file__" = .error e ∧
    e.cls = "AttributeError" ∧ s5 = s4)

/-- `:1015-1019` completes, from `s5` to `s6`: a package with `module.__path__ == __path__`; or
a module with `module.__path__` raising `AttributeError`. -/
def PathChecked (ispkg : Bool) (path : α) (s5 s6 : S) : Prop :=
  (ispkg = true ∧ ∃ v, F.getM s5 "__path__" = .ok v ∧ F.eqB v path s5 = (s6, .ok true)) ∨
  (ispkg = false ∧ ∃ e, F.getM s5 "__path__" = .error e ∧ e.cls = "AttributeError" ∧ s6 = s5)

/-- `assert not spec.has_location` (`:1020`) and `return None`, from state `s8`, give `run`:
the read raising (any class) or its `bool()` raising propagates; true raises `AssertionError()`;
false returns `None`. All with the state `s8`. -/
def TailRules (spec : α) (s8 : S) (run : S × PyE α) : Prop :=
  (∀ e, F.getA s8 spec "has_location" = .error e → run = (s8, .error e)) ∧
  ∀ hl, F.getA s8 spec "has_location" = .ok hl →
    (∀ e, O.truthy hl = .error e → run = (s8, .error e)) ∧
    (O.truthy hl = .ok true → run = (s8, .error (assertErr ""))) ∧
    (O.truthy hl = .ok false → run = (s8, .ok O.none))

theorem hasAttr_of {s : S} {k : String} {b : Bool} (h : HasAttrM F s k b) :
    fHasM F k s = (s, .ok b) := by
  rcases h with ⟨v, hv, rfl⟩ | ⟨e, he, hc, rfl⟩ <;> simp [fHasM, *]

theorem hasAttr_err {s : S} {k : String} {e : Exc} (h : HasAttrErr F s k e) :
    fHasM F k s = (s, .error e) := by
  obtain ⟨he, hc⟩ := h
  simp [fHasM, he, hc]

theorem fxSpecPath_ok {spec : α} {ispkg : Bool} {path pd : α} {s4 s6 : S}
    (h : SpecPathFixed O F spec ispkg path pd s4 s6) :
    fxSpecPath O F spec ispkg path pd s4 = (s6, .ok ()) := by
  rcases h with ⟨rfl, s5, he, ⟨hp, rfl⟩ | ⟨hp, p2, hp2, hi⟩⟩ | ⟨rfl, hn, rfl⟩ <;>
    simp [fxSpecPath, fTruthy, fGetA, *]

theorem fxFile_ok {fn : α} {s6 s7 : S} (h : FileFixed O F fn s6 s7) :
    fxFile O F fn s6 = (s7, .ok ()) := by
  obtain ⟨⟨e, he, hc⟩, h⟩ := h
  have hh : fHasM F "__file__" s6 = (s6, .ok false) := hasAttr_of F (.inr ⟨e, he, hc, rfl⟩)
  rcases h with ⟨hf, rfl⟩ | ⟨hf, hs | ⟨e', hs, hc'⟩⟩
  · simp [fxFile, fAssertNoAttr, fTruthy, hh, hf]
  · simp [fxFile, fAssertNoAttr, fSetSwallow, fTruthy, hh, hf, hs]
  · simp [fxFile, fAssertNoAttr, fSetSwallow, fTruthy, hh, hf, hs, hc']

theorem fxModPath_ok {ispkg : Bool} {path : α} {s7 s8 : S} (h : ModPathFixed F ispkg path s7 s8) :
    fxModPath F ispkg path s7 = (s8, .ok ()) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, mp, hmp, hne | ⟨s8', mp2, s9, mp3, hne, hm2, he, hm3, hx⟩⟩ <;>
    simp [fxModPath, fGetM, *]

theorem ckState_ok {spec st path : α} {s1 s4 : S} {file : α}
    (h : StateChecked O F spec st path s1 s4 file) :
    ckState O F spec st path s1 = (s4, .ok file) := by
  obtain ⟨orn, horn, h⟩ := h
  rcases h with ⟨ho, rfl, ⟨fl, hfl, hfn⟩, he⟩ |
    ⟨ho, sn, s2, pd, fl, s3, hsn, hr, hfl, he1, ⟨hp, he2⟩ | ⟨hp, he2⟩⟩ <;>
    cases hpn : O.isNone path <;>
    simp_all [ckState, fAssert, fGetA, fTruthy]

theorem ckFile_ok {file : α} {s4 s5 : S} (h : FileChecked O F file s4 s5) :
    ckFile O F file s4 = (s5, .ok ()) := by
  rcases h with ⟨hf, v, hv, he⟩ | ⟨hf, e, he, hc, h5⟩
  · have hh : fHasM F "__file__" s4 = (s4, .ok true) := hasAttr_of F (.inl ⟨v, hv, rfl⟩)
    simp [ckFile, fAssert, fGetM, fTruthy, hf, hh, hv, he]
  · rw [h5]
    have hh : fHasM F "__file__" s4 = (s4, .ok false) := hasAttr_of F (.inr ⟨e, he, hc, rfl⟩)
    simp [ckFile, fAssertNoAttr, fTruthy, hf, hh]

theorem ckPath_ok {ispkg : Bool} {path : α} {s5 s6 : S} (h : PathChecked F ispkg path s5 s6) :
    ckPath F ispkg path s5 = (s6, .ok ()) := by
  rcases h with ⟨rfl, v, hv, he⟩ | ⟨rfl, e, he, hc, h6⟩
  · have hh : fHasM F "__path__" s5 = (s5, .ok true) := hasAttr_of F (.inl ⟨v, hv, rfl⟩)
    simp [ckPath, fAssert, fGetM, hh, hv, he]
  · rw [h6]
    have hh : fHasM F "__path__" s5 = (s5, .ok false) := hasAttr_of F (.inr ⟨e, he, hc, rfl⟩)
    simp [ckPath, fAssertNoAttr, hh]

theorem tail_rules (spec : α) (s8 : S) : TailRules O F spec s8 (fixUpTail O F spec s8) := by
  refine ⟨fun e h => ?_, fun hl h => ⟨fun e ht => ?_, fun ht => ?_, fun ht => ?_⟩⟩ <;>
    simp [fixUpTail, fGetA, fTruthy, *]

end

/-- The `state is None` branch of `FrozenImporter._fix_up_module`, `:953-988` then `:1020`,
statement by statement (`run` is the call from state `s`; every outcome is the pair of the
state reached and the result). Each statement and branch, and its clause:

`:955-956`: `module.__spec__` raising → propagates [X1]; `spec.loader_state` raising →
propagates [X2]; `None` → this branch.
`:961`: `vars(module).pop('__origname__', None)` raising (e.g. `TypeError` without `__dict__`)
→ propagates, its state kept [A1].
`:962`: `bool(origname)` raising → propagates [A2]; false → `AssertionError('see
PyImport_ImportFrozenModuleObject()')` [A3]; true → on.
`:963`: `hasattr(module, '__path__')` raising non-`AttributeError` → propagates [B1]; otherwise
`ispkg` (`HasAttrM`: read → `True`, `AttributeError` → `False`).
`:964`: `module.__name__` raising → propagates [B2]; `_imp.is_frozen_package(name)` raising
(e.g. `ImportError` for a name that is not frozen) → propagates, not treated as either answer
[B3]; an answer `!= ispkg` → `AssertionError(str(ispkg))` [B4]; equal → on.
`:965`: `spec.name` raising → propagates [C1]; `cls._resolve_filename(origname, spec.name,
ispkg)` raising → propagates, not swallowed [C2].
`:966-969`: `spec.loader_state = namespace(filename=, origname=)` raising → propagates [C3].
`:970`: `spec.submodule_search_locations` raising → propagates [C4].
`:971-974` (package): `__path__ == []` raising → propagates [D1]; false → `AssertionError`
[D2]; `bool(pkgdir)` raising → propagates [D3]; true: the re-read raising [D4] or `.insert`
raising [D5] → propagates; false → no insert [`SpecPathFixed`].
`:975-976` (module): `__path__ is None` false → `AssertionError` [D6]; true → on.
`:979`: `hasattr(module, '__file__')` raising non-`AttributeError` → propagates [E1]; true → the
message re-reads `module.__file__` and `AssertionError` [E2].
`:980`: `bool(filename)` raising → propagates [E3]; false → no store [`FileFixed`].
`:981-984`: the store raising non-`AttributeError` → propagates [E4]; `AttributeError` → passed
over; done → on [`FileFixed`].
`:985-988` (package): `module.__path__` raising [G1], `!=` raising [G2]; false → nothing
[`ModPathFixed`]; true: the re-read raising [G3], `== []` raising [G4]; false → the message
re-read raising [G5] or `AssertionError` [G6]; true → the re-read raising [G7] or `.extend`
raising [G8] → propagates; done → on [`ModPathFixed`]. (A module: nothing.)
`:1020`: `TailRules` (`spec.has_location` or its `bool()` raising, true, false).

`ispkg` and the answers of `==`, `!=` are whatever the ops give; no hypothesis restricts the
objects. -/
def FixUpFreshSteps : Prop :=
  ∀ (S α : Type) (O : Ops α) (F : FixOps S α) (s : S),
  let run := fixUpModule O F s
  -- X1
  (∀ e, F.getM s "__spec__" = .error e → run = (s, .error e)) ∧
  ∀ spec, F.getM s "__spec__" = .ok spec →
  -- X2
  (∀ e, F.getA s spec "loader_state" = .error e → run = (s, .error e)) ∧
  ∀ st0, F.getA s spec "loader_state" = .ok st0 → O.isNone st0 = true →
  -- A1
  (∀ s1 e, F.popOrig s = (s1, .error e) → run = (s1, .error e)) ∧
  ∀ s1 orn, F.popOrig s = (s1, .ok orn) →
  -- A2
  (∀ e, O.truthy orn = .error e → run = (s1, .error e)) ∧
  -- A3
  (O.truthy orn = .ok false →
    run = (s1, .error (assertErr "see PyImport_ImportFrozenModuleObject()"))) ∧
  (O.truthy orn = .ok true →
  -- B1
  (∀ e, HasAttrErr F s1 "__path__" e → run = (s1, .error e)) ∧
  ∀ ispkg, HasAttrM F s1 "__path__" ispkg →
  -- B2
  (∀ e, F.getM s1 "__name__" = .error e → run = (s1, .error e)) ∧
  ∀ nm, F.getM s1 "__name__" = .ok nm →
  -- B3
  (∀ s2 e, F.isFrozenPkg nm s1 = (s2, .error e) → run = (s2, .error e)) ∧
  -- B4
  (∀ s2, F.isFrozenPkg nm s1 = (s2, .ok (!ispkg)) →
    run = (s2, .error (assertErr (if ispkg then "True" else "False")))) ∧
  ∀ s2, F.isFrozenPkg nm s1 = (s2, .ok ispkg) →
  -- C1
  (∀ e, F.getA s2 spec "name" = .error e → run = (s2, .error e)) ∧
  ∀ sn, F.getA s2 spec "name" = .ok sn →
  -- C2
  (∀ s3 e, F.resolve orn sn ispkg s2 = (s3, .error e) → run = (s3, .error e)) ∧
  ∀ s3 fn pd, F.resolve orn sn ispkg s2 = (s3, .ok (fn, pd)) →
  -- C3
  (∀ s4 e, F.setA spec "loader_state" (F.mkState fn orn) s3 = (s4, .error e) →
    run = (s4, .error e)) ∧
  ∀ s4, F.setA spec "loader_state" (F.mkState fn orn) s3 = (s4, .ok ()) →
  -- C4
  (∀ e, F.getA s4 spec "submodule_search_locations" = .error e → run = (s4, .error e)) ∧
  ∀ path, F.getA s4 spec "submodule_search_locations" = .ok path →
  (ispkg = true →
    -- D1
    (∀ s5 e, F.eqB path (F.mkList []) s4 = (s5, .error e) → run = (s5, .error e)) ∧
    -- D2
    (∀ s5, F.eqB path (F.mkList []) s4 = (s5, .ok false) →
      run = (s5, .error (assertErr "~__path__"))) ∧
    ∀ s5, F.eqB path (F.mkList []) s4 = (s5, .ok true) →
      -- D3
      (∀ e, O.truthy pd = .error e → run = (s5, .error e)) ∧
      (O.truthy pd = .ok true →
        -- D4
        (∀ e, F.getA s5 spec "submodule_search_locations" = .error e → run = (s5, .error e)) ∧
        -- D5
        ∀ p2, F.getA s5 spec "submodule_search_locations" = .ok p2 →
          ∀ s6 e, F.insert0 p2 pd s5 = (s6, .error e) → run = (s6, .error e))) ∧
  -- D6
  (ispkg = false → O.isNone path = false → run = (s4, .error (assertErr "~__path__"))) ∧
  ∀ s6, SpecPathFixed O F spec ispkg path pd s4 s6 →
  -- E1
  (∀ e, HasAttrErr F s6 "__file__" e → run = (s6, .error e)) ∧
  -- E2
  (∀ v, F.getM s6 "__file__" = .ok v → run = (s6, .error (assertErr "~module attribute"))) ∧
  ((∃ e, F.getM s6 "__file__" = .error e ∧ e.cls = "AttributeError") →
    -- E3
    (∀ e, O.truthy fn = .error e → run = (s6, .error e)) ∧
    -- E4
    (O.truthy fn = .ok true → ∀ s7 e, F.setM "__file__" fn s6 = (s7, .error e) →
      e.cls ≠ "AttributeError" → run = (s7, .error e))) ∧
  ∀ s7, FileFixed O F fn s6 s7 →
  (ispkg = true →
    -- G1
    (∀ e, F.getM s7 "__path__" = .error e → run = (s7, .error e)) ∧
    ∀ mp, F.getM s7 "__path__" = .ok mp →
      -- G2
      (∀ s8 e, F.neB mp path s7 = (s8, .error e) → run = (s8, .error e)) ∧
      ∀ s8, F.neB mp path s7 = (s8, .ok true) →
        -- G3
        (∀ e, F.getM s8 "__path__" = .error e → run = (s8, .error e)) ∧
        ∀ mp2, F.getM s8 "__path__" = .ok mp2 →
          -- G4
          (∀ s9 e, F.eqB mp2 (F.mkList []) s8 = (s9, .error e) → run = (s9, .error e)) ∧
          (∀ s9, F.eqB mp2 (F.mkList []) s8 = (s9, .ok false) →
            -- G5
            (∀ e, F.getM s9 "__path__" = .error e → run = (s9, .error e)) ∧
            -- G6
            (∀ v, F.getM s9 "__path__" = .ok v →
              run = (s9, .error (assertErr "~module.__path__")))) ∧
          ∀ s9, F.eqB mp2 (F.mkList []) s8 = (s9, .ok true) →
            -- G7
            (∀ e, F.getM s9 "__path__" = .error e → run = (s9, .error e)) ∧
            -- G8
            ∀ mp3, F.getM s9 "__path__" = .ok mp3 →
              ∀ s10 e, F.extend mp3 path s9 = (s10, .error e) → run = (s10, .error e)) ∧
  ∀ s8, ModPathFixed F ispkg path s7 s8 →
  TailRules O F spec s8 run)

/-- The `else` branch of `FrozenImporter._fix_up_module` (the module already fixed up),
`:989-1020`, statement by statement, for stateful and fallible ops (`run` is the call from state
`s`). Each statement and branch, and its clause:

`:992-993`: `spec.submodule_search_locations` raising → propagates [K1]; `ispkg` is `is not None`.
`:995`: `sorted(vars(state)) == ['filename', 'origname']` raising → propagates [K2]; false →
`AssertionError` [K3].
`:996`: `state.origname` raising [K4], its `bool()` raising [K5] → propagates.
`:998-999` (true): `spec.name` raising [K6], `cls._resolve_filename(...)` raising [K7] →
propagates.
`:1000`: `state.filename` raising [K8], `==` raising [K9] → propagates; false → the message
re-reads `state.filename`: raising [K10] → propagates, else `AssertionError` [K11].
`:1001-1004`: `bool(pkgdir)` raising → propagates [K12]; `__path__ == [pkgdir]` (true) or
`== ([] if ispkg else None)` (false) raising [K13] → propagates; false → `AssertionError` [K14].
`:1006-1008` (false): `state.filename` raising [K15] → propagates; not `None` → the message
re-reads it and `AssertionError` [K16]; `__path__ == default` raising [K17] → propagates; false →
`AssertionError` [K18]. Completion [`StateChecked`], `__file__` bound.
`:1010`: `bool(__file__)` raising → propagates [K19].
`:1011-1012` (true): `hasattr(module, '__file__')` raising → propagates [K20]; false →
`AssertionError()` [K21]; `module.__file__ == __file__` raising [K22] → propagates; false → the
message re-reads `module.__file__`: raising [K23], else `AssertionError` [K24].
`:1014` (false): `hasattr` raising [K25] → propagates; true → `AssertionError` [K26].
Completion [`FileChecked`].
`:1016-1017` (package): `hasattr(module, '__path__')` raising [K27]; false → `AssertionError()`
[K28]; `==` raising [K29]; false → the message re-read raising [K30], else `AssertionError` [K31].
`:1019` (module): `hasattr` raising [K32]; true → `AssertionError` [K33]. Completion
[`PathChecked`].
`:1020`: `TailRules`. -/
def FixUpCheckSteps : Prop :=
  ∀ (S α : Type) (O : Ops α) (F : FixOps S α) (s : S) (spec st : α),
  F.getM s "__spec__" = .ok spec → F.getA s spec "loader_state" = .ok st → O.isNone st = false →
  let run := fixUpModule O F s
  -- K1
  (∀ e, F.getA s spec "submodule_search_locations" = .error e → run = (s, .error e)) ∧
  ∀ path, F.getA s spec "submodule_search_locations" = .ok path →
  let dflt := if O.isNone path then O.none else F.mkList []
  -- K2
  (∀ s1 e, F.varsOk st s = (s1, .error e) → run = (s1, .error e)) ∧
  -- K3
  (∀ s1, F.varsOk st s = (s1, .ok false) → run = (s1, .error (assertErr "~"))) ∧
  ∀ s1, F.varsOk st s = (s1, .ok true) →
  -- K4
  (∀ e, F.getA s1 st "origname" = .error e → run = (s1, .error e)) ∧
  ∀ orn, F.getA s1 st "origname" = .ok orn →
  -- K5
  (∀ e, O.truthy orn = .error e → run = (s1, .error e)) ∧
  (O.truthy orn = .ok true →
    -- K6
    (∀ e, F.getA s1 spec "name" = .error e → run = (s1, .error e)) ∧
    ∀ sn, F.getA s1 spec "name" = .ok sn →
    -- K7
    (∀ s2 e, F.resolve orn sn (!O.isNone path) s1 = (s2, .error e) → run = (s2, .error e)) ∧
    ∀ s2 file pd, F.resolve orn sn (!O.isNone path) s1 = (s2, .ok (file, pd)) →
    -- K8
    (∀ e, F.getA s2 st "filename" = .error e → run = (s2, .error e)) ∧
    ∀ fl, F.getA s2 st "filename" = .ok fl →
    -- K9
    (∀ s3 e, F.eqB fl file s2 = (s3, .error e) → run = (s3, .error e)) ∧
    (∀ s3, F.eqB fl file s2 = (s3, .ok false) →
      -- K10
      (∀ e, F.getA s3 st "filename" = .error e → run = (s3, .error e)) ∧
      -- K11
      (∀ v, F.getA s3 st "filename" = .ok v → run = (s3, .error (assertErr "~")))) ∧
    ∀ s3, F.eqB fl file s2 = (s3, .ok true) →
    -- K12
    (∀ e, O.truthy pd = .error e → run = (s3, .error e)) ∧
    ∀ bp, O.truthy pd = .ok bp →
      -- K13
      (∀ s4 e, F.eqB path (if bp then F.mkList [pd] else dflt) s3 = (s4, .error e) →
        run = (s4, .error e)) ∧
      -- K14
      (∀ s4, F.eqB path (if bp then F.mkList [pd] else dflt) s3 = (s4, .ok false) →
        run = (s4, .error (assertErr "~")))) ∧
  (O.truthy orn = .ok false →
    -- K15
    (∀ e, F.getA s1 st "filename" = .error e → run = (s1, .error e)) ∧
    ∀ fl, F.getA s1 st "filename" = .ok fl →
    -- K16
    (O.isNone fl = false → run = (s1, .error (assertErr "~"))) ∧
    (O.isNone fl = true →
      -- K17
      (∀ s4 e, F.eqB path dflt s1 = (s4, .error e) → run = (s4, .error e)) ∧
      -- K18
      (∀ s4, F.eqB path dflt s1 = (s4, .ok false) → run = (s4, .error (assertErr "~"))))) ∧
  ∀ s4 file, StateChecked O F spec st path s1 s4 file →
  -- K19
  (∀ e, O.truthy file = .error e → run = (s4, .error e)) ∧
  (O.truthy file = .ok true →
    -- K20
    (∀ e, HasAttrErr F s4 "__file__" e → run = (s4, .error e)) ∧
    -- K21
    (∀ e, F.getM s4 "__file__" = .error e → e.cls = "AttributeError" →
      run = (s4, .error (assertErr ""))) ∧
    ∀ v, F.getM s4 "__file__" = .ok v →
      -- K22
      (∀ s5 e, F.eqB v file s4 = (s5, .error e) → run = (s5, .error e)) ∧
      (∀ s5, F.eqB v file s4 = (s5, .ok false) →
        -- K23
        (∀ e, F.getM s5 "__file__" = .error e → run = (s5, .error e)) ∧
        -- K24
        (∀ v', F.getM s5 "__file__" = .ok v' → run = (s5, .error (assertErr "~"))))) ∧
  (O.truthy file = .ok false →
    -- K25
    (∀ e, HasAttrErr F s4 "__file__" e → run = (s4, .error e)) ∧
    -- K26
    (∀ v, F.getM s4 "__file__" = .ok v → run = (s4, .error (assertErr "~module attribute")))) ∧
  ∀ s5, FileChecked O F file s4 s5 →
  (O.isNone path = false →
    -- K27
    (∀ e, HasAttrErr F s5 "__path__" e → run = (s5, .error e)) ∧
    -- K28
    (∀ e, F.getM s5 "__path__" = .error e → e.cls = "AttributeError" →
      run = (s5, .error (assertErr ""))) ∧
    ∀ v, F.getM s5 "__path__" = .ok v →
      -- K29
      (∀ s6 e, F.eqB v path s5 = (s6, .error e) → run = (s6, .error e)) ∧
      (∀ s6, F.eqB v path s5 = (s6, .ok false) →
        -- K30
        (∀ e, F.getM s6 "__path__" = .error e → run = (s6, .error e)) ∧
        -- K31
        (∀ v', F.getM s6 "__path__" = .ok v' → run = (s6, .error (assertErr "~"))))) ∧
  (O.isNone path = true →
    -- K32
    (∀ e, HasAttrErr F s5 "__path__" e → run = (s5, .error e)) ∧
    -- K33
    (∀ v, F.getM s5 "__path__" = .ok v → run = (s5, .error (assertErr "~module attribute")))) ∧
  ∀ s6, PathChecked F (!O.isNone path) path s5 s6 →
  TailRules O F spec s6 run

theorem fixUpFreshSteps_proven : FixUpFreshSteps := by
  intro S α O F s
  dsimp only
  refine ⟨fun e h => ?_, fun spec hsp => ⟨fun e h => ?_, fun st0 hst hn =>
    ⟨fun s1 e hp => ?_, fun s1 orn hp => ⟨fun e ho => ?_, fun ho => ?_, fun ho => ?_⟩⟩⟩⟩
  · simp [fixUpModule, fGetM, h]
  · simp [fixUpModule, fGetM, fGetA, hsp, h]
  · simp [fixUpModule, fixUpFresh, fGetM, fGetA, hsp, hst, hn, hp]
  · simp [fixUpModule, fixUpFresh, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho]
  · simp [fixUpModule, fixUpFresh, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho]
  refine ⟨fun e hh => ?_, fun ispkg hh => ?_⟩
  · simp [fixUpModule, fixUpFresh, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho,
      hasAttr_err F hh]
  have hha := hasAttr_of F hh
  refine ⟨fun e hnm => ?_, fun nm hnm => ⟨fun s2 e hfp => ?_, fun s2 hfp => ?_,
    fun s2 hfp => ?_⟩⟩
  · simp [fixUpModule, fixUpFresh, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha, hnm]
  · simp [fixUpModule, fixUpFresh, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha, hnm, hfp]
  · cases ispkg <;>
      simp [fixUpModule, fixUpFresh, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha, hnm, hfp]
  refine ⟨fun e hsn => ?_, fun sn hsn => ⟨fun s3 e hr => ?_, fun s3 fn pd hr =>
    ⟨fun s4 e hset => ?_, fun s4 hset => ⟨fun e hpa => ?_, fun path hpa => ?_⟩⟩⟩⟩
  · simp [fixUpModule, fixUpFresh, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha, hnm, hfp,
      hsn]
  · simp [fixUpModule, fixUpFresh, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha, hnm, hfp,
      hsn, hr]
  · simp [fixUpModule, fixUpFresh, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha, hnm, hfp,
      hsn, hr, hset]
  · simp [fixUpModule, fixUpFresh, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha, hnm, hfp,
      hsn, hr, hset, hpa]
  refine ⟨fun hip => ⟨fun s5 e he => ?_, fun s5 he => ?_, fun s5 he => ⟨fun e hpd => ?_,
    fun hpd => ⟨fun e hp2 => ?_, fun p2 hp2 s6 e hi => ?_⟩⟩⟩, fun hip hpn => ?_,
    fun s6 hsp6 => ?_⟩
  all_goals try subst hip
  · simp [fixUpModule, fixUpFresh, fxSpecPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, he]
  · simp [fixUpModule, fixUpFresh, fxSpecPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, he]
  · simp [fixUpModule, fixUpFresh, fxSpecPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, he, hpd]
  · simp [fixUpModule, fixUpFresh, fxSpecPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, he, hpd, hp2]
  · simp [fixUpModule, fixUpFresh, fxSpecPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, he, hpd, hp2, hi]
  · simp [fixUpModule, fixUpFresh, fxSpecPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, hpn]
  have h6 := fxSpecPath_ok O F hsp6
  refine ⟨fun e hf => ?_, fun v hf => ?_, fun ⟨eA, hfA, hcA⟩ => ⟨fun e hfn => ?_,
    fun hfn s7 e hs hc => ?_⟩, fun s7 hff => ?_⟩
  · simp [fixUpModule, fixUpFresh, fxFile, fAssertNoAttr, fGetM, fGetA, fTruthy, hsp, hst, hn, hp,
      ho, hha, hnm, hfp, hsn, hr, hset, hpa, h6, hasAttr_err F hf]
  · have hh6 : fHasM F "__file__" s6 = (s6, .ok true) := hasAttr_of F (.inl ⟨v, hf, rfl⟩)
    simp [fixUpModule, fixUpFresh, fxFile, fAssertNoAttr, fGetM, fGetA, fTruthy, hsp, hst, hn, hp,
      ho, hha, hnm, hfp, hsn, hr, hset, hpa, h6, hh6, hf]
  · have hh6 : fHasM F "__file__" s6 = (s6, .ok false) := hasAttr_of F (.inr ⟨eA, hfA, hcA, rfl⟩)
    simp [fixUpModule, fixUpFresh, fxFile, fAssertNoAttr, fGetM, fGetA, fTruthy, hsp, hst, hn, hp,
      ho, hha, hnm, hfp, hsn, hr, hset, hpa, h6, hh6, hfn]
  · have hh6 : fHasM F "__file__" s6 = (s6, .ok false) := hasAttr_of F (.inr ⟨eA, hfA, hcA, rfl⟩)
    simp [fixUpModule, fixUpFresh, fxFile, fAssertNoAttr, fSetSwallow, fGetM, fGetA, fTruthy, hsp,
      hst, hn, hp, ho, hha, hnm, hfp, hsn, hr, hset, hpa, h6, hh6, hfn, hs, hc]
  have h7 := fxFile_ok O F hff
  refine ⟨fun hip => ⟨fun e hm => ?_, fun mp hm => ⟨fun s8 e hne => ?_, fun s8 hne =>
    ⟨fun e hm2 => ?_, fun mp2 hm2 => ⟨fun s9 e he => ?_, fun s9 he => ⟨fun e hm3 => ?_,
    fun v hm3 => ?_⟩, fun s9 he => ⟨fun e hm3 => ?_, fun mp3 hm3 s10 e hx => ?_⟩⟩⟩⟩⟩,
    fun s8 hmp => ?_⟩
  all_goals try subst hip
  · simp [fixUpModule, fixUpFresh, fxModPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, h6, h7, hm]
  · simp [fixUpModule, fixUpFresh, fxModPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, h6, h7, hm, hne]
  · simp [fixUpModule, fixUpFresh, fxModPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, h6, h7, hm, hne, hm2]
  · simp [fixUpModule, fixUpFresh, fxModPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, h6, h7, hm, hne, hm2, he]
  · simp [fixUpModule, fixUpFresh, fxModPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, h6, h7, hm, hne, hm2, he, hm3]
  · simp [fixUpModule, fixUpFresh, fxModPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, h6, h7, hm, hne, hm2, he, hm3]
  · simp [fixUpModule, fixUpFresh, fxModPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, h6, h7, hm, hne, hm2, he, hm3]
  · simp [fixUpModule, fixUpFresh, fxModPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha,
      hnm, hfp, hsn, hr, hset, hpa, h6, h7, hm, hne, hm2, he, hm3, hx]
  have h8 := fxModPath_ok F hmp
  have hrun : fixUpModule O F s = fixUpTail O F spec s8 := by
    simp [fixUpModule, fixUpFresh, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho, hha, hnm, hfp,
      hsn, hr, hset, hpa, h6, h7, h8]
  rw [hrun]
  exact tail_rules O F spec s8

theorem fixUpCheckSteps_proven : FixUpCheckSteps := by
  intro S α O F s spec st hsp hst hn
  dsimp only
  refine ⟨fun e h => ?_, fun path hpa => ?_⟩
  · simp [fixUpModule, fixUpCheck, fGetM, fGetA, hsp, hst, hn, h]
  refine ⟨fun s1 e hv => ?_, fun s1 hv => ?_, fun s1 hv => ?_⟩
  · simp [fixUpModule, fixUpCheck, fAssert, fGetM, fGetA, hsp, hst, hn, hpa, hv]
  · simp [fixUpModule, fixUpCheck, fAssert, fGetM, fGetA, hsp, hst, hn, hpa, hv]
  refine ⟨fun e ho => ?_, fun orn ho => ⟨fun e hb => ?_, fun hb => ?_, fun hb => ?_, ?_⟩⟩
  · simp [fixUpModule, fixUpCheck, ckState, fAssert, fGetM, fGetA, hsp, hst, hn, hpa, hv, ho]
  · simp [fixUpModule, fixUpCheck, ckState, fAssert, fGetM, fGetA, fTruthy, hsp, hst, hn, hpa, hv,
      ho, hb]
  · refine ⟨fun e hsn => ?_, fun sn hsn => ⟨fun s2 e hr => ?_, fun s2 file pd hr =>
      ⟨fun e hfl => ?_, fun fl hfl => ⟨fun s3 e he => ?_, fun s3 he => ⟨fun e hfl' => ?_,
      fun v hfl' => ?_⟩, fun s3 he => ⟨fun e hpd => ?_, fun bp hpd =>
      ⟨fun s4 e he2 => ?_, fun s4 he2 => ?_⟩⟩⟩⟩⟩⟩
    all_goals cases hpn : O.isNone path
    all_goals (try cases bp)
    all_goals (try simp [hpn] at hr)
    all_goals (try simp [hpn] at he2)
    all_goals simp [fixUpModule, fixUpCheck, ckState, fAssert, fGetM, fGetA, fTruthy, *]
  · refine ⟨fun e hfl => ?_, fun fl hfl => ⟨fun hfn => ?_, fun hfn => ⟨fun s4 e he => ?_,
      fun s4 he => ?_⟩⟩⟩
    all_goals cases hpn : O.isNone path
    all_goals (try simp [hpn] at he)
    all_goals simp [fixUpModule, fixUpCheck, ckState, fAssert, fGetM, fGetA, fTruthy, *]
  intro s4 file hsc
  have h4 := ckState_ok O F hsc
  refine ⟨fun e hf => ?_, fun hf => ⟨fun e hh => ?_, fun e hm hc => ?_, fun v hm =>
    ⟨fun s5 e he => ?_, fun s5 he => ⟨fun e hm' => ?_, fun v' hm' => ?_⟩⟩⟩,
    fun hf => ⟨fun e hh => ?_, fun v hm => ?_⟩, fun s5 hfc => ?_⟩
  · simp [fixUpModule, fixUpCheck, ckFile, fAssert, fGetM, fGetA, fTruthy, hsp, hst, hn, hpa, hv,
      h4, hf]
  · simp [fixUpModule, fixUpCheck, ckFile, fAssert, fGetM, fGetA, fTruthy, hsp, hst, hn, hpa, hv,
      h4, hf, hasAttr_err F hh]
  · have hh : fHasM F "__file__" s4 = (s4, .ok false) := hasAttr_of F (.inr ⟨e, hm, hc, rfl⟩)
    simp [fixUpModule, fixUpCheck, ckFile, fAssert, fGetM, fGetA, fTruthy, hsp, hst, hn, hpa, hv,
      h4, hf, hh]
  · have hh : fHasM F "__file__" s4 = (s4, .ok true) := hasAttr_of F (.inl ⟨v, hm, rfl⟩)
    simp [fixUpModule, fixUpCheck, ckFile, fAssert, fGetM, fGetA, fTruthy, hsp, hst, hn, hpa, hv,
      h4, hf, hh, hm, he]
  · have hh : fHasM F "__file__" s4 = (s4, .ok true) := hasAttr_of F (.inl ⟨v, hm, rfl⟩)
    simp [fixUpModule, fixUpCheck, ckFile, fAssert, fGetM, fGetA, fTruthy, hsp, hst, hn, hpa, hv,
      h4, hf, hh, hm, he, hm']
  · have hh : fHasM F "__file__" s4 = (s4, .ok true) := hasAttr_of F (.inl ⟨v, hm, rfl⟩)
    simp [fixUpModule, fixUpCheck, ckFile, fAssert, fGetM, fGetA, fTruthy, hsp, hst, hn, hpa, hv,
      h4, hf, hh, hm, he, hm']
  · simp [fixUpModule, fixUpCheck, ckFile, fAssertNoAttr, fAssert, fGetM, fGetA, fTruthy, hsp, hst, hn,
      hpa, hv, h4, hf, hasAttr_err F hh]
  · have hh : fHasM F "__file__" s4 = (s4, .ok true) := hasAttr_of F (.inl ⟨v, hm, rfl⟩)
    simp [fixUpModule, fixUpCheck, ckFile, fAssertNoAttr, fAssert, fGetM, fGetA, fTruthy, hsp, hst, hn,
      hpa, hv, h4, hf, hh, hm]
  have h5 := ckFile_ok O F hfc
  refine ⟨fun hpn => ⟨fun e hh => ?_, fun e hm hc => ?_, fun v hm => ⟨fun s6 e he => ?_,
    fun s6 he => ⟨fun e hm' => ?_, fun v' hm' => ?_⟩⟩⟩, fun hpn => ⟨fun e hh => ?_,
    fun v hm => ?_⟩, fun s6 hpc => ?_⟩
  · simp [fixUpModule, fixUpCheck, ckPath, fAssert, fGetM, fGetA, hsp, hst, hn, hpa, hv, h4, h5,
      hpn, hasAttr_err F hh]
  · have hh : fHasM F "__path__" s5 = (s5, .ok false) := hasAttr_of F (.inr ⟨e, hm, hc, rfl⟩)
    simp [fixUpModule, fixUpCheck, ckPath, fAssert, fGetM, fGetA, hsp, hst, hn, hpa, hv, h4, h5,
      hpn, hh]
  · have hh : fHasM F "__path__" s5 = (s5, .ok true) := hasAttr_of F (.inl ⟨v, hm, rfl⟩)
    simp [fixUpModule, fixUpCheck, ckPath, fAssert, fGetM, fGetA, hsp, hst, hn, hpa, hv, h4, h5,
      hpn, hh, hm, he]
  · have hh : fHasM F "__path__" s5 = (s5, .ok true) := hasAttr_of F (.inl ⟨v, hm, rfl⟩)
    simp [fixUpModule, fixUpCheck, ckPath, fAssert, fGetM, fGetA, hsp, hst, hn, hpa, hv, h4, h5,
      hpn, hh, hm, he, hm']
  · have hh : fHasM F "__path__" s5 = (s5, .ok true) := hasAttr_of F (.inl ⟨v, hm, rfl⟩)
    simp [fixUpModule, fixUpCheck, ckPath, fAssert, fGetM, fGetA, hsp, hst, hn, hpa, hv, h4, h5,
      hpn, hh, hm, he, hm']
  · simp [fixUpModule, fixUpCheck, ckPath, fAssertNoAttr, fAssert, fGetM, fGetA, hsp, hst, hn, hpa, hv, h4,
      h5, hpn, hasAttr_err F hh]
  · have hh : fHasM F "__path__" s5 = (s5, .ok true) := hasAttr_of F (.inl ⟨v, hm, rfl⟩)
    simp [fixUpModule, fixUpCheck, ckPath, fAssertNoAttr, fAssert, fGetM, fGetA, hsp, hst, hn, hpa, hv, h4,
      h5, hpn, hh, hm]
  have h6 := ckPath_ok F hpc
  have hrun : fixUpModule O F s = fixUpTail O F spec s6 := by
    simp [fixUpModule, fixUpCheck, fAssert, fGetM, fGetA, hsp, hst, hn, hpa, hv, h4, h5, h6]
  rw [hrun]
  exact tail_rules O F spec s6

/-- `FrozenImporter._fix_up_module`: the earlier rules (`FixUpModuleRules`) and every statement
of both branches (`FixUpFreshSteps`, `FixUpCheckSteps`). -/
def FixUpModuleAll : Prop := FixUpModuleRules ∧ FixUpFreshSteps ∧ FixUpCheckSteps

theorem fixUpModuleAll_proven : FixUpModuleAll :=
  ⟨fixUpModuleRules_proven, fixUpFreshSteps_proven, fixUpCheckSteps_proven⟩

end PyLean.ImportSys.Spec
