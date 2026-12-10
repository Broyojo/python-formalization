import PyLean.ImportSys.ResKnot
import PyLean.ImportSys.ResReaders

/-!
Argument binding (`initialize_locals`, `Python/ceval.c:1738-1959`) of the `importlib.resources`
functions whose calls the model binds: `_io_wrapper(file, mode='r', *args, **kwargs)`,
`SpecPath.open`/`ChildPath.open`/`ResourceHandle.open(self, mode='r', *args, **kwargs)`,
`TraversableResourcesLoader.get_resource_reader(self, name)`, `SpecPath.__init__(self, spec,
reader)`, `ChildPath.__init__(self, reader, name)`, `ResourceHandle.__init__(self, parent, name)`
and `_tempfile(reader, suffix='', *, _os_remove=os.remove)`. The rules are stated for every
argument list and every keyword list (whose names are distinct, as every call's are), then
instantiated with the exact messages CPython 3.15.2 prints.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O : Type}

@[simp] theorem sigXMode_pos (qn x : String) :
    (sigXMode qn x : Sig O).pos = [(x, none), ("mode", some (.str (u "r")))] := rfl
@[simp] theorem sigXMode_kwonly (qn x : String) : (sigXMode qn x : Sig O).kwonly = [] := rfl
@[simp] theorem sigXMode_varargs (qn x : String) : (sigXMode qn x : Sig O).varargs = true := rfl
@[simp] theorem sigXMode_varkw (qn x : String) : (sigXMode qn x : Sig O).varkw = true := rfl
@[simp] theorem sigXMode_qn (qn x : String) : (sigXMode qn x : Sig O).qn = qn := rfl

@[simp] theorem sigInit2_pos (qn a b : String) :
    (sigInit2 qn a b : Sig O).pos = [("self", none), (a, none), (b, none)] := rfl
@[simp] theorem sigInit2_kwonly (qn a b : String) : (sigInit2 qn a b : Sig O).kwonly = [] := rfl
@[simp] theorem sigInit2_varargs (qn a b : String) : (sigInit2 qn a b : Sig O).varargs = false := rfl
@[simp] theorem sigInit2_varkw (qn a b : String) : (sigInit2 qn a b : Sig O).varkw = false := rfl
@[simp] theorem sigInit2_qn (qn a b : String) : (sigInit2 qn a b : Sig O).qn = qn := rfl

/-- The keywords of a call name neither `x` nor `mode`. -/
def KwFree (x : String) (kw : List (String × V O)) : Prop := ∀ p ∈ kw, p.1 ≠ x ∧ p.1 ≠ "mode"

theorem posOf_two {k a b : String} (ha : k ≠ a) (hb : k ≠ b) : posOf k [a, b] = none := by
  simp [posOf, Ne.symm ha, Ne.symm hb]

/-- Keywords naming no parameter go to `**kwargs` in order and leave the slots alone. -/
theorem kwLoop_pass (sg : Sig O) (names : List String) (hv : sg.varkw = true) :
    ∀ (kw : List (String × V O)), (∀ p ∈ kw, posOf p.1 names = none) →
    ∀ slots acc, kwLoop sg names slots acc kw = .ok (slots, acc ++ kw)
  | [], _, slots, acc => by simp [kwLoop]
  | (k, v) :: rest, h, slots, acc => by
    have hk : posOf k names = none := h (k, v) (by simp)
    have ih := kwLoop_pass sg names hv rest (fun p hp => h p (by simp [hp])) slots (acc ++ [(k, v)])
    simp [kwLoop, hk, hv, ih]

theorem kwLoop_append (sg : Sig O) (names : List String) (hv : sg.varkw = true) :
    ∀ (kw1 kw2 : List (String × V O)), (∀ p ∈ kw1, posOf p.1 names = none) →
    ∀ slots acc, kwLoop sg names slots acc (kw1 ++ kw2) = kwLoop sg names slots (acc ++ kw1) kw2
  | [], kw2, _, slots, acc => by simp
  | (k, v) :: rest, kw2, h, slots, acc => by
    have hk : posOf k names = none := h (k, v) (by simp)
    have ih := kwLoop_append sg names hv rest kw2 (fun p hp => h p (by simp [hp])) slots (acc ++ [(k, v)])
    simp [kwLoop, hk, hv, ih]

theorem kwFree_pos {x : String} {kw : List (String × V O)} (h : KwFree x kw) :
    ∀ p ∈ kw, posOf p.1 [x, "mode"] = none :=
  fun p hp => posOf_two (h p hp).1 (h p hp).2

/-- Binding `def f(x, mode='r', *args, **kwargs)`. Branches of `initialize_locals` for this
signature, each with its clause (`kw`, `kw1`, `kw2` name neither parameter):
1. two or more positional arguments: `x`, `mode`, the rest to `*args`, the keywords to
   `**kwargs`;
2. one positional argument: `mode` is the default `'r'`;
3. one positional argument and the keyword `mode`: that value, removed from `**kwargs`;
4. two positional arguments and the keyword `mode`: "got multiple values for argument 'mode'";
5. `x` positional and as a keyword: "got multiple values for argument 'x'";
6. no positional argument and `x` as a keyword: bound by name, `mode` the default;
7. neither: "missing 1 required positional argument: 'x'". -/
def XModeBindRules : Prop :=
  ∀ (qn x : String), x ≠ "mode" →
  ∀ (a m v : V O) (rest : List (V O)) (kw kw1 kw2 : List (String × V O)),
  KwFree x kw → KwFree x kw1 → KwFree x kw2 →
  bindArgs (sigXMode qn x) (a :: m :: rest) kw = .ok ⟨[a, m], rest, [], kw⟩ ∧
  bindArgs (sigXMode qn x) [a] kw = .ok ⟨[a, .str (u "r")], [], [], kw⟩ ∧
  bindArgs (sigXMode qn x) [a] (kw1 ++ ("mode", m) :: kw2) = .ok ⟨[a, m], [], [], kw1 ++ kw2⟩ ∧
  bindArgs (sigXMode qn x) (a :: m :: rest) (kw1 ++ ("mode", v) :: kw2) =
    .error (multipleE qn "mode") ∧
  bindArgs (sigXMode qn x) (a :: rest) (kw1 ++ (x, v) :: kw2) = .error (multipleE qn x) ∧
  bindArgs (sigXMode qn x) [] (kw1 ++ (x, a) :: kw2) = .ok ⟨[a, .str (u "r")], [], [], kw1 ++ kw2⟩ ∧
  bindArgs (sigXMode qn x) [] kw = .error (missingE qn "positional" [x])

theorem xModeBindRules_proven : XModeBindRules (O := O) := by
  intro qn x hx a m v rest kw kw1 kw2 hk hk1 hk2
  have p := kwFree_pos hk
  have p1 := kwFree_pos hk1
  have p2 := kwFree_pos hk2
  have hm : posOf "mode" [x, "mode"] = some 1 := by simp [posOf, hx]
  have hxx : posOf x [x, "mode"] = some 0 := by simp [posOf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bindArgs, kwLoop_pass (sigXMode qn x) [x, "mode"] rfl kw p]
  · simp [bindArgs, kwLoop_pass (sigXMode qn x) [x, "mode"] rfl kw p]
  · simp [bindArgs, kwLoop_append (sigXMode qn x) [x, "mode"] rfl kw1 _ p1, kwLoop, hm,
      kwLoop_pass (sigXMode qn x) [x, "mode"] rfl kw2 p2]
  · simp [bindArgs, kwLoop_append (sigXMode qn x) [x, "mode"] rfl kw1 _ p1, kwLoop, hm]
  · cases rest <;>
      simp [bindArgs, kwLoop_append (sigXMode qn x) [x, "mode"] rfl kw1 _ p1, kwLoop, hxx]
  · simp [bindArgs, kwLoop_append (sigXMode qn x) [x, "mode"] rfl kw1 _ p1, kwLoop, hxx,
      kwLoop_pass (sigXMode qn x) [x, "mode"] rfl kw2 p2]
  · simp [bindArgs, kwLoop_pass (sigXMode qn x) [x, "mode"] rfl kw p]

section
variable {qn x : String} (hx : x ≠ "mode") (a m v : V O) (rest : List (V O))
  {kw kw1 kw2 : List (String × V O)} (hk : KwFree x kw) (hk1 : KwFree x kw1) (hk2 : KwFree x kw2)
include hx hk

theorem bindXMode_two : bindArgs (sigXMode qn x) (a :: m :: rest) kw = .ok ⟨[a, m], rest, [], kw⟩ :=
  (xModeBindRules_proven qn x hx a m m rest kw kw kw hk hk hk).1
theorem bindXMode_one : bindArgs (sigXMode qn x) [a] kw = .ok ⟨[a, .str (u "r")], [], [], kw⟩ :=
  (xModeBindRules_proven qn x hx a a a [] kw kw kw hk hk hk).2.1
theorem bindXMode_none : bindArgs (sigXMode qn x) [] kw = .error (missingE qn "positional" [x]) :=
  (xModeBindRules_proven qn x hx .none .none .none [] kw kw kw hk hk hk).2.2.2.2.2.2
omit hk
include hk1 hk2
theorem bindXMode_kwmode :
    bindArgs (sigXMode qn x) [a] (kw1 ++ ("mode", m) :: kw2) = .ok ⟨[a, m], [], [], kw1 ++ kw2⟩ :=
  (xModeBindRules_proven qn x hx a m m [] kw1 kw1 kw2 hk1 hk1 hk2).2.2.1
theorem bindXMode_dupmode :
    bindArgs (sigXMode qn x) (a :: m :: rest) (kw1 ++ ("mode", v) :: kw2) = .error (multipleE qn "mode") :=
  (xModeBindRules_proven qn x hx a m v rest kw1 kw1 kw2 hk1 hk1 hk2).2.2.2.1
theorem bindXMode_dupx :
    bindArgs (sigXMode qn x) (a :: rest) (kw1 ++ (x, v) :: kw2) = .error (multipleE qn x) :=
  (xModeBindRules_proven qn x hx a v v rest kw1 kw1 kw2 hk1 hk1 hk2).2.2.2.2.1
theorem bindXMode_kwx :
    bindArgs (sigXMode qn x) [] (kw1 ++ (x, a) :: kw2) = .ok ⟨[a, .str (u "r")], [], [], kw1 ++ kw2⟩ :=
  (xModeBindRules_proven qn x hx a a a [] kw1 kw1 kw2 hk1 hk1 hk2).2.2.2.2.2.1
end

/-- Binding `def __init__(self, a, b)` (called with `self` first). Branches, each with its
clause (`k` names no parameter):
1. three positional arguments and no keyword: bound in order;
2. `b` by keyword, or both `a` and `b` by keyword in either order: bound by name;
3. `a` by keyword when it is also positional: "got multiple values for argument 'a'";
4. a first keyword naming no parameter: "got an unexpected keyword argument" (with
   `_Py_CalculateSuggestions`' suggestion);
5. four or more positional arguments: "takes 3 positional arguments but n were given";
6. `self` alone: "missing 2 required positional arguments: 'a' and 'b'"; `self, x`: "missing 1
   required positional argument: 'b'". -/
def Init2BindRules : Prop :=
  ∀ (qn a b : String), a ≠ "self" → b ≠ "self" → a ≠ b →
  ∀ (z x y w : V O) (rest : List (V O)) (k : String) (kw : List (String × V O)),
  bindArgs (sigInit2 qn a b) [z, x, y] [] = .ok ⟨[z, x, y], [], [], []⟩ ∧
  bindArgs (sigInit2 qn a b) [z, x] [(b, y)] = .ok ⟨[z, x, y], [], [], []⟩ ∧
  bindArgs (sigInit2 qn a b) [z] [(a, x), (b, y)] = .ok ⟨[z, x, y], [], [], []⟩ ∧
  bindArgs (sigInit2 qn a b) [z] [(b, y), (a, x)] = .ok ⟨[z, x, y], [], [], []⟩ ∧
  bindArgs (sigInit2 qn a b) [z, x] ((a, y) :: kw) = .error (multipleE qn a) ∧
  (k ≠ "self" → k ≠ a → k ≠ b → ∀ args : List (V O),
    bindArgs (sigInit2 qn a b) args ((k, w) :: kw) =
      .error (unexpectedE qn k (pySuggest ["self", a, b] k))) ∧
  bindArgs (sigInit2 qn a b) (z :: x :: y :: w :: rest) [] =
    .error (tooManyE (sigInit2 qn a b) (rest.length + 4) 0) ∧
  bindArgs (sigInit2 qn a b) [z] [] = .error (missingE qn "positional" [a, b]) ∧
  bindArgs (sigInit2 qn a b) [z, x] [] = .error (missingE qn "positional" [b])

theorem init2BindRules_proven : Init2BindRules (O := O) := by
  intro qn a b ha hb hab z x y w rest k kw
  have pa : posOf a ["self", a, b] = some 1 := by simp [posOf, Ne.symm ha]
  have pb : posOf b ["self", a, b] = some 2 := by simp [posOf, Ne.symm hb, hab]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h1 h2 h3 args => ?_, ?_, ?_, ?_⟩
  · simp [bindArgs, kwLoop]
  · simp [bindArgs, kwLoop, pb]
  · simp [bindArgs, kwLoop, pa, pb]
  · simp [bindArgs, kwLoop, pa, pb]
  · simp [bindArgs, kwLoop, pa]
  · have pk : posOf k ["self", a, b] = none := by
      simp [posOf, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    simp [bindArgs, kwLoop, pk]
  · simp [bindArgs, kwLoop]
  · simp [bindArgs, kwLoop]
  · simp [bindArgs, kwLoop]


/-! ### The bound functions, with CPython's messages -/

/-- `_io_wrapper(*args, **kwargs)` (`_adapters.py:32`), binding then the body: the clauses of
`XModeBindRules` with `x = file`, as calls (a binding error leaves the state unchanged, nothing
of the body runs). -/
def IoWrapperCallRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (file m v : V O) (rest : List (V O))
    (kw kw1 kw2 : List (String × V O)) (s : S),
  KwFree "file" kw → KwFree "file" kw1 → KwFree "file" kw2 →
  ioWrapperCall d X (file :: m :: rest) kw s = ioWrapper d X file m rest kw s ∧
  ioWrapperCall d X [file] kw s = ioWrapper d X file (.str (u "r")) [] kw s ∧
  ioWrapperCall d X [file] (kw1 ++ ("mode", m) :: kw2) s = ioWrapper d X file m [] (kw1 ++ kw2) s ∧
  ioWrapperCall d X (file :: m :: rest) (kw1 ++ ("mode", v) :: kw2) s =
    (s, .error (mkE "TypeError" "_io_wrapper() got multiple values for argument 'mode'")) ∧
  ioWrapperCall d X (file :: rest) (kw1 ++ ("file", v) :: kw2) s =
    (s, .error (mkE "TypeError" "_io_wrapper() got multiple values for argument 'file'")) ∧
  ioWrapperCall d X [] (kw1 ++ ("file", file) :: kw2) s =
    ioWrapper d X file (.str (u "r")) [] (kw1 ++ kw2) s ∧
  ioWrapperCall d X [] kw s =
    (s, .error (mkE "TypeError" "_io_wrapper() missing 1 required positional argument: 'file'"))

theorem ioWrapperCallRules_proven : IoWrapperCallRules (S := S) (O := O) := by
  intro d X file m v rest kw kw1 kw2 s hk hk1 hk2
  have hx : "file" ≠ "mode" := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ioWrapperCall, callBound, bindXMode_two hx file m rest hk]
  · simp [ioWrapperCall, callBound, bindXMode_one hx file hk]
  · simp [ioWrapperCall, callBound, bindXMode_kwmode hx file m hk1 hk2]
  · simp [ioWrapperCall, callBound, bindXMode_dupmode hx file m v rest hk1 hk2, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE]; all_goals congr 1
  · simp [ioWrapperCall, callBound, bindXMode_dupx hx file v rest hk1 hk2, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE]; all_goals congr 1
  · simp [ioWrapperCall, callBound, bindXMode_kwx hx file hk1 hk2]
  · simp [ioWrapperCall, callBound, bindXMode_none hx hk, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE]; all_goals congr 1

/-- `SpecPath.open` and `ChildPath.open` (`def open(self, mode='r', *args, **kwargs)`,
`_adapters.py:78`, `:107`) called as bound methods through `knot`: binding, then the body
(`specOpen`/`childOpen`, `SpecPathRules`/`ChildPathRules`). For each class: no argument: mode
`'r'`; a positional mode and more: mode and `*args`; the keyword `mode`: that mode; a positional
mode and the keyword `mode`: "got multiple values for argument 'mode'" with nothing called (the
reader's `open_resource` not looked up); the keyword `self`: "got multiple values for argument
'self'". `kw`, `kw1`, `kw2` name neither `self` nor `mode`. -/
def KnotOpenRules : Prop :=
  ∀ (X : OExt S O) (T : Ext S O) (n : Nat) (sp r nm m v : V O) (rest : List (V O))
    (kw kw1 kw2 : List (String × V O)) (s : S),
  KwFree "self" kw → KwFree "self" kw1 → KwFree "self" kw2 →
  ((knot X T (n + 1)).call (.bound (.specPath sp r) "open") [] kw s =
      specOpen (knot X T n) T r (.str (u "r")) [] kw s ∧
   (knot X T (n + 1)).call (.bound (.specPath sp r) "open") (m :: rest) kw s =
      specOpen (knot X T n) T r m rest kw s ∧
   (knot X T (n + 1)).call (.bound (.specPath sp r) "open") [] (kw1 ++ ("mode", m) :: kw2) s =
      specOpen (knot X T n) T r m [] (kw1 ++ kw2) s ∧
   (knot X T (n + 1)).call (.bound (.specPath sp r) "open") (m :: rest) (kw1 ++ ("mode", v) :: kw2) s =
      (s, .error (mkE "TypeError" "CompatibilityFiles.SpecPath.open() got multiple values for argument 'mode'")) ∧
   (knot X T (n + 1)).call (.bound (.specPath sp r) "open") rest (kw1 ++ ("self", v) :: kw2) s =
      (s, .error (mkE "TypeError" "CompatibilityFiles.SpecPath.open() got multiple values for argument 'self'"))) ∧
  ((knot X T (n + 1)).call (.bound (.child r nm) "open") [] kw s =
      childOpen (knot X T n) T r nm (.str (u "r")) [] kw s ∧
   (knot X T (n + 1)).call (.bound (.child r nm) "open") (m :: rest) kw s =
      childOpen (knot X T n) T r nm m rest kw s ∧
   (knot X T (n + 1)).call (.bound (.child r nm) "open") [] (kw1 ++ ("mode", m) :: kw2) s =
      childOpen (knot X T n) T r nm m [] (kw1 ++ kw2) s ∧
   (knot X T (n + 1)).call (.bound (.child r nm) "open") (m :: rest) (kw1 ++ ("mode", v) :: kw2) s =
      (s, .error (mkE "TypeError" "CompatibilityFiles.ChildPath.open() got multiple values for argument 'mode'")) ∧
   (knot X T (n + 1)).call (.bound (.child r nm) "open") rest (kw1 ++ ("self", v) :: kw2) s =
      (s, .error (mkE "TypeError" "CompatibilityFiles.ChildPath.open() got multiple values for argument 'self'")))

theorem knotOpenRules_proven : KnotOpenRules (S := S) (O := O) := by
  intro X T n sp r nm m v rest kw kw1 kw2 s hk hk1 hk2
  have hx : "self" ≠ "mode" := by decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [knot, knotCall, knotCall1, callBound, bindXMode_one hx _ hk]
  · simp [knot, knotCall, knotCall1, callBound, bindXMode_two hx _ m rest hk]
  · simp [knot, knotCall, knotCall1, callBound, bindXMode_kwmode hx _ m hk1 hk2]
  · simp [knot, knotCall, knotCall1, callBound, bindXMode_dupmode hx _ m v rest hk1 hk2, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE]; all_goals congr 1
  · simp [knot, knotCall, knotCall1, callBound, bindXMode_dupx hx _ v rest hk1 hk2, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE]; all_goals congr 1
  · simp [knot, knotCall, knotCall1, callBound, bindXMode_one hx _ hk]
  · simp [knot, knotCall, knotCall1, callBound, bindXMode_two hx _ m rest hk]
  · simp [knot, knotCall, knotCall1, callBound, bindXMode_kwmode hx _ m hk1 hk2]
  · simp [knot, knotCall, knotCall1, callBound, bindXMode_dupmode hx _ m v rest hk1 hk2, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE]; all_goals congr 1
  · simp [knot, knotCall, knotCall1, callBound, bindXMode_dupx hx _ v rest hk1 hk2, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE]; all_goals congr 1

/-- `TraversableResourcesLoader.get_resource_reader` (`def get_resource_reader(self, name)`,
`_adapters.py:28`) called as a bound method through `knot`. Branches of the binding, each with its
clause: one positional argument, or `name=` alone: the body with that name; a positional name
and `name=`: "got multiple values for argument 'name'"; a first keyword naming no parameter:
"got an unexpected keyword argument" with `_Py_CalculateSuggestions`' suggestion among `self`,
`name` (`x`: none; `nme`: `name`); two positional arguments: "takes 2 positional arguments but
3 were given"; none: "missing 1 required positional argument: 'name'". -/
def GrrBindRules : Prop :=
  ∀ (X : OExt S O) (T : Ext S O) (n : Nat) (sp nm v : V O) (kw : List (String × V O)) (s : S),
  let f : V O := .bound (.trl sp) "get_resource_reader"
  (knot X T (n + 1)).call f [nm] [] s = trlGetResourceReader (knot X T n) sp nm s ∧
  (knot X T (n + 1)).call f [] [("name", nm)] s = trlGetResourceReader (knot X T n) sp nm s ∧
  (knot X T (n + 1)).call f [nm] (("name", v) :: kw) s = (s, .error (mkE "TypeError"
    "TraversableResourcesLoader.get_resource_reader() got multiple values for argument 'name'")) ∧
  (∀ (k : String) (args : List (V O)), k ≠ "self" → k ≠ "name" →
    (knot X T (n + 1)).call f args ((k, v) :: kw) s = (s, .error
      (unexpectedE "TraversableResourcesLoader.get_resource_reader" k (pySuggest ["self", "name"] k)))) ∧
  (knot X T (n + 1)).call f [nm, v] [] s = (s, .error (mkE "TypeError"
    "TraversableResourcesLoader.get_resource_reader() takes 2 positional arguments but 3 were given")) ∧
  (knot X T (n + 1)).call f [] [] s = (s, .error (mkE "TypeError"
    "TraversableResourcesLoader.get_resource_reader() missing 1 required positional argument: 'name'"))

theorem grrBindRules_proven : GrrBindRules (S := S) (O := O) := by
  intro X T n sp nm v kw s
  simp only
  refine ⟨?_, ?_, ?_, fun k args h1 h2 => ?_, ?_, ?_⟩
  · simp [knot, knotCall, knotCall1, callBound, bindArgs, sigGRR, kwLoop]
  · simp [knot, knotCall, knotCall1, callBound, bindArgs, sigGRR, kwLoop, posOf]
  · simp [knot, knotCall, knotCall1, callBound, bindArgs, sigGRR, kwLoop, posOf, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE, sigInit2, sigXMode]; all_goals congr 1
  · have pk : posOf k ["self", "name"] = none := by simp [posOf, Ne.symm h1, Ne.symm h2]
    simp [knot, knotCall, knotCall1, callBound, bindArgs, sigGRR, kwLoop, pk]
  · simp [knot, knotCall, knotCall1, callBound, bindArgs, sigGRR, kwLoop, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE, sigInit2, sigXMode]; all_goals congr 1
  · simp [knot, knotCall, knotCall1, callBound, bindArgs, sigGRR, kwLoop, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE, sigInit2, sigXMode]; all_goals congr 1

/-- `CompatibilityFiles.SpecPath.__init__(self, spec, reader)` (`_adapters.py:52-54`) and
`ChildPath.__init__(self, reader, name)` (`:87-89`): the class call binds the arguments, then
the two stores. Clauses: bound positionally or by keyword (in either order), each argument lands
in its own field, read back through attribute lookup (`_spec`, `_reader`; `_reader`, `_name`
and the property `name`); a missing or surplus argument is the `TypeError` CPython prints. -/
def PathInitRules : Prop :=
  ∀ (X : OExt S O) (T : Ext S O) (n : Nat) (sp r nm v : V O) (s : S),
  specPathNew [sp, r] [] s = (s, .ok (.specPath sp r)) ∧
  specPathNew [sp] [("reader", r)] s = (s, .ok (.specPath sp r)) ∧
  specPathNew [] [("reader", r), ("spec", sp)] s = (s, .ok (.specPath sp r)) ∧
  (knot X T (n + 1)).getattr (.specPath sp r) "_spec" s = (s, .ok sp) ∧
  (knot X T (n + 1)).getattr (.specPath sp r) "_reader" s = (s, .ok r) ∧
  specPathNew [sp] [] s = (s, .error (mkE "TypeError"
    "CompatibilityFiles.SpecPath.__init__() missing 1 required positional argument: 'reader'")) ∧
  specPathNew (O := O) [] [] s = (s, .error (mkE "TypeError"
    "CompatibilityFiles.SpecPath.__init__() missing 2 required positional arguments: 'spec' and 'reader'")) ∧
  specPathNew [sp, r, v] [] s = (s, .error (mkE "TypeError"
    "CompatibilityFiles.SpecPath.__init__() takes 3 positional arguments but 4 were given")) ∧
  childPathNew [r, nm] [] s = (s, .ok (.child r nm)) ∧
  childPathNew [r] [("name", nm)] s = (s, .ok (.child r nm)) ∧
  childPathNew [] [("name", nm), ("reader", r)] s = (s, .ok (.child r nm)) ∧
  (knot X T (n + 1)).getattr (.child r nm) "_reader" s = (s, .ok r) ∧
  (knot X T (n + 1)).getattr (.child r nm) "_name" s = (s, .ok nm) ∧
  (knot X T (n + 1)).getattr (.child r nm) "name" s = (s, .ok nm) ∧
  childPathNew [r] [] s = (s, .error (mkE "TypeError"
    "CompatibilityFiles.ChildPath.__init__() missing 1 required positional argument: 'name'")) ∧
  childPathNew [r, nm] [("reader", v)] s = (s, .error (mkE "TypeError"
    "CompatibilityFiles.ChildPath.__init__() got multiple values for argument 'reader'"))

theorem pathInitRules_proven : PathInitRules (S := S) (O := O) := by
  intro X T n sp r nm v s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [specPathNew, childPathNew, callBound, bindArgs, kwLoop, posOf, sigInit2, missingE,
    fmtNames, tooManyE, multipleE, mkE, knot, knotGetattr]
  all_goals congr 1

/-- `ResourceHandle.__init__(self, parent, name)` (`simple.py:78-80`) on a concrete subclass
`qn`, and `ResourceHandle.open` (`def open(self, mode='r', *args, **kwargs)`, `:88`). Branches
of `__init__`, each with its clause: the binding (positional or keyword; a missing or surplus
argument is CPython's `TypeError`, before any store); `self.parent = parent` first, then
`self.name = name`, each through the class's slot for that name: an instance-`__dict__` store,
a data descriptor's `__set__` (its exception propagates and stops `__init__`), or a property
without a setter (as `Traversable.name` is, `abc.py:161-163`, when a subclass overrides it with
a getter only): `AttributeError("property 'name' of 'C' object has no setter")`. `open`'s binding
as `XModeBindRules` with `self`: `mode` defaults to `'r'`. -/
def RhRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (qn : String) (ps ns : SetSlot S O) (p nm m v : V O)
    (rest : List (V O)) (fp fn : V O → R S O Unit) (kw kw1 kw2 : List (String × V O)) (s : S),
  rhInit qn .dict .dict [p, nm] [] s = (s, .ok (.resHandle p nm)) ∧
  rhInit qn .dict .dict [p] [("name", nm)] s = (s, .ok (.resHandle p nm)) ∧
  rhInit qn .dict .dict [] [("name", nm), ("parent", p)] s = (s, .ok (.resHandle p nm)) ∧
  rhInit qn .dict (.roProp (some "name")) [p, nm] [] s =
    (s, .error (noSetterE (some "name") qn)) ∧
  rhInit "RH3" .dict (.roProp (some "name")) [p, nm] [] s =
    (s, .error (mkE "AttributeError" "property 'name' of 'RH3' object has no setter")) ∧
  rhInit qn .dict (.desc fn) [p, nm] [] s = (match fn nm s with
    | (s1, .ok ()) => (s1, .ok (.resHandle p nm))
    | (s1, .error e) => (s1, .error e)) ∧
  rhInit qn (.desc fp) (.desc fn) [p, nm] [] s = (match fp p s with
    | (s1, .ok ()) => match fn nm s1 with
      | (s2, .ok ()) => (s2, .ok (.resHandle p nm))
      | (s2, .error e) => (s2, .error e)
    | (s1, .error e) => (s1, .error e)) ∧
  rhInit qn ps ns [p] [] s = (s, .error (mkE "TypeError"
    "ResourceHandle.__init__() missing 1 required positional argument: 'name'")) ∧
  rhInit qn ps ns [p, nm, v] [] s = (s, .error (mkE "TypeError"
    "ResourceHandle.__init__() takes 3 positional arguments but 4 were given")) ∧
  (KwFree "self" kw → KwFree "self" kw1 → KwFree "self" kw2 →
    rhOpenCall d X p nm [] kw s = rhOpen d X p nm (.str (u "r")) [] kw s ∧
    rhOpenCall d X p nm (m :: rest) kw s = rhOpen d X p nm m rest kw s ∧
    rhOpenCall d X p nm [] (kw1 ++ ("mode", m) :: kw2) s = rhOpen d X p nm m [] (kw1 ++ kw2) s ∧
    rhOpenCall d X p nm (m :: rest) (kw1 ++ ("mode", v) :: kw2) s =
      (s, .error (mkE "TypeError" "ResourceHandle.open() got multiple values for argument 'mode'")))

theorem rhRules_proven : RhRules (S := S) (O := O) := by
  intro d X qn ps ns p nm m v rest fp fn kw kw1 kw2 s
  have hx : "self" ≠ "mode" := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hk hk1 hk2 => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [rhInit, callBound, bindArgs, kwLoop, setAttrSlot]
  · simp [rhInit, callBound, bindArgs, kwLoop, posOf, setAttrSlot]
  · simp [rhInit, callBound, bindArgs, kwLoop, posOf, setAttrSlot]
  · simp [rhInit, callBound, bindArgs, kwLoop, setAttrSlot, noSetterE]
  · simp [rhInit, callBound, bindArgs, kwLoop, setAttrSlot, noSetterE, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE, sigInit2, sigXMode]; all_goals congr 1
  · rcases h2 : fn nm s with ⟨s2, e | ⟨⟩⟩ <;> simp [rhInit, callBound, bindArgs, kwLoop, setAttrSlot, h2]
  · rcases h1 : fp p s with ⟨s1, e | ⟨⟩⟩
    · simp [rhInit, callBound, bindArgs, kwLoop, setAttrSlot, h1]
    · rcases h2 : fn nm s1 with ⟨s2, e | ⟨⟩⟩ <;>
        simp [rhInit, callBound, bindArgs, kwLoop, setAttrSlot, h1, h2]
  · simp [rhInit, callBound, bindArgs, kwLoop, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE, sigInit2, sigXMode]; all_goals congr 1
  · simp [rhInit, callBound, bindArgs, kwLoop, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE, sigInit2, sigXMode]; all_goals congr 1
  · simp [rhOpenCall, callBound, bindXMode_one hx _ hk]
  · simp [rhOpenCall, callBound, bindXMode_two hx _ m rest hk]
  · simp [rhOpenCall, callBound, bindXMode_kwmode hx _ m hk1 hk2]
  · simp [rhOpenCall, callBound, bindXMode_dupmode hx _ m v rest hk1 hk2, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE]; all_goals congr 1

/-- `_tempfile(*args, **kwargs)` (`def _tempfile(reader, suffix='', *, _os_remove=os.remove)`,
`_common.py:102-109`), as the `with` statement calls it. Branches of the binding, each with its
clause: `suffix` omitted is `''`; given positionally or by keyword it is used; `_os_remove`
omitted is `os.remove` (`X.osRemove`), given by keyword it is the one called in the `finally`;
no argument: "missing 1 required positional argument: 'reader'"; three positional arguments:
"takes from 1 to 2 positional arguments but 3 were given" (with "(and 1 keyword-only argument)"
when `_os_remove` is given too); `reader` twice: "got multiple values for argument 'reader'"; a
first keyword naming no parameter: "got an unexpected keyword argument" with the suggestion. In
every error case nothing is created (`mkstemp` not called, the state unchanged). -/
def TempfileCallRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (r sfx f v : V O) (body : V O → R S O (V O))
    (kw : List (String × V O)) (s : S),
  tempfileCall d X [r] [] body s = tempfileRun d X r (.str []) X.osRemove body s ∧
  tempfileCall d X [r, sfx] [] body s = tempfileRun d X r sfx X.osRemove body s ∧
  tempfileCall d X [r] [("suffix", sfx)] body s = tempfileRun d X r sfx X.osRemove body s ∧
  tempfileCall d X [r] [("_os_remove", f)] body s = tempfileRun d X r (.str []) f body s ∧
  tempfileCall d X [r, sfx] [("_os_remove", f)] body s = tempfileRun d X r sfx f body s ∧
  tempfileCall d X [] [] body s = (s, .error (mkE "TypeError"
    "_tempfile() missing 1 required positional argument: 'reader'")) ∧
  tempfileCall d X [r, sfx, v] [] body s = (s, .error (mkE "TypeError"
    "_tempfile() takes from 1 to 2 positional arguments but 3 were given")) ∧
  tempfileCall d X [r, sfx, v] [("_os_remove", f)] body s = (s, .error (mkE "TypeError"
    "_tempfile() takes from 1 to 2 positional arguments but 3 positional arguments (and 1 keyword-only argument) were given")) ∧
  tempfileCall d X [r] [("reader", v)] body s = (s, .error (mkE "TypeError"
    "_tempfile() got multiple values for argument 'reader'")) ∧
  (∀ (k : String) (args : List (V O)), k ≠ "reader" → k ≠ "suffix" → k ≠ "_os_remove" →
    tempfileCall d X args ((k, v) :: kw) body s =
      (s, .error (unexpectedE "_tempfile" k (pySuggest ["reader", "suffix", "_os_remove"] k))))

theorem tempfileCallRules_proven : TempfileCallRules (S := S) (O := O) := by
  intro d X r sfx f v body kw s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k args h1 h2 h3 => ?_⟩
  · simp [tempfileCall, callBound, bindArgs, sigTempfile, kwLoop]
  · simp [tempfileCall, callBound, bindArgs, sigTempfile, kwLoop]
  · simp [tempfileCall, callBound, bindArgs, sigTempfile, kwLoop, posOf]
  · simp [tempfileCall, callBound, bindArgs, sigTempfile, kwLoop, posOf]
  · simp [tempfileCall, callBound, bindArgs, sigTempfile, kwLoop, posOf]
  · simp [tempfileCall, callBound, bindArgs, sigTempfile, kwLoop, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE, sigInit2, sigXMode]; all_goals congr 1
  · simp [tempfileCall, callBound, bindArgs, sigTempfile, kwLoop, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE, sigInit2, sigXMode]; all_goals congr 1
  · simp [tempfileCall, callBound, bindArgs, sigTempfile, kwLoop, posOf, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE, sigInit2, sigXMode]; all_goals congr 1
  · simp [tempfileCall, callBound, bindArgs, sigTempfile, kwLoop, posOf, missingE, fmtNames, tooManyE, multipleE, unexpectedE, mkE, sigInit2, sigXMode]; all_goals congr 1
  · have pk : posOf k ["reader", "suffix", "_os_remove"] = none := by
      simp [posOf, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    simp [tempfileCall, callBound, bindArgs, sigTempfile, kwLoop, pk]

end PyLean.ImportSys.Rsrc
