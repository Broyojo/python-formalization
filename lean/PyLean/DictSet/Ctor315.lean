import PyLean.DictSet.Frozen315

/-!
The constructors of `dict` and `frozendict` (CPython 3.15.2, `Objects/dictobject.c:5313-5436,
8454-8512`): `anydict_new_untracked`, `dict_new_untracked`, `dict_new`, `dict_init`,
`dict_vectorcall`, `frozendict_new_untracked`, `frozendict_new`, `PyFrozenDict_New` and
`frozendict_vectorcall`. The allocation is `alloc`, which gives the new object's address or fails
(`MemoryError`). The argument goes through `dict_update_arg`, whose `keys()`, `__getitem__`,
iteration and key comparisons are Python code (`UpdateArg`), so every failure path of the update is
the constructor's.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

/-- What a constructor hands back: one of its arguments (`Py_NewRef(args[0])`, `Py_NewRef(iterable)`)
or a new object. -/
inductive CtorRes (K V : Type) where
  | same
  | fresh (d : PyDict K V)

/-- `anydict_new_untracked` (:5313-5334): `_PyType_AllocNoTrack`, then `ma_used = 0`,
`ma_keys = Py_EMPTY_KEYS`, `ma_values = NULL`. A frozendict is the same object with `ma_hash` after
it. -/
def anydictNewUntracked (alloc : Py Nat) (frozen : Bool) : Py (PyDict K V) :=
  match alloc with
  | .error e => .error e
  | .ok id => .ok { ident := id, used := 0, body := .combined emptyKeys, frozen := frozen }

/-- `dict_new_untracked` (:5336-5342) on `PyDict_Type` itself, as `dict_vectorcall` calls it
(`dictNewUntrackedT` below is the function over every type). -/
def dictNewUntracked315 (alloc : Py Nat) : Py (PyDict K V) := anydictNewUntracked alloc false

/-- `dict_new` (:5344-5354) on `PyDict_Type` itself, as `dict_vectorcall` (:5370) calls it: tracking
is not visible here. -/
def dictNew315 (alloc : Py Nat) : Py (PyDict K V) := dictNewUntracked315 alloc

/-- An object `_PyType_AllocNoTrack(type, 0)` made: an instance of `tp` laid out as a
`PyDictObject`, whose dict part is `d`. Instance attributes of a subclass (its `__dict__`, zeroed by
the allocator, `Objects/typeobject.c:2582`) are not modelled. -/
structure DictInst (T K V : Type) where
  tp : T
  d : PyDict K V

/-- `anydict_new_untracked(type)` (:5313-5334) over every type: `_PyType_AllocNoTrack(type, 0)`
(`allocNoTrack type`: the new object's address, or the `MemoryError` of `PyErr_NoMemory`,
`Objects/typeobject.c:2568-2571`) is an instance of `type`; then `ma_used = 0`,
`ma_keys = Py_EMPTY_KEYS`, `ma_values = NULL`. `frozen` is `PyFrozenDict_Check` of the new object,
which its type decides. -/
def anydictNewUntrackedT {T : Type} (allocNoTrack : T → Py Nat) (type : T) (frozen : Bool) :
    Py (DictInst T K V) :=
  match allocNoTrack type with
  | .error e => .error e
  | .ok id => .ok { tp := type, d := { ident := id, used := 0, body := .combined emptyKeys, frozen } }

/-- `dict_new_untracked(type)` (:5336-5342): asserts `type` is a subclass of `dict`, then
`anydict_new_untracked(type)`; so the object is not a frozendict. -/
def dictNewUntrackedT {T : Type} (allocNoTrack : T → Py Nat) (type : T) : Py (DictInst T K V) :=
  anydictNewUntrackedT allocNoTrack type false

/-- `dict_new(type, args, kwds)` (:5344-5354), the `tp_new` of `dict`: `args` and `kwds` are unused
(`Py_UNUSED`, consumed by `dict_init`); `dict_new_untracked(type)`, its NULL the result; then
`_PyObject_GC_TRACK(self)`, which is not visible here. -/
def dictNewT {T A B : Type} (allocNoTrack : T → Py Nat) (type : T) (_args : A) (_kwds : B) :
    Py (DictInst T K V) :=
  match dictNewUntrackedT allocNoTrack type with
  | .error e => .error e
  | .ok self => .ok self

/-- `frozendict_new_untracked` (:8454-8466): `ma_hash = -1` on the new object. -/
def frozendictNewUntracked315 (alloc : Py Nat) : Py (PyDict K V) :=
  match anydictNewUntracked alloc true with
  | .error e => .error e
  | .ok d => .ok { d with fhash := -1 }

/-- The `for` loop over `kwnames` (:5382-5389, :5424-5432): each `(key, value)` stored in turn, the
first failure the result. -/
def kwLoop (store : K → V → DM K V Unit) : List (K × V) → DM K V Unit
  | [] => pure ()
  | (k, v) :: rest => do store k v; kwLoop store rest

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- Run an update on a new object: its failure drops the object (`Py_DECREF(self)`). -/
def runOn (m : DM K V Unit) (d : PyDict K V) : Py (PyDict K V) :=
  match m d with
  | (.ok (), d') => .ok d'
  | (.error e, _) => .error e

/-- `if (nargs == 1) { if (dict_update_arg(self, args[0]) < 0) ...; args++; }` (:5375-5381,
:5417-5423). -/
def vcArg (args : List (UpdateArg K V)) : DM K V Unit :=
  match args with
  | [arg] => dictUpdateArg P arg
  | _ => pure ()

/-- `dict_init` (:5356-5360): `dict_update_common(self, args, kwds, "dict")`. -/
def dictInit315 (args : List (UpdateArg K V)) (kwds : Option (PyDict K V)) : DM K V Unit :=
  dictUpdateCommon P args kwds "dict"

/-- `dict_vectorcall` (:5362-5392) with `nargs` positional arguments `args` and keywords `kw` (the
`kwnames` and their values). The count is checked before anything is allocated; each keyword is
stored by `PyDict_SetItem`, whose type test passes on the new dict. -/
def dictVectorcall315 (alloc : Py Nat) (args : List (UpdateArg K V)) (kw : List (K × V)) :
    Py (PyDict K V) :=
  if args.length > 1 then
    .error (.typeError s!"dict expected at most 1 argument, got {args.length}")
  else
    match dictNew315 alloc with
    | .error e => .error e
    | .ok self =>
      runOn (vcArg P args >>= fun _ => kwLoop (dictSetItemChecked P true) kw) self

/-- `frozendict_new` (:8468-8488), `tp_new`: a new object updated by
`dict_update_common(d, args, kwds, "frozendict")`; `args` is never NULL from `tp_new`, and the
`args == NULL` branch asserts there are no keywords. -/
def frozendictNew315 (alloc : Py Nat) (args : Option (List (UpdateArg K V)))
    (kwds : Option (PyDict K V)) : Py (PyDict K V) :=
  match frozendictNewUntracked315 alloc with
  | .error e => .error e
  | .ok d =>
    match args with
    | some a => runOn (dictUpdateCommon P a kwds "frozendict") d
    | none => .ok d

/-- `PyFrozenDict_New(iterable)` (:8491-8512). `iterable` is `none` for NULL, else the argument as
`dict_update_arg` sees it and whether it is an exact frozendict; `pack` is `PyTuple_Pack(1,
iterable)`, which may fail. -/
def pyFrozenDictNew (alloc : Py Nat) (pack : Py Unit) (iterable : Option (UpdateArg K V × Bool)) :
    Py (CtorRes K V) :=
  match iterable with
  | some (it, exactFrozen) =>
    if exactFrozen then .ok .same
    else
      match pack with
      | .error e => .error e
      | .ok () =>
        match frozendictNew315 P alloc (some [it]) none with
        | .ok d => .ok (.fresh d)
        | .error e => .error e
  | none =>
    match frozendictNew315 P alloc (some []) none with
    | .ok d => .ok (.fresh d)
    | .error e => .error e

/-- `frozendict_vectorcall` (:5394-5436). `args` are the positional arguments, each with whether it
is an exact frozendict; `typeExact` is `type == &PyFrozenDict_Type`. The count comes first; then one
exact frozendict argument and no keywords, called on exactly `frozendict`, is handed back; otherwise
a new frozendict is updated from the argument and then from each keyword by `_PyAnyDict_SetItem`,
the first failure being the result. -/
def frozendictVectorcall315 (typeExact : Bool) (alloc : Py Nat) (args : List (UpdateArg K V × Bool))
    (kw : List (K × V)) : Py (CtorRes K V) :=
  if args.length > 1 then
    .error (.typeError s!"frozendict expected at most 1 argument, got {args.length}")
  else
    match args, kw with
    | [(_, true)], [] => if typeExact then .ok .same else build
    | _, _ => build
where
  build : Py (CtorRes K V) :=
    match frozendictNewUntracked315 alloc with
    | .error e => .error e
    | .ok self =>
      match runOn (vcArg P (args.map (·.1)) >>= fun _ => kwLoop (dictSetItem P) kw) self with
      | .ok d => .ok (.fresh d)
      | .error e => .error e

end

/-! ## The body -/

/-- `dict(...)` and `frozendict(...)`, for every key protocol and every argument: more than one
positional argument is `TypeError("<name> expected at most 1 argument, got N")` before anything is
allocated; `frozendict(x)` with `x` an exact frozendict, no keywords and the exact type is `x`
itself, with nothing allocated, while a subclass, a keyword or any other argument gives a new object;
a failed allocation is the result; the new object is empty (`Py_EMPTY_KEYS`, `ma_used` 0, a
frozendict with `ma_hash` -1); a failed update from the argument is the result and stops the
keywords; then each keyword is stored in turn (`PyDict_SetItem` for a dict, which refuses nothing
here, `_PyAnyDict_SetItem` for a frozendict) and the first failure is the result. `frozendict_new`
runs `dict_update_common` with the name `frozendict`, so its messages name the type; and
`PyFrozenDict_New(x)` is `x` for an exact frozendict, otherwise `frozendict_new` on `(x,)` or on
`()`, after a `PyTuple_Pack` that may fail. -/
def CtorBody : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (alloc : Py Nat)
    (kw : List (K × V)),
    -- the new objects
    (∀ e, alloc = .error e → anydictNewUntracked alloc true = (.error e : Py (PyDict K V)) ∧
      dictNew315 alloc = (.error e : Py (PyDict K V)) ∧
      frozendictNewUntracked315 alloc = (.error e : Py (PyDict K V))) ∧
    (∀ id, alloc = .ok id →
      dictNew315 alloc = .ok ({ ident := id, used := 0, body := .combined emptyKeys } : PyDict K V) ∧
      frozendictNewUntracked315 alloc =
        .ok ({ ident := id, used := 0, body := .combined emptyKeys, frozen := true, fhash := -1 } :
          PyDict K V)) ∧
    -- dict_init
    (∀ args kwds (d : PyDict K V), dictInit315 P args kwds d = dictUpdateCommon P args kwds "dict" d) ∧
    -- dict_vectorcall
    (∀ args : List (UpdateArg K V), 1 < args.length →
      dictVectorcall315 P alloc args kw =
        .error (.typeError s!"dict expected at most 1 argument, got {args.length}")) ∧
    (∀ (args : List (UpdateArg K V)) e, args.length ≤ 1 → alloc = .error e →
      dictVectorcall315 P alloc args kw = .error e) ∧
    (∀ (args : List (UpdateArg K V)) (self : PyDict K V), args.length ≤ 1 → dictNew315 alloc = .ok self →
      dictVectorcall315 P alloc args kw =
        runOn (vcArg P args >>= fun _ => kwLoop (dictSetItemChecked P true) kw) self) ∧
    -- frozendict_vectorcall
    (∀ typeExact (args : List (UpdateArg K V × Bool)), 1 < args.length →
      frozendictVectorcall315 P typeExact alloc args kw =
        .error (.typeError s!"frozendict expected at most 1 argument, got {args.length}")) ∧
    (∀ (x : UpdateArg K V), frozendictVectorcall315 P true alloc [(x, true)] [] = .ok .same) ∧
    (∀ typeExact (args : List (UpdateArg K V × Bool)), args.length ≤ 1 →
      ¬ (typeExact = true ∧ kw = [] ∧ ∃ x, args = [(x, true)]) →
      (∀ e, alloc = .error e → frozendictVectorcall315 P typeExact alloc args kw = .error e) ∧
      (∀ self, frozendictNewUntracked315 alloc = .ok self →
        frozendictVectorcall315 P typeExact alloc args kw =
          match runOn (vcArg P (args.map (·.1)) >>= fun _ => kwLoop (dictSetItem P) kw) self with
          | .ok d => .ok (.fresh d)
          | .error e => .error e)) ∧
    -- frozendict_new
    (∀ args kwds, frozendictNew315 P alloc args kwds =
      match frozendictNewUntracked315 alloc with
      | .error e => .error e
      | .ok d => match args with
        | some a => runOn (dictUpdateCommon P a kwds "frozendict") d
        | none => .ok d) ∧
    -- PyFrozenDict_New
    (∀ pack (x : UpdateArg K V), pyFrozenDictNew P alloc pack (some (x, true)) = .ok .same) ∧
    (∀ pack (x : UpdateArg K V) e, pack = .error e →
      pyFrozenDictNew P alloc pack (some (x, false)) = .error e) ∧
    (∀ (x : UpdateArg K V),
      pyFrozenDictNew P alloc (.ok ()) (some (x, false)) =
        match frozendictNew315 P alloc (some [x]) none with
        | .ok d => .ok (.fresh d)
        | .error e => .error e) ∧
    (∀ pack, pyFrozenDictNew P alloc pack none =
        match frozendictNew315 P alloc (some []) none with
        | .ok d => .ok (.fresh d)
        | .error e => .error e) ∧
    -- `frozendict()` and `PyFrozenDict_New(NULL)`: the empty frozendict, or the allocation failure
    (∀ id, alloc = .ok id → ∀ pack,
      frozendictNew315 P alloc (some []) none =
        .ok ({ ident := id, used := 0, body := .combined emptyKeys, frozen := true, fhash := -1 } :
          PyDict K V) ∧
      pyFrozenDictNew P alloc pack none =
        .ok (.fresh { ident := id, used := 0, body := .combined emptyKeys, frozen := true, fhash := -1 })) ∧
    (∀ e, alloc = .error e → ∀ args kwds, frozendictNew315 P alloc args kwds = .error e)

theorem ctorBody_proven : CtorBody := by
  intro K V _ P alloc kw
  refine ⟨fun e he => by simp [anydictNewUntracked, dictNew315, dictNewUntracked315,
      frozendictNewUntracked315, he],
    fun id hid => by simp [dictNew315, dictNewUntracked315, frozendictNewUntracked315,
      anydictNewUntracked, hid],
    fun args kwds d => rfl,
    fun args h => by simp [dictVectorcall315, h],
    fun args e h he => by
      have : ¬ args.length > 1 := by omega
      simp [dictVectorcall315, this, dictNew315, dictNewUntracked315, anydictNewUntracked, he],
    fun args self h hs => by
      have : ¬ args.length > 1 := by omega
      simp only [dictVectorcall315, this, ite_false, hs],
    fun typeExact args h => by simp [frozendictVectorcall315, h],
    fun x => by simp [frozendictVectorcall315],
    fun typeExact args h hn => ⟨fun e he => ?_, fun self hs => ?_⟩,
    fun args kwds => rfl,
    fun pack x => rfl,
    fun pack x e he => by simp [pyFrozenDictNew, he],
    fun x => rfl,
    fun pack => rfl,
    fun id hid pack => by
      simp [frozendictNew315, pyFrozenDictNew, frozendictNewUntracked315, anydictNewUntracked, hid,
        runOn, dictUpdateCommon],
    fun e he args kwds => by
      simp [frozendictNew315, frozendictNewUntracked315, anydictNewUntracked, he]⟩
  · have hb : frozendictVectorcall315 P typeExact alloc args kw =
        frozendictVectorcall315.build P alloc args kw := by
      have : ¬ args.length > 1 := by omega
      simp only [frozendictVectorcall315, this, ite_false]
      match args, kw, typeExact with
      | [(_, true)], [], true => exact absurd ⟨rfl, rfl, _, rfl⟩ hn
      | [(_, true)], [], false => rfl
      | [(_, true)], _ :: _, _ => rfl
      | [(_, false)], _, _ => rfl
      | [], _, _ => rfl
      | _ :: _ :: _, _, _ => simp at h
    rw [hb]
    simp [frozendictVectorcall315.build, frozendictNewUntracked315, anydictNewUntracked, he]
  · have hb : frozendictVectorcall315 P typeExact alloc args kw =
        frozendictVectorcall315.build P alloc args kw := by
      have : ¬ args.length > 1 := by omega
      simp only [frozendictVectorcall315, this, ite_false]
      match args, kw, typeExact with
      | [(_, true)], [], true => exact absurd ⟨rfl, rfl, _, rfl⟩ hn
      | [(_, true)], [], false => rfl
      | [(_, true)], _ :: _, _ => rfl
      | [(_, false)], _, _ => rfl
      | [], _, _ => rfl
      | _ :: _ :: _, _, _ => simp at h
    rw [hb]
    simp only [frozendictVectorcall315.build, hs]

end PyLean.DictSet
