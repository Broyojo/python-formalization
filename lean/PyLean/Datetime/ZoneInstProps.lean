import PyLean.Datetime.ZoneInst

/-!
# Properties of `ZoneInfo` construction, `repr`/`str` and pickling, both twins

Every statement quantifies over all key, class and file-object behaviours (`ZoneInst.lean`), so
each callback may raise. Refuted broad twin statements come with a narrowed proven one that names
every excluded case.
-/

namespace PyLean.Datetime.Zone.Inst

open PyLean PyLean.Datetime.Zone.Tzpath

/-- Two outcomes correspond: the same exception, or results related by `r`. -/
def Corr {α β : Type} (r : α → β → Prop) : ZPy α → ZPy β → Prop
  | .error x, .error y => x = y
  | .ok a, .ok b => r a b
  | _, _ => False

instance instDecCorr {α β : Type} (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    ∀ (x : ZPy α) (y : ZPy β), Decidable (Corr r x y)
  | .error x, .error y => inferInstanceAs (Decidable (x = y))
  | .ok a, .ok b => inferInstanceAs (Decidable (r a b))
  | .ok _, .error _ => isFalse (fun h => by simp [Corr] at h)
  | .error _, .ok _ => isFalse (fun h => by simp [Corr] at h)

@[simp] theorem zbind_ok {α β : Type} (a : α) (f : α → ZPy β) :
    ((Except.ok a : ZPy α) >>= f) = f a := rfl
@[simp] theorem zbind_err {α β : Type} (x : ZErr) (f : α → ZPy β) :
    ((Except.error x : ZPy α) >>= f) = Except.error x := rfl
@[simp] theorem zfmap_ok {α β : Type} (a : α) (f : α → β) :
    (f <$> (Except.ok a : ZPy α)) = Except.ok (f a) := rfl
@[simp] theorem zexmap_ok {α β : Type} (a : α) (f : α → β) :
    Except.map f (Except.ok a : ZPy α) = Except.ok (f a) := rfl
@[simp] theorem zexmap_err {α β : Type} (x : ZErr) (f : α → β) :
    Except.map f (Except.error x : ZPy α) = Except.error x := rfl
@[simp] theorem zexbind_ok {α β : Type} (a : α) (f : α → ZPy β) :
    Except.bind (Except.ok a : ZPy α) f = f a := rfl
@[simp] theorem zexbind_err {α β : Type} (x : ZErr) (f : α → ZPy β) :
    Except.bind (Except.error x : ZPy α) f = Except.error x := rfl

theorem loadC_eq {F D ZC ZP : Type} (fo : FileOps F D ZC ZP) (f : F) :
    loadC fo f = ((fo.loadData f).1.bind fo.postC, (fo.loadData f).2) := rfl

theorem loadPy_none {F D ZC ZP : Type} (fo : FileOps F D ZC ZP) (f : F) :
    loadPy fo none f = ((fo.loadData f).1.bind fo.postPy, (fo.loadData f).2) := rfl

/-- `o` holds data related to `c` by `r`. -/
def OptRel {α β : Type} (r : α → β → Prop) (c : α) : Option β → Prop
  | some z => r c z
  | none => False

instance {α β : Type} (r : α → β → Prop) [∀ a b, Decidable (r a b)] (c : α) :
    ∀ o : Option β, Decidable (OptRel r c o)
  | some z => inferInstanceAs (Decidable (r c z))
  | none => isFalse (fun h => by simp [OptRel] at h)

/-- File objects as `io` makes them (the objects `open()` and `load_tzdata` return):
`IOBase.__enter__` returns the object (Modules/_io/iobase.c, `iobase_enter`) and `__exit__` calls
`self.close()` and returns its result, `None` (`iobase_exit`). -/
def IoFile {F D ZC ZP : Type} (fo : FileOps F D ZC ZP) : Prop :=
  (∀ f, fo.enter f = .ok f) ∧ (∀ f, fo.exitN f = fo.close f) ∧
    (∀ f x, fo.exitE f x = (fo.close f).map (fun _ => false))

/-! ### `_new_instance` / `zoneinfo_new_instance` -/

/-- What a new instance holds in each twin: the class and key it was built for, the zone data
(related by `r`), C's `source` at `SOURCE_NOCACHE` with no `file_repr`; Python's without
`_from_cache` or `_file_repr` and not file-based. -/
abbrev NewRel {K P ZC ZP : Type} (r : ZC → ZP → Prop) (cls : Cls) (key : K) (c : ZIC K ZC)
    (p : ZIP K P ZP) : Prop :=
  c.cls = cls ∧ p.cls = cls ∧ c.key = key ∧ p.key = key ∧ c.source = .nocache ∧ c.fileRepr = none ∧
    p.fromCache = none ∧ p.fileRepr = none ∧ p.fileBased = false ∧ OptRel r c.zone p.zone

theorem newBody_corr {K P F D ZC ZP : Type} (fo : FileOps F D ZC ZP) (r : ZC → ZP → Prop)
    (cls : Cls) (key : K) (path : Option P) (hio : IoFile fo)
    (hpost : ∀ d, Corr r (fo.postC d) (fo.postPy d)) (f : F) :
    Corr (NewRel r cls key) (newBodyC fo cls key f) (newBodyPy fo none cls key path f) := by
  obtain ⟨hen, hexN, hexE⟩ := hio
  unfold newBodyC newBodyPy withLoad
  rw [hen f]
  dsimp only
  rw [loadC_eq, loadPy_none]
  generalize fo.loadData f = q
  obtain ⟨rd, f'⟩ := q
  dsimp only
  cases rd with
  | error x =>
    simp only [hexE, hexN, zexbind_err]
    cases hc : fo.close f' <;> simp [Corr]
  | ok d =>
    have hp := hpost d
    simp only [zexbind_ok, hexE, hexN]
    cases hC : fo.postC d <;> cases hP : fo.postPy d <;> rw [hC, hP] at hp <;>
      simp only [Corr] at hp
    · subst hp; cases hc : fo.close f' <;> simp [Corr]
    · cases hc : fo.close f' <;> simp [Corr, OptRel, hp]

/-- C `zoneinfo_new_instance` and Python `_new_instance` (through `_find_tzfile`) build
corresponding instances or raise the same exception, for every key, search, `load_tzdata`,
`open`, `io` file object and class, when the class does not override `_find_tzfile` or
`_load_file` and `_tzpath.find_tzfile` is the function C captured at import (Python reads it at
the call), and when C's and Python's processing of the read data correspond (`r`, which
`datetime-zoneinfo-load-twins` establishes outside its refuted cases). Hypotheses: `IoFile` is a
type invariant of what `open` and `load_tzdata` return; the rest are the scope of this twin
statement, each excluded case refuted in `NewInstanceHooks`. -/
def NewInstanceTwins : Prop :=
  ∀ (K P F D ZC ZP : Type) (e : NewEnv K P F) (fo : FileOps F D ZC ZP) (r : ZC → ZP → Prop)
    (cls : Cls) (key : K),
    IoFile fo → (∀ d, Corr r (fo.postC d) (fo.postPy d)) →
    Corr (NewRel r cls key) (newInstanceC e fo cls key) (newInstancePy e fo ⟨none, none⟩ cls key)

theorem newInstanceTwins_proven : NewInstanceTwins := by
  intro K P F D ZC ZP e fo r cls key hio hpost
  unfold newInstanceC newInstancePy findTzfilePy
  dsimp only
  cases hf : e.find key with
  | error x => simp [Corr]
  | ok o =>
    cases o with
    | none =>
      dsimp only
      cases ht : e.tzdata key with
      | error x => simp [Corr]
      | ok f => exact newBody_corr fo r cls key none hio hpost f
    | some p =>
      dsimp only
      cases ho : e.openRb p with
      | error x => simp [Corr]
      | ok f => exact newBody_corr fo r cls key (some p) hio hpost f

/-- The broad twin statement: any class, including one that overrides `_find_tzfile`. -/
def NewInstanceHooks : Prop :=
  ∀ (K P F D ZC ZP : Type) (e : NewEnv K P F) (fo : FileOps F D ZC ZP) (r : ZC → ZP → Prop)
    (h : Hooks K P F ZP) (cls : Cls) (key : K),
    IoFile fo → (∀ d, Corr r (fo.postC d) (fo.postPy d)) →
    Corr (NewRel r cls key) (newInstanceC e fo cls key) (newInstancePy e fo h cls key)

/-- `ZoneInfoNotFoundError('No time zone found with key k')` (`load_tzdata`). -/
def nf : ZErr := zoneNotFound (strOf "No time zone found with key k")

/-- The base class `zoneinfo.ZoneInfo` (Lib/zoneinfo/_zoneinfo.py:34 `__module__ = "zoneinfo"`;
the C type spec `zoneinfo.ZoneInfo`). -/
def baseCls : Cls := ⟨SV.exact (strOf "ZoneInfo"), strOf "ZoneInfo", some (.str (strOf "zoneinfo"))⟩

/-- A subclass that overrides `_find_tzfile` to return a path for a key no `TZPATH` entry or
`tzdata` has: C raises `ZoneInfoNotFoundError`, Python opens the path and loads it. -/
theorem newInstanceHooks_refuted : ¬NewInstanceHooks := by
  intro H
  have h := H Unit Unit Unit Unit Unit Unit
    ⟨fun _ => .ok none, fun _ => .error nf, fun _ => .ok ()⟩
    ⟨fun _ => (.ok (), ()), fun _ => .ok (), fun _ => .ok (), fun _ => .ok (SV.exact []),
      fun _ => .ok (), fun _ => .ok (), fun _ => .ok (), fun _ _ => .ok false⟩
    (fun _ _ => True) ⟨some (fun _ => .ok (some ())), none⟩ baseCls ()
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ (fun _ => trivial)
  revert h
  decide +kernel

/-! ### `no_cache` -/

/-- C `no_cache` and Python `no_cache` (through `_new_instance`) correspond as
`NewInstanceTwins`, and mark the instance as not from the cache: `source` is `SOURCE_NOCACHE`,
`_from_cache` is `False`. Same hypotheses as `NewInstanceTwins`; Python's `cls._new_instance`
is the inherited one. -/
def NoCacheTwins : Prop :=
  ∀ (K P F D ZC ZP : Type) (e : NewEnv K P F) (fo : FileOps F D ZC ZP) (r : ZC → ZP → Prop)
    (cls : Cls) (key : K),
    IoFile fo → (∀ d, Corr r (fo.postC d) (fo.postPy d)) →
    Corr (fun c p => NewRel r cls key c { p with fromCache := none } ∧ c.source = .nocache ∧
        p.fromCache = some false)
      (noCacheC e fo cls key) (noCachePy (newInstancePy e fo ⟨none, none⟩ cls key))

theorem noCacheTwins_proven : NoCacheTwins := by
  intro K P F D ZC ZP e fo r cls key hio hpost
  have h := newInstanceTwins_proven K P F D ZC ZP e fo r cls key hio hpost
  unfold noCacheC noCachePy
  revert h
  cases newInstanceC e fo cls key <;> cases newInstancePy e fo ⟨none, none⟩ cls key <;>
    simp only [Corr, imp_self, false_implies]
  intro ⟨h1, h2, h3, h4, _, h6, _, h8, h9, h10⟩
  exact ⟨⟨h1, h2, h3, h4, by trivial, h6, by trivial, h8, h9, h10⟩, by trivial, by trivial⟩

/-! ### `from_file` -/

/-- What `from_file` builds in each twin from a file whose `repr` is `s`. -/
abbrev FileRel {K P ZC ZP : Type} (r : ZC → ZP → Prop) (cls : Cls) (key : K) (s : SV)
    (c : ZIC K ZC) (p : ZIP K P ZP) : Prop :=
  c.cls = cls ∧ p.cls = cls ∧ c.key = key ∧ p.key = key ∧ c.source = .file ∧ c.fileRepr = some s ∧
    p.fileRepr = some s ∧ p.fileBased = true ∧ p.fromCache = none ∧ OptRel r c.zone p.zone

/-- `FileRel` for some stored `repr`, the same in both. -/
abbrev FileRelAny {K P ZC ZP : Type} (r : ZC → ZP → Prop) (cls : Cls) (key : K)
    (c : ZIC K ZC) (p : ZIP K P ZP) : Prop :=
  c.fileRepr = p.fileRepr ∧ c.fileRepr.isSome = true ∧ c.cls = cls ∧ p.cls = cls ∧ c.key = key ∧
    p.key = key ∧ c.source = .file ∧ p.fileBased = true ∧ p.fromCache = none ∧ OptRel r c.zone p.zone

/-- The broad twin statement: C and Python `from_file` raise the same exception or build
instances with the same stored `repr` of the file, whatever the file object. -/
def FromFileTwins : Prop :=
  ∀ (K P F D ZC ZP : Type) (fo : FileOps F D ZC ZP) (r : ZC → ZP → Prop) (cls : Cls) (f : F) (key : K),
    (∀ d, Corr r (fo.postC d) (fo.postPy d)) →
    Corr (FileRelAny r cls key) (fromFileC fo cls f key).1 (fromFilePy (P := P) fo none cls f key).1

/-- A file object whose `repr` shows whether it has been read (state `false` before, `true`
after): C stores the `repr` taken before reading (Modules/_zoneinfo.c:446), Python the one
taken after (Lib/zoneinfo/_zoneinfo.py:86-87), so the two `repr`s of the zones differ. -/
theorem fromFileTwins_refuted : ¬FromFileTwins := by
  intro H
  have h := H Unit Unit Bool Unit Unit Unit
    ⟨fun _ => (.ok (), true), fun _ => .ok (), fun _ => .ok (),
      fun f => .ok (SV.exact (if f then strOf "used" else strOf "fresh")),
      fun _ => .ok (), fun f => .ok f, fun _ => .ok (), fun _ _ => .ok false⟩
    (fun _ _ => True) baseCls false () (fun _ => trivial)
  revert h
  decide +kernel

/-- C and Python `from_file`, for every file object whose `repr` reading does not change
(`hrepr`, as for `open()`'s and `io.BytesIO`'s): when `repr(file_obj)` succeeds the twins raise
the same exception or build corresponding instances that store that `repr`, and leave the file in
the same state; when it raises, C raises that exception without reading, while Python reads first
and raises the reading's or processing's exception if there is one, else the `repr`'s. The
processing of the read data corresponds (`r`, as `datetime-zoneinfo-load-twins`); Python's
`_load_file` is the inherited one. -/
def FromFileNarrow : Prop :=
  ∀ (K P F D ZC ZP : Type) (fo : FileOps F D ZC ZP) (r : ZC → ZP → Prop) (cls : Cls) (f : F) (key : K),
    (∀ d, Corr r (fo.postC d) (fo.postPy d)) →
    fo.repr (fo.loadData f).2 = fo.repr f →
    (∀ s, fo.repr f = .ok s →
      Corr (FileRel r cls key s) (fromFileC fo cls f key).1 (fromFilePy (P := P) fo none cls f key).1 ∧
      (fromFileC fo cls f key).2 = (fromFilePy (P := P) fo none cls f key).2) ∧
    (∀ x, fo.repr f = .error x →
      (fromFileC fo cls f key).1 = .error x ∧
      (fromFilePy (P := P) fo none cls f key).1 =
        match (fo.loadData f).1.bind fo.postPy with
        | .error y => .error y
        | .ok _ => .error x)

theorem fromFileNarrow_proven : FromFileNarrow := by
  intro K P F D ZC ZP fo r cls f key hpost hrepr
  unfold fromFileC fromFilePy
  rw [loadC_eq, loadPy_none]
  generalize fo.loadData f = q at hrepr ⊢
  obtain ⟨rd, f'⟩ := q
  dsimp only at hrepr ⊢
  refine ⟨fun s hs => ?_, fun x hx => ?_⟩
  · rw [hs]
    dsimp only
    cases rd with
    | error y => simp [Corr]
    | ok d =>
      have hp := hpost d
      simp only [zexbind_ok]
      cases hC : fo.postC d <;> cases hP : fo.postPy d <;> rw [hC, hP] at hp <;>
        simp only [Corr] at hp
      · subst hp; simp [Corr]
      · simp [Corr, hrepr, hs, OptRel, hp]
  · rw [hx]
    dsimp only
    refine ⟨rfl, ?_⟩
    cases rd with
    | error y => simp
    | ok d =>
      simp only [zexbind_ok]
      cases fo.postPy d <;> simp [hrepr, hx]

/-! ### `repr` and `str` -/

/-- The broad twin statement: the C and Python `repr` of a zone are the same, for every class,
key and stored file `repr` (a key of `None` only with a stored `repr`, as `from_file` makes it). -/
def ReprTwins : Prop :=
  ∀ (K : Type) (ko : KeyOps K) (cls : Cls) (key : K) (fileRepr : Option SV),
    (ko.isNone key = false ∨ fileRepr.isSome = true) →
    reprC ko cls key fileRepr = some (reprPy ko cls key fileRepr)

/-- The key `'UTC'`: an exact `str`. -/
def utcKeyOps : KeyOps Unit :=
  ⟨fun _ => false, fun _ => .ok (SV.exact (strOf "'UTC'")), fun _ => .ok (.key ()), fun _ => true,
    fun _ => strOf "str"⟩

/-- `repr(zoneinfo.ZoneInfo('UTC'))` is `zoneinfo.ZoneInfo(key='UTC')` in C (`%T`, the fully
qualified name) and `ZoneInfo(key='UTC')` in Python (`__name__`). -/
theorem reprTwins_refuted : ¬ReprTwins := by
  intro H
  have h := H Unit utcKeyOps baseCls () none (Or.inl rfl)
  revert h
  decide +kernel

/-- C's and Python's `repr` agree whenever the class's fully qualified name is its `__name__`
(a class of `__main__` or `builtins`, or with a non-`str` `__module__`, whose `__qualname__` is its
`__name__`) and every `str` object they format (`__name__`, `repr(key)`, the stored file `repr`)
is an exact `str`; and C's is `<fully qualified name>(key=<repr(key)>)` or
`<fully qualified name>.from_file(<file repr>)`. Hypothesis: a key of `None` comes with a stored
file `repr` (only `from_file` makes such a zone, and it stores one); each other one names a case
`ReprTwins` refutes or a `str` subclass formatted through its own `__format__`. -/
def ReprNarrow : Prop :=
  ∀ (K : Type) (ko : KeyOps K) (cls : Cls) (key : K) (fileRepr : Option SV),
    (ko.isNone key = false ∨ fileRepr.isSome = true) →
    (∀ n, fqnC cls = .ok n →
      (ko.isNone key = false → ∀ s, ko.repr key = .ok s →
        reprC ko cls key fileRepr = some (.ok (n ++ strOf "(key=" ++ s.text ++ strOf ")"))) ∧
      (ko.isNone key = true → ∀ s, fileRepr = some s →
        reprC ko cls key fileRepr = some (.ok (n ++ strOf ".from_file(" ++ s.text ++ strOf ")"))) ∧
      (cls.name = SV.exact n → (∀ s, ko.repr key = .ok s → s.fmt = none) →
        (∀ s, fileRepr = some s → s.fmt = none) →
        reprC ko cls key fileRepr = some (reprPy ko cls key fileRepr)))

theorem reprNarrow_proven : ReprNarrow := by
  intro K ko cls key fileRepr hk n hn
  refine ⟨fun hnn s hs => ?_, fun hnn s hs => ?_, fun hname hkr hfr => ?_⟩
  · simp [reprC, hnn, hn, hs]
  · simp [reprC, hnn, hn, hs]
  · unfold reprC reprPy
    cases hnone : ko.isNone key
    · simp only [Bool.not_false, if_true, hn, hname, SV.render, SV.exact, zbind_ok]
      cases hr : ko.repr key with
      | error x => rfl
      | ok s => simp [hkr s hr]
    · rw [hnone] at hk
      simp only [Bool.not_true, Bool.false_eq_true, if_false, hn, hname, SV.render, SV.exact,
        zbind_ok]
      cases hf : fileRepr with
      | none => rw [hf] at hk; simp at hk
      | some s => simp [hfr s hf, pure, Except.pure]

/-- The broad twin statement: `str()` of a zone gives the same object in C and Python (both
`__repr__` the inherited ones). -/
def StrTwins : Prop :=
  ∀ (K : Type) (ko : KeyOps K) (cls : Cls) (key : K) (fileRepr : Option SV),
    (ko.isNone key = false ∨ fileRepr.isSome = true) →
    strCallC ko cls key fileRepr = some (strPy ko key (reprPy ko cls key fileRepr))

/-- The key `5` (`from_file(f, key=5)`): not a `str`; `f"{5}"` is `'5'`. -/
def intKeyOps : KeyOps Unit :=
  ⟨fun _ => false, fun _ => .ok (SV.exact (strOf "5")), fun _ => .ok (.other (strOf "5")),
    fun _ => false, fun _ => strOf "int"⟩

/-- `str(zoneinfo.ZoneInfo.from_file(f, key=5))` raises `TypeError` in C (`zoneinfo_str` returns
the key, which `PyObject_Str` rejects) and is `'5'` in Python (`f"{self._key}"`). -/
theorem strTwins_refuted : ¬StrTwins := by
  intro H
  have h := H Unit intKeyOps baseCls () none (Or.inl rfl)
  revert h
  decide +kernel

/-- `str()` of a zone: for a key that is an exact `str` (so `isStr` holds and `format(key, '')`
is the key itself, type invariants of `str`) both twins return the key object itself; for a key
of `None` each returns its own `repr` text (equal by `ReprNarrow` under its conditions); C returns
any other key object and `PyObject_Str` accepts it exactly when it is a `str` (a subclass
instance comes back as it is, where Python formats it), else raises
`TypeError('<zone type>.__str__() must return a str, not <key type>')`. -/
def StrNarrow : Prop :=
  ∀ (K : Type) (ko : KeyOps K) (cls : Cls) (key : K) (fileRepr : Option SV),
    (ko.isNone key = false → ko.isStr key = true → ko.fmt key = .ok (.key key) →
      strCallC ko cls key fileRepr = some (.ok (.key key)) ∧
      strPy ko key (reprPy ko cls key fileRepr) = .ok (.key key)) ∧
    (ko.isNone key = true →
      strCallC ko cls key fileRepr = (reprC ko cls key fileRepr).map (fun r => r.map .other) ∧
      strPy ko key (reprPy ko cls key fileRepr) = (reprPy ko cls key fileRepr).map .other) ∧
    (ko.isNone key = false → ko.isStr key = false → ∀ n, fqnC cls = .ok n →
      strCallC ko cls key fileRepr =
        some (.error (typeErr (n ++ strOf ".__str__() must return a str, not " ++ ko.tyName key))))

theorem strNarrow_proven : StrNarrow := by
  intro K ko cls key fileRepr
  refine ⟨fun hn hs hf => ?_, fun hn => ?_, fun hn hs n hfq => ?_⟩
  · simp [strCallC, strC, strPy, hn, hs, hf]
  · refine ⟨?_, ?_⟩
    · unfold strCallC strC
      simp only [hn, Bool.not_true, Bool.false_eq_true, if_false]
      cases reprC ko cls key fileRepr with
      | none => rfl
      | some r => cases r <;> rfl
    · simp [strPy, hn]
  · simp [strCallC, strC, hn, hs, hfq]

/-! ### Pickling -/

/-- C `source` and Python's `_from_cache` and file-based flag record the same construction:
`from_file`, the cache (`ZoneInfo(key)`: `SOURCE_CACHE`, `_from_cache = True`) or `no_cache`. -/
def SrcMatch : Src → Option Bool → Bool → Prop
  | .file, _, true => True
  | .cache, some true, false => True
  | .nocache, some false, false => True
  | _, _, _ => False

instance : ∀ s o b, Decidable (SrcMatch s o b)
  | .file, _, true => isTrue trivial
  | .cache, some true, false => isTrue trivial
  | .nocache, some false, false => isTrue trivial
  | .file, _, false => isFalse id
  | .cache, none, _ => isFalse id
  | .cache, some false, _ => isFalse id
  | .cache, some true, true => isFalse id
  | .nocache, none, _ => isFalse id
  | .nocache, some true, _ => isFalse id
  | .nocache, some false, true => isFalse id

/-- The broad twin statement: for corresponding zones, `__reduce__` raises the same exception, or
both give `(their _unpickle, (key, from_cache))` with equal (`==`) flags. -/
def ReduceTwins : Prop :=
  ∀ (K U V : Type) (rU : U → V → Prop) (imp : ZPy Unit) (attrC : ZPy U) (attrPy : ZPy V) (cls : Cls)
    (key : K) (src : Src) (fc : Option Bool) (fb : Bool),
    SrcMatch src fc fb → Corr rU attrC attrPy →
    Corr (fun c p => rU c.1 p.1 ∧ c.2.1 = p.2.1 ∧ c.2.2 = (if p.2.2 then 1 else 0))
      (reduceC imp attrC key src) (reducePy imp attrPy cls key fc fb)

/-- `pickle.dumps(ZoneInfo.from_file(f))`: C raises `PicklingError('Cannot pickle a ZoneInfo file
from a file stream.')`, Python `PicklingError('Cannot pickle a ZoneInfo file created from a file
stream.')`. -/
theorem reduceTwins_refuted : ¬ReduceTwins := by
  intro H
  have h := H Unit Unit Unit (fun _ _ => True) (.ok ()) (.ok ()) (.ok ()) baseCls () .file none true
    trivial trivial
  revert h
  decide +kernel

/-- For corresponding zones (`SrcMatch`), `__reduce__`: a zone from `from_file` raises
`pickle.PicklingError` in both twins (C `'Cannot pickle a ZoneInfo file from a file stream.'`,
Python `'Cannot pickle a ZoneInfo file created from a file stream.'`), or the exception of
importing it; any other gives each twin's `_unpickle` (or the exception of looking it up), the
key, and the flag, an `int` 1 or 0 in C where Python has `True` or `False`. Hypothesis: the
`_unpickle` lookups correspond (`rU`). -/
def ReduceNarrow : Prop :=
  ∀ (K U V : Type) (rU : U → V → Prop) (imp : ZPy Unit) (attrC : ZPy U) (attrPy : ZPy V) (cls : Cls)
    (key : K) (src : Src) (fc : Option Bool) (fb : Bool),
    SrcMatch src fc fb →
    (src = .file →
      (∀ x, imp = .error x → reduceC imp attrC key src = .error x ∧
        reducePy imp attrPy cls key fc fb = .error x) ∧
      (imp = .ok () →
        reduceC imp attrC key src = .error (picklingErr "Cannot pickle a ZoneInfo file from a file stream.") ∧
        reducePy imp attrPy cls key fc fb =
          .error (picklingErr "Cannot pickle a ZoneInfo file created from a file stream."))) ∧
    (src ≠ .file → Corr rU attrC attrPy →
      Corr (fun c p => rU c.1 p.1 ∧ c.2.1 = p.2.1 ∧ c.2.2 = (if p.2.2 then 1 else 0))
        (reduceC imp attrC key src) (reducePy imp attrPy cls key fc fb))

theorem reduceNarrow_proven : ReduceNarrow := by
  intro K U V rU imp attrC attrPy cls key src fc fb hm
  refine ⟨fun hs => ⟨fun x hx => ?_, fun hi => ?_⟩, fun hs ha => ?_⟩
  · subst hs hx
    cases fb with
    | false => cases fc <;> exact absurd hm id
    | true => simp [reduceC, reducePy, fileReducePy]
  · subst hs hi
    cases fb with
    | false => cases fc <;> exact absurd hm id
    | true => simp [reduceC, reducePy, fileReducePy]
  · cases src with
    | file => exact absurd rfl hs
    | cache =>
      cases fc with
      | none => exact absurd hm id
      | some b =>
        cases b <;> cases fb <;> try exact absurd hm id
        cases attrC <;> cases attrPy <;> simp_all [Corr, reduceC, reducePy]
    | nocache =>
      cases fc with
      | none => exact absurd hm id
      | some b =>
        cases b <;> cases fb <;> try exact absurd hm id
        cases attrC <;> cases attrPy <;> simp_all [Corr, reduceC, reducePy]

/-- The broad twin statement: `_unpickle(key, from_cache)` takes the cached constructor in C
exactly when Python does, for every `int` `from_cache` (no warning filter raising). -/
def UnpickleTwins : Prop :=
  ∀ (R : Type) (impl newInst : ZPy R) (n : Int),
    unpickleC (FcObj.ofInt n) (.ok ()) impl newInst = unpicklePy (FcObj.ofInt n) impl newInst

/-- `_unpickle('UTC', 256)`: C's `unsigned_char(bitwise=True)` keeps the low byte, 0, and calls
`zoneinfo_new_instance` (after a `DeprecationWarning`); Python's `if 256:` calls `cls(key)`. -/
theorem unpickleTwins_refuted : ¬UnpickleTwins := by
  intro H
  have h := H Nat (.ok 1) (.ok 0) 256
  revert h
  decide +kernel

/-- `_unpickle` takes the same branch in both twins for every `int` from -128 to 255 (C issues no
warning there) and every `bool`: the cached constructor for a nonzero value. Outside that range C
keeps the low byte of the two's complement and warns (`ucharBitwise`), which `UnpickleTwins`
refutes; C needs an `int` or `__index__` where Python takes any object's truth. The constructors
themselves are parameters: Python's `cls(key)` runs a subclass's `__new__` and `__init__` and
`cls.no_cache` may be overridden, while C calls `zoneinfo_ZoneInfo_impl` and
`zoneinfo_new_instance` directly. -/
def UnpickleNarrow : Prop :=
  ∀ (R : Type) (warn : ZPy Unit) (impl newInst callCls noCache : ZPy R),
    (∀ n : Int, -128 ≤ n → n ≤ 255 →
      unpickleC (FcObj.ofInt n) warn impl newInst = (if n ≠ 0 then impl else newInst) ∧
      unpicklePy (FcObj.ofInt n) callCls noCache = (if n ≠ 0 then callCls else noCache)) ∧
    (∀ b : Bool,
      unpickleC (FcObj.ofBool b) warn impl newInst = (if b then impl else newInst) ∧
      unpicklePy (FcObj.ofBool b) callCls noCache = (if b then callCls else noCache))

theorem lowByte_zero (n : Int) (h1 : -128 ≤ n) (h2 : n ≤ 255) :
    ((n % 256).toNat = 0) ↔ n = 0 := by
  rw [Int.toNat_eq_zero]
  omega

theorem unpickleNarrow_proven : UnpickleNarrow := by
  intro R warn impl newInst callCls noCache
  refine ⟨fun n h1 h2 => ⟨?_, ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · have hr : ¬(n < -128 ∨ 255 < n) := by omega
    simp only [unpickleC, ucharBitwise, FcObj.ofInt, hr, if_false]
    by_cases hn : n = 0
    · have : (n % 256).toNat = 0 := (lowByte_zero n h1 h2).2 hn
      simp [this, hn]
    · have : (n % 256).toNat ≠ 0 := fun h => hn ((lowByte_zero n h1 h2).1 h)
      simp [this, hn]
  · by_cases hn : n = 0
    · subst hn; simp [unpicklePy, FcObj.ofInt]
    · have : (n != 0) = true := by simp [hn]
      simp [unpicklePy, FcObj.ofInt, this, hn]
  · cases b <;> simp [unpickleC, ucharBitwise, FcObj.ofBool]
  · cases b <;> simp [unpicklePy, FcObj.ofBool]

/-- Pickling round trip, in each twin: a zone that is not from `from_file` reduces to arguments
with which `_unpickle` calls the constructor it was built with: C's cached constructor exactly
for `SOURCE_CACHE`, Python's `cls(key)` exactly for `_from_cache = True`; and `no_cache` and
`zoneinfo_new_instance` (C's `_unpickle` with a zero flag) build `SOURCE_NOCACHE` zones, Python's
`no_cache` `_from_cache = False` ones, so they round-trip to themselves. -/
def PickleRoundTrip : Prop :=
  ∀ (K P F D ZC ZP U R : Type) (imp : ZPy Unit) (ctor : U) (cls : Cls) (key : K) (src : Src)
    (warn : ZPy Unit) (impl newInst callCls noCache : ZPy R) (b : Bool),
    (src ≠ .file →
      (reduceC imp (.ok ctor) key src).map (fun t => unpickleC (FcObj.ofInt t.2.2) warn impl newInst) =
        .ok (if src = .cache then impl else newInst)) ∧
    ((reducePy imp (.ok ctor) cls key (some b) false).map
        (fun t => unpicklePy (FcObj.ofBool t.2.2) callCls noCache) =
      .ok (if b then callCls else noCache)) ∧
    (∀ (e : NewEnv K P F) (fo : FileOps F D ZC ZP) (z : ZIC K ZC),
      (newInstanceC e fo cls key = .ok z ∨ noCacheC e fo cls key = .ok z) → z.source = .nocache) ∧
    (∀ (x : ZPy (ZIP K P ZP)) (z : ZIP K P ZP), noCachePy x = .ok z → z.fromCache = some false)

theorem newBodyC_src {K F D ZC ZP : Type} (fo : FileOps F D ZC ZP) (cls : Cls) (key : K) (f : F)
    (z : ZIC K ZC) (h : newBodyC fo cls key f = .ok z) : z.source = .nocache := by
  unfold newBodyC at h
  rw [loadC_eq] at h
  generalize fo.loadData f = q at h
  obtain ⟨rd, f'⟩ := q
  dsimp only at h
  cases rd with
  | error x => cases hc : fo.close f' <;> simp [hc] at h
  | ok d =>
    simp only [zexbind_ok] at h
    cases hp : fo.postC d <;> cases hc : fo.close f' <;> simp [hp, hc] at h
    subst h; rfl

theorem newInstanceC_src {K P F D ZC ZP : Type} (e : NewEnv K P F) (fo : FileOps F D ZC ZP)
    (cls : Cls) (key : K) (z : ZIC K ZC) (h : newInstanceC e fo cls key = .ok z) :
    z.source = .nocache := by
  unfold newInstanceC at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · exact newBodyC_src fo cls key _ z h
  · split at h
    · simp at h
    · exact newBodyC_src fo cls key _ z h

theorem pickleRoundTrip_proven : PickleRoundTrip := by
  intro K P F D ZC ZP U R imp ctor cls key src warn impl newInst callCls noCache b
  refine ⟨fun hs => ?_, ?_, fun e fo z hz => ?_, fun x z hz => ?_⟩
  · cases src with
    | file => exact absurd rfl hs
    | cache => simp [reduceC, unpickleC, ucharBitwise, FcObj.ofInt]
    | nocache => simp [reduceC, unpickleC, ucharBitwise, FcObj.ofInt]
  · cases b <;> simp [reducePy, unpicklePy, FcObj.ofBool]
  · rcases hz with hz | hz
    · exact newInstanceC_src e fo cls key z hz
    · unfold noCacheC at hz
      split at hz
      · simp at hz; rw [← hz]
      · simp at hz
  · unfold noCachePy at hz
    split at hz
    · simp at hz
    · simp at hz; rw [← hz]

end PyLean.Datetime.Zone.Inst
