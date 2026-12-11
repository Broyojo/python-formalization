import PyLean.Pickle.UGlob

/-!
Exact outcomes of `find_class`, `load_global`, `load_stack_global`, `get_extension`,
`load_ext1/2/4`, `_instantiate`, `load_inst` and `load_obj` (`Lib/pickle.py`, 3.15.2) for
every callback and state.
-/

namespace PyLean.Pickle.U

open PyLean PyLean.Pickle

/-- `s` with `v` appended to the list `self.append` is bound to in `s`. -/
def appendAt (s : US) (v : UV) : US := { s with lists := setList s.aid (v :: s.list s.aid) s.lists }

theorem push_eq (v : UV) (s : US) : push v s = .ok () (appendAt s v) := rfl

/-! ## `name.split('.')` and `_getattribute` -/

theorem splitDot_ne_nil (r : List Nat) : splitDot r ≠ [] := by
  cases r with
  | nil => simp [splitDot]
  | cons c r =>
    unfold splitDot
    split
    · simp
    · split <;> simp

/-- Joining the parts with `.` gives the name back, and no part contains `.`. -/
theorem splitDot_spec : ∀ name : List Nat,
    [46].intercalate (splitDot name) = name ∧ ∀ p ∈ splitDot name, 46 ∉ p
  | [] => by simp [splitDot]
  | c :: r => by
    obtain ⟨ih1, ih2⟩ := splitDot_spec r
    unfold splitDot
    by_cases hc : c = 46
    · subst hc
      rw [if_pos rfl]
      refine ⟨?_, ?_⟩
      · have hne := splitDot_ne_nil r
        obtain ⟨p, ps, hp⟩ : ∃ p ps, splitDot r = p :: ps := by
          cases h : splitDot r with
          | nil => exact absurd h hne
          | cons p ps => exact ⟨p, ps, rfl⟩
        rw [hp] at ih1 ⊢
        simp only [List.intercalate_cons_cons, List.nil_append, List.singleton_append]
        rw [← ih1]
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp
        · exact ih2 p hp
    · rw [if_neg hc]
      cases h : splitDot r with
      | nil => exact absurd h (splitDot_ne_nil r)
      | cons p ps =>
        simp only
        rw [h] at ih1 ih2
        refine ⟨?_, ?_⟩
        · cases ps with
          | nil => simp at ih1 ⊢; exact ih1
          | cons q qs =>
            simp only [List.intercalate_cons_cons] at ih1 ⊢
            rw [← ih1]; simp
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp only [List.mem_cons, not_or]
            exact ⟨fun e => hc e.symm, ih2 p (by simp)⟩
          · exact ih2 x (by simp [hx])

theorem getPath_cons (ga : UV → List Nat → UM UV) (o : UV) (p : List Nat) (ps : List (List Nat)) (s : US) :
    getPath ga o (p :: ps) s = match ga o p s with
      | .error e s1 => .error e s1
      | .ok o' s1 => getPath ga o' ps s1 := by
  show (ga o p >>= fun o' => getPath ga o' ps) s = _
  rw [run_bind]
  cases ga o p s <;> rfl

/-! ## `find_class` -/

/-- `sys.modules[module]` as a result. -/
def modRes (pr : Nat → Bool) (module : List Nat) (s : US) : EStateM.Result PyExc US UV :=
  match s.mods.lookup module with
  | some m => .ok m s
  | none => .error (.keyError (strRepr pr module)) s

theorem modLookup_eq (pr : Nat → Bool) (module : List Nat) (s : US) :
    modLookup pr module s = modRes pr module s := by
  unfold modLookup modRes
  rw [run_bind, run_get]
  simp only
  cases s.mods.lookup module <;> rfl

/-- **`find_class`** (`Lib/pickle.py:1709-1726`) with **`_getattribute`** (:331-334): the
audit hooks run first (their exception propagates); `self.proto` is read after them: below
3 with `self.fix_imports` (also state, read then, never before the hooks), `NAME_MAPPING[(module, name)]` renames both, else
`IMPORT_MAPPING[module]` the module; `__import__(module, level=0)` (its exception
propagates); `self.proto` is read again: at 4 or more with a `.` in the name,
`sys.modules[module]` (`KeyError(repr(module))`) and `getattr` along `name.split('.')`
inside `try`, where an `AttributeError` (any subclass, by `isAttr`) becomes
`AttributeError("Can't resolve path 'name' on module 'module'")` and anything else
propagates; otherwise `getattr(sys.modules[module], name)` with its outcome unchanged. The
split is exact: its parts joined by `.` give the name and contain no `.`. -/
def FindClassSpec : Prop :=
  (∀ (E : FEnv) (module name : List Nat) (s : US), uFindClass E module name s =
    match E.audit module name s with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      let mn := if s1.proto < 3 ∧ s1.fix then compatMap E module name else (module, name)
      match E.imp mn.1 s1 with
      | .error e s2 => .error e s2
      | .ok _ s2 =>
        if s2.proto ≥ 4 ∧ 46 ∈ mn.2 then
          let r : EStateM.Result PyExc US UV := match modRes E.pr mn.1 s2 with
            | .error e s3 => .error e s3
            | .ok m s3 => getPath E.ga m (splitDot mn.2) s3
          match r with
          | .ok v s4 => .ok v s4
          | .error e s4 =>
            if E.isAttr e then
              .error (attributeError s!"Can't resolve path {strRepr E.pr mn.2} on module {strRepr E.pr mn.1}") s4
            else .error e s4
        else
          match s2.mods.lookup mn.1 with
          | some m => E.ga m mn.2 s2
          | none => .error (.keyError (strRepr E.pr mn.1)) s2) ∧
  (∀ (E : FEnv) (module name : List Nat), compatMap E module name =
    match E.nameMap.lookup (module, name) with
    | some mn => mn
    | none => match E.importMap.lookup module with
      | some m => (m, name)
      | none => (module, name)) ∧
  (∀ name : List Nat, [46].intercalate (splitDot name) = name ∧ ∀ p ∈ splitDot name, 46 ∉ p) ∧
  (∀ (ga : UV → List Nat → UM UV) (o : UV) (s : US), getPath ga o [] s = .ok o s) ∧
  (∀ (ga : UV → List Nat → UM UV) (o : UV) (p : List Nat) (ps : List (List Nat)) (s : US),
    getPath ga o (p :: ps) s = match ga o p s with
      | .error e s1 => .error e s1
      | .ok o' s1 => getPath ga o' ps s1)

theorem findClassSpec_proven : FindClassSpec := by
  refine ⟨?_, fun _ _ _ => rfl, splitDot_spec, fun _ _ _ => rfl, getPath_cons⟩
  intro E module name s
  unfold uFindClass
  rw [run_bind]
  rcases E.audit module name s with ⟨_, s1⟩ | ⟨e, s1⟩
  · simp only
    rw [run_bind, run_get]
    simp only
    rw [run_bind]
    rcases E.imp _ s1 with ⟨_, s2⟩ | ⟨e, s2⟩
    · simp only
      rw [run_bind, run_get]
      simp only
      by_cases hp : s2.proto ≥ 4 ∧ 46 ∈ (if s1.proto < 3 ∧ s1.fix then compatMap E module name else (module, name)).2
      · rw [if_pos hp, if_pos hp, run_tryCatch, run_bind, modLookup_eq]
        cases hm : modRes E.pr _ s2 with
        | ok m s3 =>
          simp only
          rcases getPath E.ga m _ s3 with ⟨v, s4⟩ | ⟨e, s4⟩
          · rfl
          · simp only; split <;> rfl
        | error e s3 =>
          simp only; split <;> rfl
      · rw [if_neg hp, if_neg hp, run_bind, modLookup_eq]
        unfold modRes
        cases s2.mods.lookup _ <;> rfl
    · rfl
  · rfl

/-! ## `load_global`, `load_stack_global` -/

/-- **`load_global`** (`Lib/pickle.py:1664-1668`), for every file, `self.find_class` (any
action) and state: `self.readline()[:-1].decode('utf-8')` for the module, and only then the
second line for the name (so a `UnicodeDecodeError` in the module line comes before a
second read); then `self.find_class(module, name)`, its answer pushed with `self.append`
looked up after the call. -/
def LoadGlobalUSpec : Prop :=
  ∀ (F : File) (fc : List Nat → List Nat → UM UV) (s : US), uLoadGlobal F fc s =
    match uReadline F s with
    | .error e s1 => .error e s1
    | .ok l1 s1 =>
      match decUtf8 l1.dropLast with
      | .error e => .error e s1
      | .ok m =>
        match uReadline F s1 with
        | .error e s2 => .error e s2
        | .ok l2 s2 =>
          match decUtf8 l2.dropLast with
          | .error e => .error e s2
          | .ok n =>
            match fc m n s2 with
            | .error e s3 => .error e s3
            | .ok v s3 => .ok () (appendAt s3 v)

theorem loadGlobalUSpec_proven : LoadGlobalUSpec := by
  intro F fc s
  unfold uLoadGlobal
  rw [run_bind]
  rcases uReadline F s with ⟨l1, s1⟩ | ⟨e, s1⟩
  · simp only
    rw [run_bind]
    cases decUtf8 l1.dropLast with
    | error e => rfl
    | ok m =>
      simp only [liftPy, run_pure]
      rw [run_bind]
      rcases uReadline F s1 with ⟨l2, s2⟩ | ⟨e, s2⟩
      · simp only
        rw [run_bind]
        cases decUtf8 l2.dropLast with
        | error e => rfl
        | ok n =>
          simp only [liftPy, run_pure]
          rw [run_bind]
          rcases fc m n s2 with ⟨v, s3⟩ | ⟨e, s3⟩
          · rfl
          · rfl
      · rfl
  · rfl

/-- **`load_stack_global`** (`Lib/pickle.py:1671-1676`), for every `self.find_class` and
state: pop the name, pop the module (`IndexError` each); unless both are exactly `str`,
`UnpicklingError('STACK_GLOBAL requires str')` with both popped; then `self.append` is
looked up and `self.find_class(module, name)` runs; its answer goes to the list
`self.append` was bound to before the call. -/
def LoadStackGlobalUSpec : Prop :=
  ∀ (fc : List Nat → List Nat → UM UV) (s : US), uLoadStackGlobal fc s =
    match s.stack with
    | [] => .error (.indexError "pop from empty list") s
    | name :: r =>
      match r with
      | [] => .error (.indexError "pop from empty list") (withStack s r s)
      | module :: r' =>
        match name, module with
        | .str n, .str m =>
          match fc m n (withStack s r' s) with
          | .error e s3 => .error e s3
          | .ok v s3 => .ok () { s3 with lists := setList s.aid (v :: s3.list s.aid) s3.lists }
        | _, _ => .error (unpicklingError "STACK_GLOBAL requires str") (withStack s r' s)

theorem loadStackGlobalUSpec_proven : LoadStackGlobalUSpec := by
  intro fc s
  unfold uLoadStackGlobal
  rw [run_bind, run_get]
  simp only
  rw [run_bind, popFrom_sid]
  cases hst : s.stack with
  | nil => rfl
  | cons name r =>
    simp only
    rw [run_bind, run_get]
    simp only
    have hl := withStack_stack hst r
    rw [run_bind, popFrom_sid, hl]
    cases r with
    | nil => rfl
    | cons module r' =>
      simp only
      rw [withStack_twice]
      cases name <;> cases module <;> try rfl
      simp only
      rw [run_bind, run_get]
      simp only
      rw [run_bind]
      rcases fc _ _ _ with ⟨v, s3⟩ | ⟨e, s3⟩ <;> rfl

/-! ## `get_extension` and `load_ext1/2/4` -/

/-- **`get_extension`** (`Lib/pickle.py:1694-1707`), for every `self.find_class`, code and
state: a code in `_extension_cache` pushes the cached object (nothing else runs); a code
not in `copyreg._inverted_registry` raises `UnpicklingError('EXT specifies code <= 0')` for
`code <= 0` and `ValueError('unregistered extension code N')` otherwise; else
`self.find_class(module, name)` (its exception propagates, nothing cached), the answer
stored in `_extension_cache` (a dict store) and pushed with `self.append` looked up then. -/
def GetExtensionSpec : Prop :=
  ∀ (fc : List Nat → List Nat → UM UV) (code : Int) (s : US), uGetExtension fc code s =
    match s.extCache.lookup code with
    | some obj => .ok () (appendAt s obj)
    | none =>
      match s.invReg.lookup code with
      | none =>
        if code ≤ 0 then .error (unpicklingError "EXT specifies code <= 0") s
        else .error (.valueError s!"unregistered extension code {code}") s
      | some (m, n) =>
        match fc m n s with
        | .error e s1 => .error e s1
        | .ok obj s1 => .ok () (appendAt { s1 with extCache := extSet code obj s1.extCache } obj)

theorem getExtensionSpec_proven : GetExtensionSpec := by
  intro fc code s
  unfold uGetExtension
  rw [run_bind, run_get]
  simp only
  cases s.extCache.lookup code with
  | some obj => rfl
  | none =>
    simp only
    rw [run_bind, run_get]
    simp only
    cases s.invReg.lookup code with
    | none => simp only; split <;> rfl
    | some mn =>
      obtain ⟨m, n⟩ := mn
      simp only
      rw [run_bind]
      rcases fc m n s with ⟨obj, s1⟩ | ⟨e, s1⟩
      · rfl
      · rfl

/-- **`load_ext1`**, **`load_ext2`**, **`load_ext4`** (`Lib/pickle.py:1679-1691`): the code is
`self.read(1)[0]` (`IndexError` on an empty answer), `unpack('<H', self.read(2))` and the
signed `unpack('<i', self.read(4))` (`struct.error` on another length), then
`get_extension(code)` on the state the read left. -/
def LoadExtSpec : Prop :=
  (∀ (F : File) (fc : List Nat → List Nat → UM UV) (s : US), uLoadExt1 F fc s =
    match uRead F 1 s with
    | .error e s1 => .error e s1
    | .ok [] s1 => .error (.indexError "index out of range") s1
    | .ok (b :: _) s1 => uGetExtension fc b.toNat s1) ∧
  (∀ (F : File) (fc : List Nat → List Nat → UM UV) (s : US), uLoadExt2 F fc s =
    match uRead F 2 s with
    | .error e s1 => .error e s1
    | .ok d s1 =>
      if d.length ≠ 2 then .error (structError "unpack requires a buffer of 2 bytes") s1
      else uGetExtension fc (leNat d) s1) ∧
  (∀ (F : File) (fc : List Nat → List Nat → UM UV) (s : US), uLoadExt4 F fc s =
    match uRead F 4 s with
    | .error e s1 => .error e s1
    | .ok d s1 =>
      if d.length ≠ 4 then .error (structError "unpack requires a buffer of 4 bytes") s1
      else uGetExtension fc (leInt d) s1)

theorem loadExtSpec_proven : LoadExtSpec := by
  refine ⟨fun F fc s => ?_, fun F fc s => ?_, fun F fc s => ?_⟩
  · unfold uLoadExt1
    rw [run_bind, uRead1_eq, read1Spec]
    rcases uRead F 1 s with ⟨d, s1⟩ | ⟨e, s1⟩
    · cases d <;> rfl
    · rfl
  · unfold uLoadExt2
    rw [run_bind, uUnpack_eq, unpackSpec]
    rcases uRead F 2 s with ⟨d, s1⟩ | ⟨e, s1⟩
    · simp only
      by_cases hl : d.length = 2
      · rw [if_pos hl, if_neg (by simpa using hl)]
      · rw [if_neg hl, if_pos (by simpa using hl)]; rfl
    · rfl
  · unfold uLoadExt4
    rw [run_bind, uUnpack_eq, unpackSpec]
    rcases uRead F 4 s with ⟨d, s1⟩ | ⟨e, s1⟩
    · simp only
      by_cases hl : d.length = 4
      · rw [if_pos hl, if_neg (by simpa using hl)]
      · rw [if_neg hl, if_pos (by simpa using hl)]; rfl
    · rfl

/-! ## `_instantiate`, `load_inst`, `load_obj` -/

/-- The test of `_instantiate` (:1624-1625): `args` (a non-empty list), or `klass` not a
type, or `hasattr(klass, '__getinitargs__')` (an `AttributeError` is `False`, any other
exception propagates). -/
def instCond (I : IEnv) (klass : UV) (a : Nat) (s : US) : EStateM.Result PyExc US Bool :=
  if s.list a ≠ [] then .ok true s
  else if ¬ I.isType klass then .ok true s
  else match I.ga klass nameGIA s with
    | .ok _ s1 => .ok true s1
    | .error e s1 => if I.isAttr e then .ok false s1 else .error e s1

/-- **`_instantiate`** (`Lib/pickle.py:1623-1633`), for every callback and state: when the
test holds, `klass(*args)` with the list's items at the time of the call; a `TypeError`
(any subclass) looks up `klass.__name__`, formats it with `%s`, and raises a new
`TypeError` whose two arguments are `'in constructor for NAME: MSG'` and the traceback (its
`str` is the tuple's `repr`); other exceptions propagate; otherwise `klass.__new__(klass)`.
The value is pushed with `self.append` looked up after the call. -/
def InstantiateSpec : Prop :=
  ∀ (I : IEnv) (klass : UV) (a : Nat) (s : US), uInstantiate I klass a s =
    match instCond I klass a s with
    | .error e s1 => .error e s1
    | .ok true s1 =>
      match I.call klass (s1.list a).reverse s1 with
      | .ok v s2 => .ok () (appendAt s2 v)
      | .error err s2 =>
        if I.isTypeErr err then
          match I.ga klass nameName s2 with
          | .error e s3 => .error e s3
          | .ok nv s3 =>
            match I.str nv s3 with
            | .error e s4 => .error e s4
            | .ok nm s4 => .error (ctorError I.pr s!"in constructor for {nm}: {err.message}") s4
        else .error err s2
    | .ok false s1 =>
      match I.new0 klass s1 with
      | .error e s2 => .error e s2
      | .ok v s2 => .ok () (appendAt s2 v)

theorem instCond_eq (I : IEnv) (klass : UV) (a : Nat) (s : US) :
    uInstCond I klass a s = instCond I klass a s := by
  unfold uInstCond instCond
  rw [run_bind, run_get]
  simp only
  by_cases h1 : s.list a ≠ []
  · rw [if_pos h1, if_pos h1]; rfl
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : ¬ I.isType klass = true
    · rw [if_pos h2, if_pos h2]; rfl
    · rw [if_neg h2, if_neg h2]
      unfold hasAttr
      rw [run_tryCatch, run_bind]
      rcases I.ga klass nameGIA s with ⟨_, s1⟩ | ⟨e, s1⟩
      · rfl
      · simp only; split <;> rfl

theorem instantiateSpec_proven : InstantiateSpec := by
  intro I klass a s
  unfold uInstantiate
  rw [run_bind, instCond_eq]
  rcases instCond I klass a s with ⟨b, s1⟩ | ⟨e, s1⟩
  · cases b with
    | true =>
      simp only
      rw [run_bind]
      unfold uInstValue
      rw [if_pos rfl, run_tryCatch, run_bind, run_get]
      simp only
      rcases I.call klass _ s1 with ⟨v, s2⟩ | ⟨err, s2⟩
      · rfl
      · simp only
        by_cases ht : I.isTypeErr err = true
        · rw [if_pos ht, if_pos ht, run_bind]
          rcases I.ga klass nameName s2 with ⟨nv, s3⟩ | ⟨e, s3⟩
          · simp only
            rw [run_bind]
            rcases I.str nv s3 with ⟨nm, s4⟩ | ⟨e, s4⟩ <;> rfl
          · rfl
        · rw [if_neg ht, if_neg ht]; rfl
    | false =>
      simp only
      rw [run_bind]
      unfold uInstValue
      rw [if_neg (by decide)]
      rcases I.new0 klass s1 with ⟨v, s2⟩ | ⟨e, s2⟩ <;> rfl
  · rfl

/-- **`load_inst`** (`Lib/pickle.py:1635-1639`), for every file, `self.find_class` and
callbacks: the module line and then the name line, each `readline()[:-1].decode('ascii')`
(the module decoded before the second read); `self.find_class(module, name)`; only then
`self.pop_mark()` (`IndexError` on an empty metastack, so a `find_class` that re-enters
`load_mark` changes which list is popped), then `_instantiate(klass, items)`. -/
def LoadInstSpec : Prop :=
  ∀ (F : File) (fc : List Nat → List Nat → UM UV) (I : IEnv) (s : US), uLoadInst F fc I s =
    match uReadline F s with
    | .error e s1 => .error e s1
    | .ok l1 s1 =>
      match decodeAscii l1.dropLast with
      | .error e => .error e s1
      | .ok m =>
        match uReadline F s1 with
        | .error e s2 => .error e s2
        | .ok l2 s2 =>
          match decodeAscii l2.dropLast with
          | .error e => .error e s2
          | .ok n =>
            match fc m n s2 with
            | .error e s3 => .error e s3
            | .ok klass s3 =>
              match s3.metastack with
              | [] => .error (.indexError "pop from empty list") s3
              | mk :: r => uInstantiate I klass s3.sid { s3 with sid := mk, aid := mk, metastack := r }

theorem uPopMark_eq (s : US) : uPopMark s = match s.metastack with
    | [] => .error (.indexError "pop from empty list") s
    | mk :: r => .ok s.sid { s with sid := mk, aid := mk, metastack := r } := by
  unfold uPopMark
  rw [run_bind, run_get]
  simp only
  cases s.metastack <;> rfl

theorem loadInstSpec_proven : LoadInstSpec := by
  intro F fc I s
  unfold uLoadInst
  rw [run_bind]
  rcases uReadline F s with ⟨l1, s1⟩ | ⟨e, s1⟩
  · simp only
    rw [run_bind]
    cases decodeAscii l1.dropLast with
    | error e => rfl
    | ok m =>
      simp only [liftPy, run_pure]
      rw [run_bind]
      rcases uReadline F s1 with ⟨l2, s2⟩ | ⟨e, s2⟩
      · simp only
        rw [run_bind]
        cases decodeAscii l2.dropLast with
        | error e => rfl
        | ok n =>
          simp only [liftPy, run_pure]
          rw [run_bind]
          rcases fc m n s2 with ⟨klass, s3⟩ | ⟨e, s3⟩
          · simp only
            rw [run_bind, uPopMark_eq]
            cases s3.metastack <;> rfl
          · rfl
      · rfl
  · rfl

/-- **`load_obj`** (`Lib/pickle.py:1642-1646`), for every callback and state:
`self.pop_mark()` (`IndexError` on an empty metastack), `args.pop(0)` on the popped list
(`IndexError('pop from empty list')` when it is empty, with the mark already popped), then
`_instantiate(cls, args)` with the rest of that list. -/
def LoadObjSpec : Prop :=
  ∀ (I : IEnv) (s : US), uLoadObj I s =
    match s.metastack with
    | [] => .error (.indexError "pop from empty list") s
    | mk :: r =>
      let s1 := { s with sid := mk, aid := mk, metastack := r }
      match (s.list s.sid).reverse with
      | [] => .error (.indexError "pop from empty list") s1
      | cls :: rest => uInstantiate I cls s.sid { s1 with lists := setList s.sid rest.reverse s1.lists }

theorem loadObjSpec_proven : LoadObjSpec := by
  intro I s
  unfold uLoadObj
  rw [run_bind, uPopMark_eq]
  cases s.metastack with
  | nil => rfl
  | cons mk r =>
    simp only
    rw [run_bind]
    unfold popFirst
    rw [run_bind, run_get]
    simp only [US.list]
    cases (((s.lists.lookup s.sid).getD []).reverse) with
    | nil => rfl
    | cons cls rest => rfl

end PyLean.Pickle.U

namespace PyLean.Pickle.U

open PyLean PyLean.Pickle

/-! ## The constructor `TypeError`: C vs Python -/

/-- C's `instantiate` (`Modules/_pickle.c`) calls the class and lets its exception through;
the twin property is that `_instantiate` does too: whenever `klass(*args)` raises a
`TypeError`, `_instantiate` raises that same `TypeError` (same message). Refuted: pickle.py
raises a new `TypeError` whose arguments are `'in constructor for NAME: MSG'` and the
traceback. -/
def InstantiateTypeErrorTwin : Prop :=
  ∀ (I : IEnv) (klass : UV) (a : Nat) (s : US) (m : String),
    (∀ args t, I.call klass args t = .error (.typeError m) t) → I.isTypeErr (.typeError m) = true →
    s.list a ≠ [] → ∃ t, uInstantiate I klass a s = .error (.typeError m) t

/-- The counterexample: a class named `C` whose constructor raises `TypeError('boom')`,
called with one argument. -/
def ctorEnv : IEnv where
  call := fun _ _ => throw (.typeError "boom")
  new0 := fun k => pure k
  isType := fun _ => true
  ga := fun _ _ => pure (.str [67])
  isAttr := fun _ => false
  isTypeErr := fun e => e.className == "TypeError"
  str := fun _ => pure "C"
  pr := fun _ => true

theorem instantiateTypeErrorTwin_refuted : ¬ InstantiateTypeErrorTwin := by
  intro h
  let s : US := { lists := [(0, [.obj 1])] }
  obtain ⟨t, ht⟩ := h ctorEnv (.obj 0) 0 s "boom" (fun _ _ => rfl) rfl (by decide)
  rw [instantiateSpec_proven] at ht
  have hc : instCond ctorEnv (.obj 0) 0 s = .ok true s := rfl
  rw [hc] at ht
  have hm : ctorError (fun _ => true) "in constructor for C: boom" ≠ .typeError "boom" := by decide
  change EStateM.Result.error (ctorError (fun _ => true) "in constructor for C: boom") s = _ at ht
  injection ht with h1 _
  exact hm h1

end PyLean.Pickle.U
