import PyLean.Pickle.PProps

/-!
`_Pickler.save` and `_Pickler.save_float` over user callbacks (`PModel.lean`): the exact
outcome for every environment and state, pinned on concrete environments (including
callbacks that rebind `self.reducer_override` or assign the object's class mid-save), the C
twin's message for an object with neither `__reduce_ex__` nor `__reduce__`, which the Python
pickler does not give, and the C twin's once-per-dump read of `reducer_override`, which the
Python pickler does not do.
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- A concrete environment: object `5` of class `50` (named `X`, its metaclass `type` is
`51`) unless user code assigned it class `53` (`int`, whose `dispatch` entry logs `disp`);
`__reduce_ex__` answers `red` (a bound method `7`) or is missing; calling it returns `rv`;
object `30` is a `str`, `40` a 2-tuple `(60, 61)`, `41` a 1-tuple, `42` an int; `save_reduce`
and `save_global` log their arguments. User code's changes (`PS.user`): `ro` is
`self.reducer_override = R` (`R` logs and returns `NotImplemented`); `pidSetsRo` makes
`persistent_id` set it; `roSetsCls` makes `R` assign object `5` the class `53`. -/
def E1 (red : Bool) (rv : Nat) : SEnv where
  pid _ := fun s => .ok noneId
    (if s.user.lookup "pidSetsRo" = some 1 then { s with user := ("ro", 1) :: s.user } else s)
  savePers p := fun s => .ok () { s with log := s.log ++ [("pers", [p])] }
  ro s := if s.user.lookup "ro" = some 1 then
      some (fun o t => .ok notImplId { t with
        log := t.log ++ [("ro", [o])]
        user := (if t.user.lookup "roSetsCls" = some 1 then ("cls5", 53) :: t.user else t.user) })
    else none
  ty s o := if o = 5 then (s.user.lookup "cls5").getD 50 else if o = 50 then 51 else if o = 30 then 52
    else if o = 42 then 53 else 54
  disp _ t := if t = 53 then some (fun o s => .ok () { s with log := s.log ++ [("disp", [o])] }) else none
  dtGet _ := fun s => .ok none s
  isMeta _ t := t = 51
  ga _ nm := fun s => if red ∧ nm = nameReduceEx then .ok 7 s else .error ⟨attributeError "a", [], []⟩ s
  isAttr e := e.className == "AttributeError"
  call1 _ _ := fun s => .ok rv s
  callP _ p := fun s => .ok rv { s with log := s.log ++ [("rex", [p])] }
  call0 _ := fun s => .ok rv s
  tyStr _ o := o = 30
  tyTuple _ o := o = 40 ∨ o = 41
  clsStr _ _ := false
  clsTuple _ _ := false
  len o := fun s => .ok (if o = 40 then 2 else 1) s
  items o := fun s => .ok (if o = 40 then [60, 61] else [60]) s
  saveReduce args o := fun s => .ok () { s with log := s.log ++ [("sr", args ++ [o])] }
  saveGlobal o n := fun s => .ok () { s with log := s.log ++ [("sg", o :: n.toList)] }
  tname _ x := if x = 5 then "X" else if x = 50 then "type" else if x = 42 then "int" else "?"

/-- **`_Pickler.save(obj, save_persistent_id)`** (`Lib/pickle.py:562-634`), for every file
`write`, `self.persistent_id`, `self.save_pers`, `reducer_override`, `dispatch` entry,
dispatch table, attribute lookup, reduction call, `len`, unpacking, `save_reduce` and
`save_global` (each any action: raising, re-entering) and state: `self.framer.commit_frame()`
(its exception propagates); with `save_persistent_id` the persistent id, and a non-`None`
one goes to `save_pers` alone; an object in the memo (read after those calls) gets
`self.get(index)` through the framer; else `getattr(self, 'reducer_override')`, read in the
state the persistent id left (so one that `persistent_id` set is called in this same save),
called with the object; `NotImplemented` (or none) goes by type: `type(obj)` and
`self.dispatch` read in the state `reducer_override` left (so a class it assigned is the one
dispatched on): the exact type's `dispatch` entry, else the dispatch table's reduction called
with the object, else `save_global(obj)` for a class whose metaclass subclasses `type` (read
after the table's `get`), else `getattr(obj, '__reduce_ex__')` called with `self.proto` as it
is then, else `__reduce__()`, else `PicklingError("Can't pickle <_T(type(obj))> object")`
(an `AttributeError` of a lookup means missing and is freed, any other exception propagates);
the reduce value: a `str` (by `isinstance`, whose `__class__` lookup may run user code) gives
`save_global(obj, rv)`; else, every exception getting the note `when serializing <_T(obj)>
object` (`_T` formatted when the `except` runs), a non-tuple `PicklingError('__reduce__ must
return a string or tuple, not <_T(rv)>')`, a length outside 2-6 `PicklingError('tuple
returned by __reduce__ must contain 2 through 6 elements')`, else `save_reduce(*rv,
obj=obj)`. Pinned on `E1`: a 2-tuple reaches `save_reduce` with `self.proto` passed to
`__reduce_ex__`; a str reaches `save_global`; a 1-tuple and an int raise their
`PicklingError`s with the note; a memo hit at protocol 2 writes `h\x03`; a `persistent_id`
that sets `self.reducer_override` gets it called in the same save; a `reducer_override` that
assigns the object's class sends it to the new class's `dispatch` entry. -/
def SaveSpec : Prop :=
  (∀ (fw : FileW) (E : SEnv) (o : Nat) (spid : Bool) (s : PS), pSave fw E o spid s =
    match fCommit fw false s with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      let rp : EStateM.Result PErr PS Nat := if spid then E.pid o s1 else .ok 0 s1
      match rp with
      | .error e s2 => .error e s2
      | .ok pid s2 =>
        if pid ≠ 0 then E.savePers pid s2
        else
          match s2.memo.lookup o with
          | some idx =>
            match pGet s2 idx with
            | .ok d => fWrite fw d s2
            | .error e => .error ⟨e, [], []⟩ s2
          | none => pSaveFresh E o s2) ∧
  (∀ (E : SEnv) (o : Nat) (s2 : PS), pSaveFresh E o s2 =
    let rr : EStateM.Result PErr PS Nat :=
      match E.ro s2 with
      | some r => r o s2
      | none => .ok 1 s2
    match rr with
    | .error e s3 => .error e s3
    | .ok rv s3 => if rv = 1 then pSaveByType E o s3 else pReduceValue E o rv s3) ∧
  (∀ (E : SEnv) (o : Nat) (s : PS), pSaveByType E o s =
    match E.disp s (E.ty s o) with
    | some f => f o s
    | none =>
      match E.dtGet (E.ty s o) s with
      | .error e s1 => .error e s1
      | .ok (some r) s1 =>
        match E.call1 r o s1 with
        | .error e s2 => .error e s2
        | .ok rv s2 => pReduceValue E o rv s2
      | .ok none s1 =>
        if E.isMeta s1 (E.ty s o) then E.saveGlobal o none s1
        else
          match getOpt E o nameReduceEx s1 with
          | .error e s2 => .error e s2
          | .ok (some r) s2 =>
            match E.callP r s2.proto s2 with
            | .error e s3 => .error e s3
            | .ok rv s3 => pReduceValue E o rv s3
          | .ok none s2 =>
            match getOpt E o nameReduce s2 with
            | .error e s3 => .error e s3
            | .ok (some r) s3 =>
              match E.call0 r s3 with
              | .error e s4 => .error e s4
              | .ok rv s4 => pReduceValue E o rv s4
            | .ok none s3 => .error ⟨picklingError s!"Can't pickle {E.tname s3 (E.ty s o)} object", [], []⟩ s3) ∧
  (∀ (E : SEnv) (o rv : Nat) (s : PS), pReduceValue E o rv s =
    match isInst E E.tyStr E.clsStr rv s with
    | .error e s1 => .error e s1
    | .ok true s1 => E.saveGlobal o (some rv) s1
    | .ok false s1 =>
      let r : EStateM.Result PErr PS Unit :=
        match isInst E E.tyTuple E.clsTuple rv s1 with
        | .error e s2 => .error e s2
        | .ok false s2 =>
          .error ⟨picklingError s!"__reduce__ must return a string or tuple, not {E.tname s2 rv}", [], []⟩ s2
        | .ok true s2 =>
          match E.len rv s2 with
          | .error e s3 => .error e s3
          | .ok l s3 =>
            if ¬ (2 ≤ l ∧ l ≤ 6) then
              .error ⟨picklingError "tuple returned by __reduce__ must contain 2 through 6 elements", [], []⟩ s3
            else
              match E.items rv s3 with
              | .error e s4 => .error e s4
              | .ok args s4 => E.saveReduce args o s4
      match r with
      | .ok u s5 => .ok u s5
      | .error e s5 => .error { e with notes := e.notes ++ [s!"when serializing {E.tname s5 o} object"] } s5) ∧
  (∀ (E : SEnv) (o : Nat) (nm : List Nat) (s : PS), getOpt E o nm s =
    match E.ga o nm s with
    | .ok v s1 => .ok (some v) s1
    | .error e s1 => if E.isAttr e.exc then .ok none (dropErr e s1) else .error e s1) ∧
  (∀ (E : SEnv) (tyOk : PS → Nat → Bool) (clsOk : Nat → Nat → Bool) (o : Nat) (s : PS), isInst E tyOk clsOk o s =
    if tyOk s o then .ok true s
    else match E.ga o nameClassP s with
      | .ok c s1 => .ok (clsOk o c) s1
      | .error e s1 => if E.isAttr e.exc then .ok false (dropErr e s1) else .error e s1) ∧
  (pSave logFw (E1 true 40) 5 true { proto := 2, bin := true } =
    .ok () { proto := 2, bin := true, log := [("rex", [2]), ("sr", [60, 61, 5])] }) ∧
  (pSave logFw (E1 true 30) 5 true { proto := 2, bin := true } =
    .ok () { proto := 2, bin := true, log := [("rex", [2]), ("sg", [5, 30])] }) ∧
  (pSave logFw (E1 true 41) 5 true { proto := 2, bin := true } =
    .error ⟨picklingError "tuple returned by __reduce__ must contain 2 through 6 elements",
      ["when serializing X object"], []⟩ { proto := 2, bin := true, log := [("rex", [2])] }) ∧
  (pSave logFw (E1 true 42) 5 true { proto := 2, bin := true } =
    .error ⟨picklingError "__reduce__ must return a string or tuple, not int",
      ["when serializing X object"], []⟩ { proto := 2, bin := true, log := [("rex", [2])] }) ∧
  (pSave logFw (E1 true 40) 5 true { proto := 2, bin := true, memo := [(5, 3)] } =
    .ok () { proto := 2, bin := true, memo := [(5, 3)], log := [("w", [0x68, 3])] }) ∧
  (pSave logFw (E1 true 40) 50 true { proto := 2, bin := true } =
    .ok () { proto := 2, bin := true, log := [("sg", [50])] }) ∧
  (pSave logFw (E1 true 40) 5 true { proto := 2, bin := true, user := [("pidSetsRo", 1)] } =
    .ok () { proto := 2, bin := true, user := [("ro", 1), ("pidSetsRo", 1)],
             log := [("ro", [5]), ("rex", [2]), ("sr", [60, 61, 5])] }) ∧
  (pSave logFw (E1 true 40) 5 true { proto := 2, bin := true, user := [("ro", 1), ("roSetsCls", 1)] } =
    .ok () { proto := 2, bin := true, user := [("cls5", 53), ("ro", 1), ("roSetsCls", 1)],
             log := [("ro", [5]), ("disp", [5])] })

theorem saveSpec_proven : SaveSpec := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro E tyOk clsOk o s
  unfold isInst getOpt
  split
  · rfl
  · rcases E.ga o nameClassP s with ⟨c, s1⟩ | ⟨e, s1⟩
    · rfl
    · simp only
      cases E.isAttr e.exc <;> rfl

/-- The C twin's message for an object with no `dispatch` entry, no dispatch-table entry, not
a class, and neither `__reduce_ex__` nor `__reduce__`: `"Can't pickle %T object"` of the
object (`Modules/_pickle.c:4802-4803`), the name of `type(obj)`. The Python `save()` formats
`_T(t)` with `t = type(obj)` (`Lib/pickle.py:612`), the name of `type(type(obj))`, so it
says `Can't pickle type object` for an instance of a plain class `X`. Refuted on `E1 false`:
object `5` of class `X`, whose metaclass is `type`. -/
def SaveNoReduceMessage : Prop :=
  ∀ (fw : FileW) (E : SEnv) (o : Nat) (s : PS),
    E.ro s = none → E.disp s (E.ty s o) = none → (∀ t, E.dtGet t s = .ok none s) →
    E.isMeta s (E.ty s o) = false →
    (∀ nm, E.ga o nm s = .error ⟨attributeError "a", [], []⟩ s) → E.isAttr (attributeError "a") = true →
    s.frame = none → s.memo.lookup o = none →
    pSave fw E o false s = .error ⟨picklingError s!"Can't pickle {E.tname s o} object", [], []⟩ s

theorem saveNoReduceMessage_refuted : ¬ SaveNoReduceMessage := by
  intro h
  have h1 := h logFw (E1 false 0) 5 { proto := 2, bin := true } rfl rfl (fun _ => rfl) rfl
    (fun _ => rfl) rfl rfl rfl
  have hc : pSave logFw (E1 false 0) 5 false { proto := 2, bin := true } =
      .error ⟨picklingError "Can't pickle type object", [], []⟩ { proto := 2, bin := true } := rfl
  rw [hc] at h1
  have h2 := congrArg (fun r : EStateM.Result PErr PS Unit =>
    match r with | .error e _ => e.exc.message | .ok _ _ => "") h1
  revert h2
  decide

/-- `_pickle` reads `reducer_override` once, when `dump()` starts (`Modules/_pickle.c:4888-4893`,
kept in `self->reducer_override` until the dump ends, :4925), so within a dump that started
without one, no `reducer_override` is ever called. The statement, for the Python `save()`: a
save that starts with no `reducer_override` behaves as if there were none throughout (for
every file `write`, environment, object and state). Refuted on `E1` with a `persistent_id`
that sets `self.reducer_override`: the Python `save()` reads it after `persistent_id`
(`Lib/pickle.py:579`) and calls it in that same save. -/
def SaveRoReadOncePerDump : Prop :=
  ∀ (fw : FileW) (E : SEnv) (o : Nat) (s : PS), E.ro s = none →
    pSave fw E o true s = pSave fw { E with ro := fun _ => none } o true s

theorem saveRoReadOncePerDump_refuted : ¬ SaveRoReadOncePerDump := by
  intro h
  have h1 := h logFw (E1 true 40) 5 { proto := 2, bin := true, user := [("pidSetsRo", 1)] } rfl
  have hl : pSave logFw (E1 true 40) 5 true { proto := 2, bin := true, user := [("pidSetsRo", 1)] } =
      .ok () { proto := 2, bin := true, user := [("ro", 1), ("pidSetsRo", 1)],
               log := [("ro", [5]), ("rex", [2]), ("sr", [60, 61, 5])] } := rfl
  have hr : pSave logFw { E1 true 40 with ro := fun _ => none } 5 true
      { proto := 2, bin := true, user := [("pidSetsRo", 1)] } =
      .ok () { proto := 2, bin := true, user := [("ro", 1), ("pidSetsRo", 1)],
               log := [("rex", [2]), ("sr", [60, 61, 5])] } := rfl
  rw [hl, hr] at h1
  have h2 := congrArg (fun r : EStateM.Result PErr PS Unit =>
    match r with | .error _ s => s.log | .ok _ s => s.log) h1
  revert h2
  decide

/-- **`_Pickler.persistent_id(obj)`** (`Lib/pickle.py:636-638`), the default a subclass may
override: for every file `write`, environment, object and state, when `self.persistent_id` is
the default, `save(obj)` behaves exactly as `save(obj, save_persistent_id=False)`: no
persistent id is ever taken, `save_pers` never runs, and nothing else changes. Pinned: on
`E1`, a `persistent_id` answering `2` (not the default's `None`) sends the object to
`save_pers` alone. -/
def PersistentIdSpec : Prop :=
  (∀ (fw : FileW) (E : SEnv) (o : Nat) (s : PS), E.pid = pPersistentId →
    pSave fw E o true s = pSave fw E o false s) ∧
  (∀ (o : Nat) (s : PS), pPersistentId o s = .ok 0 s) ∧
  (pSave logFw { E1 true 40 with pid := fun _ s => .ok 2 s } 5 true { proto := 2, bin := true } =
    .ok () { proto := 2, bin := true, log := [("pers", [2])] })

theorem persistentIdSpec_proven : PersistentIdSpec := by
  refine ⟨?_, fun _ _ => rfl, rfl⟩
  intro fw E o s h
  unfold pSave
  rw [h]
  rfl

/-- **`_Pickler.save_float(obj)`** (`Lib/pickle.py:853-857`), for every file `write`, float
and state: with `self.bin`, `BINFLOAT` and `pack('>d', obj)` (the binary64 bits, big-endian)
through the framer; else `FLOAT`, `repr(obj)` and a newline. Pinned: `1.5` binary writes
`G?\xf8\0\0\0\0\0\0`, `-0.0` binary `G\x80\0\0\0\0\0\0\0`. -/
def SaveFloatSpec : Prop :=
  (∀ (fw : FileW) (x : Binary64.F64) (s : PS), pSaveFloat fw x s =
    if s.bin then fWrite fw (oBINFLOAT :: (leBytes x.bits 8).reverse) s
    else match Binary64.float_repr x with
      | some r => fWrite fw (oFLOAT :: r.map Nat.toUInt8 ++ [nl]) s
      | none => .error ⟨.modelFuel, [], []⟩ s) ∧
  (pSaveFloat logFw (Binary64.F64.ofBits 0x3FF8000000000000) { bin := true } =
    .ok () { bin := true, log := [("w", [0x47, 0x3f, 0xf8, 0, 0, 0, 0, 0, 0])] }) ∧
  (pSaveFloat logFw (Binary64.F64.ofBits 0x8000000000000000) { bin := true } =
    .ok () { bin := true, log := [("w", [0x47, 0x80, 0, 0, 0, 0, 0, 0, 0])] })

theorem saveFloatSpec_proven : SaveFloatSpec := ⟨fun _ _ _ => rfl, rfl, rfl⟩

end PyLean.Pickle.P
