import PyLean.AsyncioFut.TaskSpec1

/-!
# `current_task`, `all_tasks` and the task registries (`Lib/asyncio/tasks.py`) over Python's
# hash-table semantics (`TaskHash.lean`)

For every `Ops` (so for every user `__eq__`, which may return any object, raise, or run any code)
and every world (so for every hash of a `str` or identity-hashed object, every user `__hash__`, and
every probe and iteration order of the tables): the exact sequence of hashing, identity tests and
`__eq__` calls of each lookup, and what each outcome does. Then, for every `Ops` where no user code
can run and for every `Ops` where it does, results that separate the bodies from plausible wrong
ones (comparison by structure, no identity shortcut, no hash test, insertion-order iteration).
Every concrete clause was run on CPython 3.15.2 first.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

/-! ## Hashing and comparison -/

@[simp] theorem keyHash_run (what ty : String) (k : V) (w : CW) :
    keyHash what ty k w = match phash w hashFuel k with
      | .ok h => (w, .ok h)
      | .error e => hashErr what ty e w := by
  simp only [keyHash, run_bind, getW_run, bindR_ok]
  cases phash w hashFuel k <;> rfl

theorem hashFuel_succ : hashFuel = 63 + 1 := rfl
theorem cmpFuel_succ : cmpFuel = 63 + 1 := rfl

@[simp] theorem phash_none (w : CW) (n : Nat) : phash w (n + 1) .none = .ok 4238894112 := rfl
@[simp] theorem phash_bool (w : CW) (n : Nat) (b : Bool) :
    phash w (n + 1) (.bool b) = .ok (if b then 1 else 0) := rfl
@[simp] theorem phash_int (w : CW) (n : Nat) (k : Int) : phash w (n + 1) (.int k) = .ok (hashInt k) := rfl
@[simp] theorem phash_str (w : CW) (n : Nat) (s : String) : phash w (n + 1) (.str s) = .ok (w.hb (.str s)) := rfl
@[simp] theorem phash_afut (w : CW) (n i : Nat) : phash w (n + 1) (.afut i) = .ok (w.hb (.afut i)) := rfl
@[simp] theorem phash_loop (w : CW) (n i : Nat) : phash w (n + 1) (.loop i) = .ok (w.hb (.loop i)) := rfl
@[simp] theorem phash_coro (w : CW) (n i : Nat) : phash w (n + 1) (.coro i) = .ok (w.hb (.coro i)) := rfl
@[simp] theorem phash_set (w : CW) (n i : Nat) : phash w (n + 1) (.set i) = .error (.unhash "set") := rfl
@[simp] theorem phash_fset (w : CW) (n j : Nat) :
    phash w (n + 1) (.fset j) = (do let hs ← (w.sets j).mapM (phash w n); pure (fsetHash hs)) := rfl
@[simp] theorem phash_tup4 (w : CW) (n : Nat) (a b c d : V) :
    phash w (n + 1) (.tup4 a b c d) = (do let hs ← [a, b, c, d].mapM (phash w n); pure (tupHash hs)) := rfl
@[simp] theorem phash_ukey (w : CW) (n k : Nat) :
    phash w (n + 1) (.ukey k) = match w.uh k with
      | .ok h => .ok (userHash h)
      | .err c m => .error (.raised c m)
      | .nonInt => .error .nonInt
      | .of o => match phash w n o with
        | .ok h => .ok h
        | .error e => .error e := rfl

theorem hashInt_one : hashInt 1 = 1 := by decide
theorem hashInt_five : hashInt 5 = 5 := by decide
theorem hashInt_seven : hashInt 7 = 7 := by decide
theorem userHash_five : userHash 5 = 5 := by decide

theorem phash_fset1 (w : CW) (a : Nat) (h : w.sets a = [.int 1]) :
    phash w hashFuel (.fset a) = .ok (fsetHash [1]) := by
  rw [hashFuel_succ, phash_fset, h]
  simp only [List.mapM_cons, List.mapM_nil, phash_int, hashInt_one]
  rfl

theorem phash_fsetT (w : CW) (a : Nat) (h : w.sets a = [.bool true]) :
    phash w hashFuel (.fset a) = .ok (fsetHash [1]) := by
  rw [hashFuel_succ, phash_fset, h]
  simp only [List.mapM_cons, List.mapM_nil, phash_bool]
  rfl

theorem setContentsHash_T (w : CW) : setContentsHash w [.bool true] = .ok (fsetHash [1]) := rfl

@[simp] theorem pureEq_succ (w : CW) (n : Nat) (a b : V) :
    pureEq w (n + 1) a b = match numV a, numV b with
      | some x, some y => some (x == y)
      | _, _ =>
        match a, b with
        | .str s, .str t => some (s == t)
        | .fset i, .fset j | .fset i, .set j | .set i, .fset j | .set i, .set j =>
          setEqWith (pureEq w n) (w.sets i) (w.sets j)
        | .tup4 a1 a2 a3 a4, .tup4 b1 b2 b3 b4 => do
          let r1 ← pureEq w n a1 b1
          let r2 ← pureEq w n a2 b2
          let r3 ← pureEq w n a3 b3
          let r4 ← pureEq w n a4 b4
          pure (r1 && r2 && r3 && r4)
        | a, b => some (a == b) := rfl

/-- `frozenset({1}) == frozenset({True})` and `{True} == frozenset({1})`: both `True`. -/
theorem pureEq_fset1T (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true])
    (n : Nat) : pureEq w (n + 2) (.fset a) (.fset b) = some true ∧
      pureEq w (n + 2) (.set b) (.fset a) = some true := by
  simp [ha, hb, setEqWith, numV]

/-- **`PyObject_RichCompareBool(a, b, Py_EQ)`** (`Objects/object.c:1122-1146`) and
**`do_richcompare`** (`:1049-1095`), for every `Ops`: `a is b` gives `True` and runs nothing;
otherwise `type(a).__eq__(a, b)` (when `type(b)` is a proper subclass of `type(a)`, the
reflected `type(b).__eq__(b, a)` first), and when that returns `NotImplemented` the reflected
one, and when both do, `a is b`; the result's truth is read directly for a `bool` and through
`bool()` otherwise. `K`'s slot is its user `__eq__`; a tuple compares its items in order through
`PyObject_RichCompareBool`, the first unequal pair giving `False`. Each exception propagates. -/
def CmpSpec : Prop :=
  (∀ (P : Ops) (n : Nat) (a b : V) (w : CW),
    cmpBool P (n + 1) a b w =
      if a = b then (w, .ok true)
      else bindR (richCmp P (cmpBool P n) a b w) fun r w1 => cmpTruth P r w1) ∧
  (∀ (P : Ops) (items : V → V → M Bool) (a b : V) (w : CW),
    richCmp P items a b w =
      if subRev a b then
        bindR (slotEqI P items b a w) fun r w1 =>
        if r ≠ .notImpl then (w1, .ok r)
        else bindR (slotEqI P items a b w1) fun r w2 =>
          if r ≠ .notImpl then (w2, .ok r) else (w2, .ok (.bool (a = b)))
      else
        bindR (slotEqI P items a b w) fun r w1 =>
        if r ≠ .notImpl then (w1, .ok r)
        else bindR (slotEqI P items b a w1) fun r w2 =>
          if r ≠ .notImpl then (w2, .ok r) else (w2, .ok (.bool (a = b)))) ∧
  (∀ (P : Ops) (items : V → V → M Bool) (k : Nat) (b : V) (w : CW),
    slotEqI P items (.ukey k) b w = P.meth (.ukey k) .eq [b] w) ∧
  (∀ (P : Ops) (items : V → V → M Bool) (a1 a2 a3 a4 b1 b2 b3 b4 : V) (w : CW),
    slotEqI P items (.tup4 a1 a2 a3 a4) (.tup4 b1 b2 b3 b4) w =
      tupEq items [(a1, b1), (a2, b2), (a3, b3), (a4, b4)] w) ∧
  (∀ (items : V → V → M Bool) (a b : V) (rest : List (V × V)) (w : CW),
    tupEq items ((a, b) :: rest) w =
      bindR (items a b w) fun x w1 => if x then tupEq items rest w1 else (w1, .ok (.bool false))) ∧
  (∀ (P : Ops) (r : V) (w : CW), cmpTruth P r w = match r with
    | .bool x => (w, .ok x)
    | r => P.truth r w)

theorem cmpSpec_proven : CmpSpec := by
  refine ⟨fun P n a b w => ?_, fun P items a b w => ?_, fun P items k b w => rfl,
    fun P items a1 a2 a3 a4 b1 b2 b3 b4 w => rfl, fun items a b rest w => ?_, fun P r w => ?_⟩
  · simp only [cmpBool]
    try (split <;> rfl)
  · simp only [richCmp, run_bind, run_ite, bindR_ite, M.pure_run]
    try (split <;> rfl)
  · rw [tupEq]
    show (items a b >>= fun x => if x = true then tupEq items rest else pure (.bool false)) w = _
    simp only [M.bind_run]
    rcases items a b w with ⟨w1, e | x⟩
    · rfl
    · cases x <;> rfl
  · cases r <;> rfl

/-- A lookup probes the candidates in order: identity (when the table tests it), then the
comparison; the first match is returned; an exception of a comparison propagates. -/
theorem probe_cons {α} (key : α → V) (ident : Bool) (cmp : V → V → M Bool) (k : V)
    (p : Nat × α) (ps : List (Nat × α)) (w : CW) :
    probe key ident cmp k (p :: ps) w =
      if ident && key p.2 = k then (w, .ok (some p))
      else bindR (cmp (key p.2) k w) fun b w1 =>
        if b then (w1, .ok (some p)) else probe key ident cmp k ps w1 := by
  rw [probe]
  split
  · rfl
  · show (cmp (key p.2) k >>= fun b => if b = true then pure (some p)
      else probe key ident cmp k ps) w = _
    simp only [M.bind_run]
    rcases cmp (key p.2) k w with ⟨w1, e | b⟩
    · rfl
    · cases b <;> rfl

theorem probe_nil {α} (key : α → V) (ident : Bool) (cmp : V → V → M Bool) (k : V) (w : CW) :
    probe key ident cmp k [] w = (w, .ok none) := rfl

/-! ## Identity-hashed objects: no user code runs -/

/-- `type(o).__eq__` is `object.__eq__` (an identity test) for an asyncio future or task. -/
theorem richCmp_afut (P : Ops) (items : V → V → M Bool) (a b : Nat) (w : CW) :
    richCmp P items (.afut b) (.afut a) w = (w, .ok (.bool (b = a))) := by
  by_cases h : b = a
  · subst h; simp [richCmp, subRev, slotEqI, builtinEq, numV, bindR, bind, pure, getW]
  · have h' : ¬ a = b := fun e => h e.symm
    simp [richCmp, subRev, slotEqI, builtinEq, numV, h, h', bindR, bind, pure, getW]

theorem cmpBool_afut (P : Ops) (n a b : Nat) (w : CW) :
    cmpBool P (n + 1) (.afut b) (.afut a) w = (w, .ok (decide (b = a))) := by
  by_cases h : b = a
  · subst h; simp [cmpBool]
  · simp only [cmpBool, V.afut.injEq, h, ite_false, run_bind, richCmp_afut]
    rfl

theorem weakCmp_afut (P : Ops) (a b : Nat) (w : CW) :
    weakCmp P (.afut b) (.afut a) w = (w, .ok (decide (b = a))) := by
  simp only [weakCmp, run_bind, richCmp_afut]
  by_cases h : b = a <;> simp [h, cmpTruth, pure, bindR]

/-- Probing candidates that are all futures/tasks for a future/task: the first identical one, and
nothing runs. -/
theorem probe_afut {α} (key : α → V) (ident : Bool) (cmp : V → V → M Bool) (a : Nat)
    (hc : ∀ b w, cmp (.afut b) (.afut a) w = (w, .ok (decide (b = a)))) :
    ∀ (ps : List (Nat × α)) (w : CW), (∀ p ∈ ps, ∃ b, key p.2 = .afut b) →
      probe key ident cmp (.afut a) ps w = (w, .ok (ps.find? fun p => key p.2 = .afut a)) := by
  intro ps
  induction ps with
  | nil => intro w _; rfl
  | cons p ps ih =>
    intro w hp
    obtain ⟨b, hb⟩ := hp p (List.mem_cons_self ..)
    rw [probe_cons, hb, hc]
    have ih' := ih w (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    by_cases h : b = a
    · subst h; simp [List.find?, hb, bindR]
    · simp [List.find?, hb, h, bindR, ih']

theorem mem_cands {α} (w : CW) (t : Tbl) (key : α → V) (h : Int) (es : List α) (p : Nat × α) :
    p ∈ cands w t key h es ↔ es[p.1]? = some p.2 ∧ phash w hashFuel (key p.2) = .ok h := by
  unfold cands
  rw [(sortBy_perm _ _).mem_iff, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨⟨e, i⟩, hi, rfl⟩, hh⟩
    rw [List.mem_zipIdx_iff_getElem?] at hi
    refine ⟨by simpa using hi, ?_⟩
    revert hh
    cases phash w hashFuel (key e) <;> simp
  · rintro ⟨hi, hh⟩
    refine ⟨⟨⟨p.2, p.1⟩, ?_, rfl⟩, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simpa using hi
    · simp [hh]

/-! ## `current_task` -/

/-- `_current_tasks.get(key)` (`dict_get_impl`, `Objects/dictobject.c:4749-4769`), for every
`Ops`, world and key: hash the key (a hash `TypeError` becomes `TypeError("cannot use '<type>' as
a dict key (<message>)")`, any other exception propagates); then probe the entries whose stored
hash is equal, in the world's probe order, each by identity and then `PyObject_RichCompareBool(
stored, key)` (`CmpSpec`); the value of the first match, or `None`. -/
def CurGetSpec : Prop :=
  ∀ (P : Ops) (w : CW) (k : V),
    curGet P k w = match phash w hashFuel k with
      | .error e => hashErr "dict key" (qualTypeName w k) e w
      | .ok h => bindR (probe Prod.fst true (cmpBool P cmpFuel) k (cands w .cur Prod.fst h w.cur) w)
          fun r w1 => (w1, .ok (match r with
            | some p => p.2.2
            | none => .none))

@[simp] theorem bindR_hashErr {α β : Type} (what ty : String) (e : HErr) (w : CW)
    (k : α → CW → CW × Except V β) :
    bindR (hashErr what ty e w) k = hashErr what ty e w := by
  cases e with
  | raised c m => simp only [hashErr]; split <;> rfl
  | _ => rfl

theorem cmpBool_cmpFuel (P : Ops) (a b : V) (w : CW) :
    cmpBool P cmpFuel a b w =
      if a = b then (w, .ok true) else bindR (richCmp P (cmpBool P 63) a b w) fun r w1 => cmpTruth P r w1 :=
  cmpSpec_proven.1 P 63 a b w

theorem pureEq_fset1T' (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true]) :
    pureEq w hashFuel (.fset a) (.fset b) = some true ∧ pureEq w hashFuel (.set b) (.fset a) = some true :=
  pureEq_fset1T w a b ha hb 62

theorem curGetSpec_proven : CurGetSpec := by
  intro P w k
  simp only [curGet, run_bind, getW_run, bindR_ok, keyHash_run]
  cases phash w hashFuel k with
  | error e => simp only [bindR_hashErr]
  | ok h =>
    simp only [bindR_ok, getW_run]
    rcases probe Prod.fst true (cmpBool P cmpFuel) k (cands w .cur Prod.fst h w.cur) w with
      ⟨w1, e | r⟩
    · rfl
    · cases r <;> rfl

set_option linter.unusedSimpArgs false

theorem currentTask_ne (P : Ops) (k : V) (w : CW) (h : k ≠ .none) :
    currentTask P k w = curGet P k w := by
  simp [currentTask, h, bind, pure]

theorem cmpBool_succ (P : Ops) (n : Nat) (a b : V) (w : CW) :
    cmpBool P (n + 1) a b w =
      if a = b then (w, .ok true) else bindR (richCmp P (cmpBool P n) a b w) fun r w1 => cmpTruth P r w1 :=
  cmpSpec_proven.1 P n a b w

theorem ct_fset (P : Ops) (w : CW) (a b : Nat) (t : V) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true])
    (hc : w.cur = [(.fset a, t)]) : currentTask P (.fset b) w = (w, .ok t) := by
  have hab : a ≠ b := fun e => by subst e; simp [ha] at hb
  have hpe := (pureEq_fset1T' w a b ha hb).1
  rw [currentTask_ne P _ w (fun h => by cases h), curGetSpec_proven P w, phash_fsetT w b hb]
  simp only [cands, hc, List.zipIdx_cons, List.zipIdx_nil, List.map, List.filter, phash_fset1 w a ha,
    beq_self_eq_true, sortBy_single, probe_cons, probe_nil]
  simp only [cmpBool_cmpFuel, richCmp, subRev, slotEqI, builtinEq, numV, hpe, hab]
  simp [hab, hpe, bindR, cmpTruth, getW, bind, pure]

theorem phash_tupT (w : CW) (s : String) : phash w hashFuel (.tup4 (.bool true) (.str s) .none .none) =
      .ok (tupHash [1, w.hb (.str s), 4238894112, 4238894112]) := by
    simp [hashFuel_succ, List.mapM_cons, Except.bind, pure, Except.pure, bind]
theorem phash_tup1 (w : CW) (s : String) : phash w hashFuel (.tup4 (.int 1) (.str s) .none .none) =
      .ok (tupHash [1, w.hb (.str s), 4238894112, 4238894112]) := by
    simp [hashFuel_succ, List.mapM_cons, Except.bind, pure, Except.pure, bind, hashInt_one]
theorem cb_refl (P : Ops) (n : Nat) (a : V) (w : CW) : cmpBool P (n + 1) a a w = (w, .ok true) := by
  rw [cmpBool_succ]; simp

theorem cb_int_bool (P : Ops) (n : Nat) (w : CW) : cmpBool P (n + 1) (.int 1) (.bool true) w = (w, .ok true) := by
  rw [cmpBool_succ, (cmpSpec_proven.2.1 P _ _ _ w)]
  simp [subRev, slotEqI, builtinEq, numV, bindR, getW, bind, pure, cmpTruth]

theorem tupEq_1T (P : Ops) (s : String) (w : CW) :
    tupEq (cmpBool P 63) [(.int 1, .bool true), (.str s, .str s), (.none, .none), (.none, .none)] w =
      (w, .ok (.bool true)) := by
  simp only [tupEq, M.bind_run, cb_int_bool, cb_refl, ite_true, M.pure_run]

theorem curGet_single (P : Ops) (w : CW) (k0 v k : V) (h : Int) (hc : w.cur = [(k0, v)])
    (hk : phash w hashFuel k = .ok h) (hk0 : phash w hashFuel k0 = .ok h) :
    curGet P k w = if k0 = k then (w, .ok v)
      else bindR (cmpBool P cmpFuel k0 k w) fun b w1 => (w1, .ok (if b = true then v else .none)) := by
  rw [curGetSpec_proven, hk]
  simp only [cands, hc, List.zipIdx_cons, List.zipIdx_nil, List.map, List.filter, hk0, beq_self_eq_true,
    sortBy_single, probe_cons, probe_nil, Bool.true_and, decide_eq_true_eq]
  split
  · rfl
  · rcases cmpBool P cmpFuel k0 k w with ⟨w1, e | b⟩
    · rfl
    · cases b <;> rfl

theorem ct_tup (P : Ops) (w : CW) (s : String) (t : V) (hc : w.cur = [(.tup4 (.int 1) (.str s) .none .none, t)]) :
    currentTask P (.tup4 (.bool true) (.str s) .none .none) w = (w, .ok t) := by
  have h1 := phash_tupT w s
  have h2 := phash_tup1 w s
  generalize tupHash [1, w.hb (.str s), 4238894112, 4238894112] = X at h1 h2
  have hr : richCmp P (cmpBool P 63) (.tup4 (.int 1) (.str s) .none .none) (.tup4 (.bool true) (.str s) .none .none) w
      = (w, .ok (.bool true)) := by
    rw [cmpSpec_proven.2.1]
    simp only [subRev, Bool.false_eq_true, ite_false]
    rw [cmpSpec_proven.2.2.2.1, tupEq_1T]
    simp [bindR]
  have hne : V.tup4 (.int 1) (.str s) .none .none ≠ .tup4 (.bool true) (.str s) .none .none := fun h => by cases h
  rw [currentTask_ne P _ w (fun h => by cases h), curGet_single P w _ _ _ X hc h1 h2, ite_cond_eq_false _ _ (eq_false hne),
    cmpBool_cmpFuel, ite_cond_eq_false _ _ (eq_false hne), hr]
  rfl

theorem ct_kid (P : Ops) (w : CW) (k : Nat) (h : Int) (t : V) (hc : w.cur = [(.ukey k, t)]) (hk : w.uh k = .ok h) :
    currentTask P (.ukey k) w = (w, .ok t) := by
  rw [currentTask_ne P _ w (fun h => by cases h), curGetSpec_proven P w]
  simp [hashFuel_succ, phash_ukey, hk, cands, hc, probe_cons, bindR]

theorem ct_hgate (P : Ops) (w : CW) (k : Nat) (t : V) (hc : w.cur = [(.ukey k, t)]) (hk : w.uh k = .ok 5) :
    currentTask P (.int 7) w = (w, .ok .none) := by
  rw [currentTask_ne P _ w (fun h => by cases h), curGetSpec_proven P w]
  simp [hashFuel_succ, phash_ukey, hk, cands, hc, probe_nil, bindR, hashInt_seven, userHash_five, sortBy]

theorem ct_keq (P : Ops) (w : CW) (k : Nat) (t : V) (hc : w.cur = [(.ukey k, t)]) (hk : w.uh k = .ok 5) :
    currentTask P (.int 5) w =
      bindR (P.meth (.ukey k) .eq [.int 5] w) fun r w1 =>
        if r ≠ .notImpl then bindR (cmpTruth P r w1) fun b w2 => (w2, .ok (if b then t else .none))
        else (w1, .ok .none) := by
  rw [currentTask_ne P _ w (fun h => by cases h), curGetSpec_proven P w]
  simp only [hashFuel_succ, phash_ukey, hk, phash_int, hashInt_five, userHash_five, cands, hc,
    List.zipIdx_cons, List.zipIdx_nil, List.map, List.filter, beq_self_eq_true, sortBy_single, probe_cons,
    probe_nil, cmpBool_cmpFuel, richCmp, slotEqI, builtinEq, numV,
    show subRev (.int 5) (.ukey k) = false from rfl, show subRev (.ukey k) (.int 5) = false from rfl]
  simp only [M.bind_run, getW_run, M.pure_run, reduceCtorEq, ite_false, Bool.false_eq_true]
  generalize P.meth (.ukey k) .eq [.int 5] w = m
  rcases m with ⟨w1, e | r⟩
  · simp [bindR, bind, pure]
  · by_cases hr : r = .notImpl
    · subst hr; simp [bindR, bind, pure, getW, cmpTruth]
    · simp only [hr]
      rcases hct : cmpTruth P r w1 with ⟨w2, e | b⟩ <;> simp [bindR, bind, pure, hr, hct]
      cases b <;> simp

theorem ct_krefl (P : Ops) (w : CW) (k : Nat) (t : V) (hc : w.cur = [(.int 5, t)]) (hk : w.uh k = .ok 5) :
    currentTask P (.ukey k) w =
      bindR (P.meth (.ukey k) .eq [.int 5] w) fun r w1 =>
        if r ≠ .notImpl then bindR (cmpTruth P r w1) fun b w2 => (w2, .ok (if b then t else .none))
        else (w1, .ok .none) := by
  rw [currentTask_ne P _ w (fun h => by cases h), curGetSpec_proven P w]
  simp only [hashFuel_succ, phash_ukey, hk, phash_int, hashInt_five, userHash_five, cands, hc,
    List.zipIdx_cons, List.zipIdx_nil, List.map, List.filter, beq_self_eq_true, sortBy_single, probe_cons,
    probe_nil, cmpBool_cmpFuel, richCmp, slotEqI, builtinEq, numV,
    show subRev (.int 5) (.ukey k) = false from rfl, show subRev (.ukey k) (.int 5) = false from rfl]
  simp only [M.bind_run, getW_run, M.pure_run, reduceCtorEq, ite_false, Bool.false_eq_true, ne_eq,
    not_true_eq_false, decide_false, Bool.and_false, ite_true]
  generalize P.meth (.ukey k) .eq [.int 5] w = m
  rcases m with ⟨w1, e | r⟩
  · simp [bindR, bind, pure]
  · by_cases hr : r = .notImpl
    · subst hr; simp [bindR, bind, pure, getW, cmpTruth]
    · simp only [hr]
      rcases hct : cmpTruth P r w1 with ⟨w2, e | b⟩ <;> simp [bindR, bind, pure, hr, hct]
      cases b <;> simp

theorem ct_set (P : Ops) (w : CW) (s : Nat) : currentTask P (.set s) w =
    raisedNew w .typeE [.str "cannot use 'set' as a dict key (unhashable type: 'set')"] := by
  rw [currentTask_ne P _ w (fun h => by cases h), curGetSpec_proven P w]
  simp [hashFuel_succ, hashErr, qualTypeName, typeModule, typeName]

theorem ct_herrT (P : Ops) (w : CW) (k : Nat) (m : String) (hk : w.uh k = .err .typeE m) :
    currentTask P (.ukey k) w = raisedNew w .typeE [.str s!"cannot use 'K' as a dict key ({m})"] := by
  rw [currentTask_ne P _ w (fun h => by cases h), curGetSpec_proven P w]
  simp [hashFuel_succ, hk, hashErr, qualTypeName, typeModule, typeName]

theorem ct_herrU (P : Ops) (w : CW) (k n : Nat) (m : String) (hk : w.uh k = .err (.user n) m) :
    currentTask P (.ukey k) w = raisedNew w (.user n) [.str m] := by
  rw [currentTask_ne P _ w (fun h => by cases h), curGetSpec_proven P w]
  simp [hashFuel_succ, hk, hashErr]

theorem ct_run (P : Ops) (w : CW) (l : Nat) (t : V) (hr : w.running = .loop l) (hc : w.cur = [(.loop l, t)]) :
    currentTask P .none w = (w, .ok t) := by
  simp only [currentTask, getRunningLoop, M.bind_run, getW_run, hr, ite_true, reduceCtorEq, ite_false,
    M.pure_run, ite_true, ite_false]
  rw [curGetSpec_proven P w]
  simp [hashFuel_succ, cands, hc, probe_cons, bindR]

/-- **`current_task(loop=None)`** (`tasks.py:37-41`, the pure-Python `_py_current_task`). For every
`Ops`, world and argument: `loop` `None` becomes the running loop (`RuntimeError('no running event
loop')` without one, the C `events.get_running_loop`, `_asynciomodule.c:3684-3697`); then
`_current_tasks.get(loop)` (`CurGetSpec`, with `CmpSpec` and `probe_cons`).

For every `Ops` (whatever `K.__eq__` does) and world (every hash and probe order), checked on
3.15.2: `frozenset({True})` finds the task stored under `frozenset({1})`, and `(True, s, None,
None)` the one under `(1, s, None, None)` (`==` by value, not by structure); a key `K` finds its
own entry without calling `K.__eq__` (identity first); a key whose hash differs is not compared;
with `K` (hash 5) stored, `current_task(5)` calls `K.__eq__(5)` and returns the task, `None`, or
`K.__eq__`'s exception according to its result; with `5` stored, `current_task(K)` calls the
reflected `K.__eq__(5)` (`int.__eq__` returns `NotImplemented`); a `set` raises `TypeError("cannot
use 'set' as a dict key (unhashable type: 'set')")`, a `K` whose `__hash__` raises
`TypeError(m)` raises `TypeError("cannot use 'K' as a dict key (m)")` and one whose `__hash__`
raises another class propagates it; with the running loop `l` stored, `current_task()` returns its
task. -/
def CurrentTaskT : Prop :=
  (∀ (P : Ops) (w : CW) (loop : V),
    currentTask P loop w =
      if loop = .none then
        (if w.running = .none then raisedNew w .runtime [.str "no running event loop"]
         else curGet P w.running w)
      else curGet P loop w) ∧ CurGetSpec ∧ CmpSpec ∧
  (∀ (P : Ops) (w : CW) (a b : Nat) (t : V), w.sets a = [.int 1] → w.sets b = [.bool true] →
    w.cur = [(.fset a, t)] → currentTask P (.fset b) w = (w, .ok t)) ∧
  (∀ (P : Ops) (w : CW) (s : String) (t : V), w.cur = [(.tup4 (.int 1) (.str s) .none .none, t)] →
    currentTask P (.tup4 (.bool true) (.str s) .none .none) w = (w, .ok t)) ∧
  (∀ (P : Ops) (w : CW) (k : Nat) (h : Int) (t : V), w.cur = [(.ukey k, t)] → w.uh k = .ok h →
    currentTask P (.ukey k) w = (w, .ok t)) ∧
  (∀ (P : Ops) (w : CW) (k : Nat) (t : V), w.cur = [(.ukey k, t)] → w.uh k = .ok 5 →
    currentTask P (.int 7) w = (w, .ok .none)) ∧
  (∀ (P : Ops) (w : CW) (k : Nat) (t : V), w.cur = [(.ukey k, t)] → w.uh k = .ok 5 →
    currentTask P (.int 5) w =
      bindR (P.meth (.ukey k) .eq [.int 5] w) fun r w1 =>
        if r ≠ .notImpl then bindR (cmpTruth P r w1) fun b w2 => (w2, .ok (if b then t else .none))
        else (w1, .ok .none)) ∧
  (∀ (P : Ops) (w : CW) (k : Nat) (t : V), w.cur = [(.int 5, t)] → w.uh k = .ok 5 →
    currentTask P (.ukey k) w =
      bindR (P.meth (.ukey k) .eq [.int 5] w) fun r w1 =>
        if r ≠ .notImpl then bindR (cmpTruth P r w1) fun b w2 => (w2, .ok (if b then t else .none))
        else (w1, .ok .none)) ∧
  (∀ (P : Ops) (w : CW) (s : Nat), currentTask P (.set s) w =
    raisedNew w .typeE [.str "cannot use 'set' as a dict key (unhashable type: 'set')"]) ∧
  (∀ (P : Ops) (w : CW) (k : Nat) (m : String), w.uh k = .err .typeE m →
    currentTask P (.ukey k) w = raisedNew w .typeE [.str s!"cannot use 'K' as a dict key ({m})"]) ∧
  (∀ (P : Ops) (w : CW) (k n : Nat) (m : String), w.uh k = .err (.user n) m →
    currentTask P (.ukey k) w = raisedNew w (.user n) [.str m]) ∧
  (∀ (P : Ops) (w : CW) (l : Nat) (t : V), w.running = .loop l → w.cur = [(.loop l, t)] →
    currentTask P .none w = (w, .ok t))

theorem currentTaskT_proven : CurrentTaskT := by
  refine ⟨fun P w loop => ?_, curGetSpec_proven, cmpSpec_proven,
    fun P w a b t ha hb hc => ?_, fun P w s t hc => ?_, fun P w k h t hc hk => ?_,
    fun P w k t hc hk => ?_, fun P w k t hc hk => ?_, fun P w k t hc hk => ?_,
    fun P w s => ?_, fun P w k m hk => ?_, fun P w k n m hk => ?_, fun P w l t hr hc => ?_⟩
  · simp only [currentTask, getRunningLoop, run_bind, run_ite, getW_run, bindR_ok]
    split
    · split <;> rfl
    · rfl
  · exact ct_fset P w a b t ha hb hc
  · exact ct_tup P w s t hc
  · exact ct_kid P w k h t hc hk
  · exact ct_hgate P w k t hc hk
  · exact ct_keq P w k t hc hk
  · exact ct_krefl P w k t hc hk
  · exact ct_set P w s
  · exact ct_herrT P w k m hk
  · exact ct_herrU P w k n m hk
  · exact ct_run P w l t hr hc


theorem registerTask_run (P : Ops) (w : CW) (t : V) :
    registerTask P t w =
      if !weakrefable t then raisedNew w .typeE [.str s!"cannot create weak reference to '{typeName w t}' object"]
      else match phash w hashFuel t with
        | .error e => hashErr "set element" "weakref.ReferenceType" e w
        | .ok h => bindR (probe id false (weakCmp P) t (cands w .sched id h w.sched) w) fun r w1 =>
          match r with
          | some _ => (w1, .ok ())
          | none => ({ w1 with sched := w1.sched ++ [t], lay := w1.lay + 1 }, .ok ()) := by
  simp only [registerTask, refChk, run_bind, getW_run, bindR_ok]
  cases hw : weakrefable t
  · simp only [Bool.not_false, ite_true, run_ite, raiseNew_run, bindR_raisedNew]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, M.pure_run, bindR_ok, keyHash_run]
    cases phash w hashFuel t with
    | error e => simp only [bindR_hashErr]
    | ok h =>
      dsimp only
      simp only [bindR_ok]
      congr 1; funext r w2; cases r <;> rfl

theorem unregisterTask_run (P : Ops) (w : CW) (t : V) :
    unregisterTask P t w =
      if !weakrefable t then raisedNew w .typeE [.str s!"cannot create weak reference to '{typeName w t}' object"]
      else match phash w hashFuel t with
        | .error e => hashErr "set element" "weakref.ReferenceType" e w
        | .ok h => bindR (probe id false (weakCmp P) t (cands w .sched id h w.sched) w) fun r w1 =>
          match r with
          | some p => ({ w1 with sched := w1.sched.eraseIdx p.1 }, .ok ())
          | none => (w1, .ok ()) := by
  simp only [unregisterTask, refChk, run_bind, getW_run, bindR_ok]
  cases hw : weakrefable t
  · simp only [Bool.not_false, ite_true, run_ite, raiseNew_run, bindR_raisedNew]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, M.pure_run, bindR_ok, keyHash_run]
    cases phash w hashFuel t with
    | error e => simp only [bindR_hashErr]
    | ok h =>
      dsimp only
      simp only [bindR_ok]
      congr 1; funext r w2; cases r <;> rfl

/-- `frozenset({1}) == frozenset({True})` through the weak reference comparison. -/
theorem weakCmp_fset1T (P : Ops) (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true]) :
    weakCmp P (.fset a) (.fset b) w = (w, .ok true) := by
  have hpe := (pureEq_fset1T' w a b ha hb).1
  simp [weakCmp, richCmp, subRev, slotEqI, builtinEq, numV, hpe, cmpTruth, bindR, getW, bind, pure]

theorem rt_kfalse (P : Ops) (w w1 : CW) (k : Nat) (h : Int) (hs : w.sched = [.ukey k]) (hk : w.uh k = .ok h)
    (hm : P.meth (.ukey k) .eq [.ukey k] w = (w1, .ok (.bool false))) :
    registerTask P (.ukey k) w = ({ w1 with sched := w1.sched ++ [.ukey k], lay := w1.lay + 1 }, .ok ()) := by
  rw [registerTask_run]
  simp [weakrefable, cands, hs, hashFuel_succ, hk, probe_cons, probe_nil, weakCmp, richCmp, subRev, slotEqI, M.bind_run, hm, bindR,
    cmpTruth, pure]

theorem rt_kraise (P : Ops) (w w1 : CW) (k : Nat) (h : Int) (e : V) (hs : w.sched = [.ukey k]) (hk : w.uh k = .ok h)
    (hm : P.meth (.ukey k) .eq [.ukey k] w = (w1, .error e)) :
    registerTask P (.ukey k) w = (w1, .error e) := by
  rw [registerTask_run]
  simp [weakrefable, cands, hs, hashFuel_succ, hk, probe_cons, probe_nil, weakCmp, richCmp, subRev, slotEqI, M.bind_run, hm, bindR]

theorem ut_kfalse (P : Ops) (w w1 : CW) (k : Nat) (h : Int) (hs : w.sched = [.ukey k]) (hk : w.uh k = .ok h)
    (hm : P.meth (.ukey k) .eq [.ukey k] w = (w1, .ok (.bool false))) :
    unregisterTask P (.ukey k) w = (w1, .ok ()) := by
  rw [unregisterTask_run]
  simp [weakrefable, cands, hs, hashFuel_succ, hk, probe_cons, probe_nil, weakCmp, richCmp, subRev, slotEqI, M.bind_run, hm, bindR,
    cmpTruth, pure]

theorem ut_kraise (P : Ops) (w w1 : CW) (k : Nat) (h : Int) (e : V) (hs : w.sched = [.ukey k]) (hk : w.uh k = .ok h)
    (hm : P.meth (.ukey k) .eq [.ukey k] w = (w1, .error e)) :
    unregisterTask P (.ukey k) w = (w1, .error e) := by
  rw [unregisterTask_run]
  simp [weakrefable, cands, hs, hashFuel_succ, hk, probe_cons, probe_nil, weakCmp, richCmp, subRev, slotEqI, M.bind_run, hm, bindR]

theorem rt_int (P : Ops) (w : CW) : registerTask P (.int 0) w =
    raisedNew w .typeE [.str "cannot create weak reference to 'int' object"] := by
  rw [registerTask_run]; simp [weakrefable, typeName]

theorem rt_set (P : Ops) (w : CW) (s : Nat) : registerTask P (.set s) w =
    raisedNew w .typeE [.str "cannot use 'weakref.ReferenceType' as a set element (unhashable type: 'set')"] := by
  rw [registerTask_run]; simp [weakrefable, hashFuel_succ, hashErr]

theorem rt_fset (P : Ops) (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true])
    (hs : w.sched = [.fset a]) : registerTask P (.fset b) w = (w, .ok ()) := by
  rw [registerTask_run, phash_fsetT w b hb]
  simp only [weakrefable, Bool.not_true, Bool.false_eq_true, ite_false, cands, hs, List.zipIdx_cons,
    List.zipIdx_nil, List.map, List.filter, phash_fset1 w a ha, beq_self_eq_true, sortBy_single, probe_cons,
    probe_nil, id, weakCmp_fset1T P w a b ha hb]
  simp [bindR]

theorem ut_fset (P : Ops) (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true])
    (hs : w.sched = [.fset a]) : unregisterTask P (.fset b) w = ({ w with sched := [] }, .ok ()) := by
  rw [unregisterTask_run, phash_fsetT w b hb]
  simp only [weakrefable, Bool.not_true, Bool.false_eq_true, ite_false, cands, hs, List.zipIdx_cons,
    List.zipIdx_nil, List.map, List.filter, phash_fset1 w a ha, beq_self_eq_true, sortBy_single, probe_cons,
    probe_nil, id, weakCmp_fset1T P w a b ha hb]
  simp [bindR, hs]

theorem rt_afut (P : Ops) (w : CW) (i : Nat) (hs : w.sched = [.afut i]) :
    registerTask P (.afut i) w = (w, .ok ()) := by
  rw [registerTask_run]
  simp [weakrefable, cands, hs, hashFuel_succ, probe_cons, weakCmp_afut, bindR, sortBy_single]

theorem ut_two (P : Ops) (w : CW) (i j : Nat) (hij : i ≠ j) (hs : w.sched = [.afut i, .afut j]) :
    unregisterTask P (.afut j) w = ({ w with sched := [.afut i] }, .ok ()) := by
  have hji : j ≠ i := fun e => hij e.symm
  rw [unregisterTask_run]
  simp only [weakrefable, Bool.not_true, Bool.false_eq_true, ite_false, hashFuel_succ, phash_afut, cands, hs,
    List.zipIdx_cons, List.zipIdx_nil, List.map, List.filter, beq_self_eq_true, id]
  by_cases hh : w.hb (.afut i) = w.hb (.afut j)
  · simp only [hh, beq_self_eq_true, sortBy_two]
    split
    · simp [probe_cons, probe_nil, weakCmp_afut, hij, hji, bindR, List.eraseIdx, hs]
    · simp [probe_cons, probe_nil, weakCmp_afut, hij, hji, bindR, List.eraseIdx, hs]
  · have : (w.hb (.afut i) == w.hb (.afut j)) = false := by simpa using hh
    simp [this, probe_cons, probe_nil, weakCmp_afut, hij, hji, bindR, List.eraseIdx, hs]


/-! ## `_register_task`, `_unregister_task` (the `WeakSet`) -/

/-- **`_register_task(task)`** (`tasks.py:1083-1085`: `_scheduled_tasks.add(task)`, i.e.
`self.data.add(ref(item, self._remove))`, `Lib/_weakrefset.py:45-46`) and **`_unregister_task(task)`**
(`tasks.py:1118-1120`: `self.data.discard(ref(item))`, `_weakrefset.py:67-68`). For every `Ops`,
world and object: `ref(item)` raises `TypeError("cannot create weak reference to '<type>'
object")` for a type without weak references; hashing the reference hashes the referent, a hash
`TypeError` becoming `TypeError("cannot use 'weakref.ReferenceType' as a set element
(<message>)")`; then the stored references with an equal hash are compared in the world's probe
order by `weakref_richcompare`, which compares the referents with `PyObject_RichCompare` and
**no** identity shortcut (`weakCmp`, `CmpSpec`): `add` inserts when none is equal, `discard`
removes the first equal one. Each exception propagates.

For every `Ops` and world (every hash and probe order), checked on 3.15.2: after
`frozenset({1})`, adding `frozenset({True})` keeps one member and discarding it removes
`frozenset({1})` (`==` by value); adding a task again changes nothing; adding again a `K` whose
`__eq__` returns `False` (it is called with itself) stores a second reference, and discarding it
keeps the first; if that `__eq__` raises, `add` and `discard` raise it; discarding one of two
tasks keeps the other; an `int` raises `TypeError("cannot create weak reference to 'int'
object")`, a `set` `TypeError("cannot use 'weakref.ReferenceType' as a set element (unhashable
type: 'set')")`. -/
def RegisterTaskT : Prop :=
  (∀ (P : Ops) (w : CW) (t : V),
    registerTask P t w =
      if !weakrefable t then raisedNew w .typeE [.str s!"cannot create weak reference to '{typeName w t}' object"]
      else match phash w hashFuel t with
        | .error e => hashErr "set element" "weakref.ReferenceType" e w
        | .ok h => bindR (probe id false (weakCmp P) t (cands w .sched id h w.sched) w) fun r w1 =>
          match r with
          | some _ => (w1, .ok ())
          | none => ({ w1 with sched := w1.sched ++ [t], lay := w1.lay + 1 }, .ok ())) ∧
  (∀ (P : Ops) (a b : V) (w : CW),
    weakCmp P a b w = bindR (richCmp P (cmpBool P cmpFuel) a b w) fun r w1 => cmpTruth P r w1) ∧
  CmpSpec ∧
  (∀ (P : Ops) (w : CW) (a b : Nat), w.sets a = [.int 1] → w.sets b = [.bool true] →
    w.sched = [.fset a] → registerTask P (.fset b) w = (w, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (i : Nat), w.sched = [.afut i] → registerTask P (.afut i) w = (w, .ok ())) ∧
  (∀ (P : Ops) (w w1 : CW) (k : Nat) (h : Int), w.sched = [.ukey k] → w.uh k = .ok h →
    P.meth (.ukey k) .eq [.ukey k] w = (w1, .ok (.bool false)) →
    registerTask P (.ukey k) w = ({ w1 with sched := w1.sched ++ [.ukey k], lay := w1.lay + 1 }, .ok ())) ∧
  (∀ (P : Ops) (w w1 : CW) (k : Nat) (h : Int) (e : V), w.sched = [.ukey k] → w.uh k = .ok h →
    P.meth (.ukey k) .eq [.ukey k] w = (w1, .error e) → registerTask P (.ukey k) w = (w1, .error e)) ∧
  (∀ (P : Ops) (w : CW), registerTask P (.int 0) w =
    raisedNew w .typeE [.str "cannot create weak reference to 'int' object"]) ∧
  (∀ (P : Ops) (w : CW) (s : Nat), registerTask P (.set s) w =
    raisedNew w .typeE [.str "cannot use 'weakref.ReferenceType' as a set element (unhashable type: 'set')"])

def UnregisterTaskT : Prop :=
  (∀ (P : Ops) (w : CW) (t : V),
    unregisterTask P t w =
      if !weakrefable t then raisedNew w .typeE [.str s!"cannot create weak reference to '{typeName w t}' object"]
      else match phash w hashFuel t with
        | .error e => hashErr "set element" "weakref.ReferenceType" e w
        | .ok h => bindR (probe id false (weakCmp P) t (cands w .sched id h w.sched) w) fun r w1 =>
          match r with
          | some p => ({ w1 with sched := w1.sched.eraseIdx p.1 }, .ok ())
          | none => (w1, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (a b : Nat), w.sets a = [.int 1] → w.sets b = [.bool true] →
    w.sched = [.fset a] → unregisterTask P (.fset b) w = ({ w with sched := [] }, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (i j : Nat), i ≠ j → w.sched = [.afut i, .afut j] →
    unregisterTask P (.afut j) w = ({ w with sched := [.afut i] }, .ok ())) ∧
  (∀ (P : Ops) (w w1 : CW) (k : Nat) (h : Int), w.sched = [.ukey k] → w.uh k = .ok h →
    P.meth (.ukey k) .eq [.ukey k] w = (w1, .ok (.bool false)) → unregisterTask P (.ukey k) w = (w1, .ok ())) ∧
  (∀ (P : Ops) (w w1 : CW) (k : Nat) (h : Int) (e : V), w.sched = [.ukey k] → w.uh k = .ok h →
    P.meth (.ukey k) .eq [.ukey k] w = (w1, .error e) → unregisterTask P (.ukey k) w = (w1, .error e))


theorem registerTaskT_proven : RegisterTaskT :=
  ⟨registerTask_run, fun _ _ _ _ => rfl, cmpSpec_proven, rt_fset, rt_afut, rt_kfalse, rt_kraise, rt_int, rt_set⟩

theorem unregisterTaskT_proven : UnregisterTaskT :=
  ⟨unregisterTask_run, ut_fset, ut_two, ut_kfalse, ut_kraise⟩

theorem setAddSpec_proven' (P : Ops) (w : CW) (t : Tbl) (xs : List V) (o : V) :
    setAdd P t xs o w = match phash w hashFuel o with
      | .error e => hashErr "set element" (qualTypeName w o) e w
      | .ok h => bindR (probe id true (cmpBool P cmpFuel) o (cands w t id h xs) w) fun r w1 =>
        (w1, .ok (match r with
          | some _ => none
          | none => some (xs ++ [o]))) := by
  simp only [setAdd, run_bind, getW_run, bindR_ok, keyHash_run]
  cases phash w hashFuel o with
  | error e => simp only [bindR_hashErr]
  | ok h =>
    simp only [bindR_ok, getW_run]
    rcases probe id true (cmpBool P cmpFuel) o (cands w t id h xs) w with ⟨w1, e | r⟩
    · rfl
    · cases r <;> rfl

theorem registerEager_run (P : Ops) (w : CW) (t : V) :
    registerEager P t w =
      bindR (setAdd P .eager w.eager t w) fun r w1 => match r with
        | some xs => ({ w1 with eager := xs, lay := w1.lay + 1 }, .ok ())
        | none => (w1, .ok ()) := by
  simp only [registerEager, run_bind, getW_run, bindR_ok]
  rcases setAdd P .eager w.eager t w with ⟨w1, e | r⟩
  · rfl
  · cases r <;> rfl

theorem unregisterEager_run (P : Ops) (w : CW) (t : V) :
    unregisterEager P t w =
      bindR (match t with
        | .set i => match setContentsHash w (w.sets i) with
          | .ok h => (w, .ok h)
          | .error _ => raisedNew w .modelFuel []
        | _ => keyHash "set element" (qualTypeName w t) t w) fun h w1 =>
      bindR (probe id true (cmpBool P cmpFuel) t (cands w1 .eager id h w1.eager) w1) fun r w2 =>
        match r with
        | some p => ({ w2 with eager := w2.eager.eraseIdx p.1 }, .ok ())
        | none => (w2, .ok ()) := by
  simp only [unregisterEager, run_bind, getW_run, bindR_ok]
  cases t with
  | set i =>
    simp only
    cases setContentsHash w (w.sets i) with
    | error _ => rfl
    | ok h => simp only [run_bind, M.pure_run, bindR_ok, getW_run]; congr 1; funext r w2; cases r <;> rfl
  | _ =>
    dsimp only; simp only [run_bind]
    congr 1; funext h w1; simp only [run_bind, getW_run, bindR_ok]; congr 1; funext r w2; cases r <;> rfl

theorem pureEq_fset_set' (w : CW) (a s : Nat) (ha : w.sets a = [.int 1]) (hs : w.sets s = [.bool true])
    (n : Nat) : pureEq w (n + 2) (.fset a) (.set s) = some true := by
  simp [ha, hs, setEqWith, numV]

theorem pureEq_fset_set (w : CW) (a s : Nat) (ha : w.sets a = [.int 1]) (hs : w.sets s = [.bool true]) :
    pureEq w hashFuel (.fset a) (.set s) = some true := pureEq_fset_set' w a s ha hs 62

theorem cmpBool_fset (P : Ops) (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true]) :
    cmpBool P cmpFuel (.fset a) (.fset b) w = (w, .ok true) ∧
    cmpBool P cmpFuel (.fset a) (.set b) w = (w, .ok true) := by
  have hab : a ≠ b := fun e => by subst e; simp [ha] at hb
  have h1 := (pureEq_fset1T' w a b ha hb).1
  have h2 := pureEq_fset_set w a b ha hb
  constructor
  · simp only [cmpBool_cmpFuel, richCmp, subRev, slotEqI, builtinEq, numV, h1, hab]
    simp [hab, h1, bindR, cmpTruth, getW, bind, pure]
  · simp only [cmpBool_cmpFuel, richCmp, subRev, slotEqI, builtinEq, numV, h2, hab]
    simp [hab, h2, bindR, cmpTruth, getW, bind, pure]

theorem re_fset (P : Ops) (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true])
    (he : w.eager = [.fset a]) : registerEager P (.fset b) w = (w, .ok ()) := by
  rw [registerEager_run, setAddSpec_proven', phash_fsetT w b hb]
  simp only [cands, he, List.zipIdx_cons, List.zipIdx_nil, List.map, List.filter, phash_fset1 w a ha,
    beq_self_eq_true, sortBy_single, probe_cons, probe_nil, id, (cmpBool_fset P w a b ha hb).1]
  simp [bindR]

theorem re_intT (P : Ops) (w : CW) (he : w.eager = [.int 1]) : registerEager P (.bool true) w = (w, .ok ()) := by
  rw [registerEager_run, setAddSpec_proven']
  simp only [hashFuel_succ, phash_bool, ite_true, cands, he, List.zipIdx_cons, List.zipIdx_nil, List.map,
    List.filter, phash_int, hashInt_one, beq_self_eq_true, sortBy_single, probe_cons, probe_nil, id]
  rw [show cmpFuel = 63 + 1 from rfl, cb_int_bool]
  simp [bindR]

theorem re_kid (P : Ops) (w : CW) (k : Nat) (h : Int) (he : w.eager = [.ukey k]) (hk : w.uh k = .ok h) :
    registerEager P (.ukey k) w = (w, .ok ()) := by
  rw [registerEager_run, setAddSpec_proven']
  simp [hashFuel_succ, hk, cands, he, probe_cons, bindR]

theorem cmpBool_int5_k (P : Ops) (w w1 : CW) (k : Nat) (e : V)
    (hm : P.meth (.ukey k) .eq [.int 5] w = (w1, .error e)) :
    cmpBool P cmpFuel (.int 5) (.ukey k) w = (w1, .error e) := by
  rw [cmpBool_cmpFuel]
  simp only [richCmp, slotEqI, builtinEq, numV, show subRev (.int 5) (.ukey k) = false from rfl,
    reduceCtorEq, ite_false, Bool.false_eq_true]
  simp [M.bind_run, getW_run, M.pure_run, bindR, hm, bind, pure]

theorem re_kraise (P : Ops) (w w1 : CW) (k : Nat) (e : V) (he : w.eager = [.int 5]) (hk : w.uh k = .ok 5)
    (hm : P.meth (.ukey k) .eq [.int 5] w = (w1, .error e)) : registerEager P (.ukey k) w = (w1, .error e) := by
  rw [registerEager_run, setAddSpec_proven']
  simp only [hashFuel_succ, phash_ukey, hk, userHash_five, cands, he, List.zipIdx_cons, List.zipIdx_nil,
    List.map, List.filter, phash_int, hashInt_five, beq_self_eq_true, sortBy_single, probe_cons, probe_nil, id,
    reduceCtorEq, Bool.and_false, Bool.false_eq_true, ite_false, decide_false]
  rw [cmpBool_int5_k P w w1 k e hm]
  rfl

theorem re_set (P : Ops) (w : CW) (s : Nat) : registerEager P (.set s) w =
    raisedNew w .typeE [.str "cannot use 'set' as a set element (unhashable type: 'set')"] := by
  rw [registerEager_run, setAddSpec_proven']
  simp [hashFuel_succ, hashErr, qualTypeName, typeModule, typeName, bindR_raisedNew]

theorem ue_set (P : Ops) (w : CW) (a s : Nat) (ha : w.sets a = [.int 1]) (hs : w.sets s = [.bool true])
    (he : w.eager = [.fset a]) : unregisterEager P (.set s) w = ({ w with eager := [] }, .ok ()) := by
  rw [unregisterEager_run]
  simp only [hs, setContentsHash_T, bindR_ok]
  simp only [cands, he, List.zipIdx_cons, List.zipIdx_nil, List.map, List.filter, phash_fset1 w a ha,
    beq_self_eq_true, sortBy_single, probe_cons, probe_nil, id, (cmpBool_fset P w a s ha hs).2]
  simp [bindR, he]

theorem ue_fset (P : Ops) (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true])
    (he : w.eager = [.fset a]) : unregisterEager P (.fset b) w = ({ w with eager := [] }, .ok ()) := by
  rw [unregisterEager_run]
  simp only [keyHash_run, phash_fsetT w b hb, bindR_ok]
  simp only [cands, he, List.zipIdx_cons, List.zipIdx_nil, List.map, List.filter, phash_fset1 w a ha,
    beq_self_eq_true, sortBy_single, probe_cons, probe_nil, id, (cmpBool_fset P w a b ha hb).1]
  simp [bindR, he]

theorem ue_kid (P : Ops) (w : CW) (k : Nat) (h : Int) (he : w.eager = [.ukey k]) (hk : w.uh k = .ok h) :
    unregisterEager P (.ukey k) w = ({ w with eager := [] }, .ok ()) := by
  rw [unregisterEager_run]
  simp [hashFuel_succ, hk, cands, he, probe_cons, bindR]

theorem ue_kraise (P : Ops) (w w1 : CW) (k : Nat) (e : V) (he : w.eager = [.int 5]) (hk : w.uh k = .ok 5)
    (hm : P.meth (.ukey k) .eq [.int 5] w = (w1, .error e)) : unregisterEager P (.ukey k) w = (w1, .error e) := by
  rw [unregisterEager_run]
  simp only [keyHash_run, hashFuel_succ, phash_ukey, hk, userHash_five, bindR_ok, cands, he, List.zipIdx_cons, List.zipIdx_nil,
    List.map, List.filter, phash_int, hashInt_five, beq_self_eq_true, sortBy_single, probe_cons, probe_nil, id,
    reduceCtorEq, Bool.and_false, Bool.false_eq_true, ite_false, decide_false]
  rw [cmpBool_int5_k P w w1 k e hm]
  rfl


/-! ## `_register_eager_task`, `_unregister_eager_task` (a `set`) -/

/-- `set.add(o)` on a table (`set_add_key`, `Objects/setobject.c:601-609`; `set_add_entry`,
`:253-344`), for every `Ops`, world, table and members: hash (`TypeError("cannot use '<type>' as a
set element (<message>)")` on a hash `TypeError`), then the members with an equal hash in the
world's probe order, each by identity and then `PyObject_RichCompareBool(member, o)`; the new
members when none is equal. -/
def SetAddSpec : Prop :=
  ∀ (P : Ops) (w : CW) (t : Tbl) (xs : List V) (o : V),
    setAdd P t xs o w = match phash w hashFuel o with
      | .error e => hashErr "set element" (qualTypeName w o) e w
      | .ok h => bindR (probe id true (cmpBool P cmpFuel) o (cands w t id h xs) w) fun r w1 =>
        (w1, .ok (match r with
          | some _ => none
          | none => some (xs ++ [o])))

/-- **`_register_eager_task(task)`** (`tasks.py:1088-1090`, `_eager_tasks.add(task)`,
`SetAddSpec`) and **`_unregister_eager_task(task)`** (`tasks.py:1123-1125`,
`_eager_tasks.discard(task)`, `set_discard_impl`, `Objects/setobject.c:2680-2700`): a `set`
argument, whose hash fails with `TypeError` before any lookup, is looked up itself with the hash
of the equal `frozenset` (`:2689-2697`); otherwise as `add`; the first equal member is removed.

For every `Ops` and world, checked on 3.15.2: adding `frozenset({True})` or `True` to a set holding
`frozenset({1})` or `1` changes nothing; adding a `K` already present changes nothing and does
not call `K.__eq__` (identity first; unlike the `WeakSet`); with `5` present, adding or discarding
`K` (hash 5) calls `K.__eq__(5)` and propagates its exception; discarding `{True}` or
`frozenset({True})` removes `frozenset({1})`; discarding a present `K` removes it without calling
`K.__eq__`; adding a `set` raises `TypeError("cannot use 'set' as a set element (unhashable type:
'set')")`. -/
def RegisterEagerT : Prop :=
  (∀ (P : Ops) (w : CW) (t : V),
    registerEager P t w =
      bindR (setAdd P .eager w.eager t w) fun r w1 => match r with
        | some xs => ({ w1 with eager := xs, lay := w1.lay + 1 }, .ok ())
        | none => (w1, .ok ())) ∧ SetAddSpec ∧ CmpSpec ∧
  (∀ (P : Ops) (w : CW) (a b : Nat), w.sets a = [.int 1] → w.sets b = [.bool true] →
    w.eager = [.fset a] → registerEager P (.fset b) w = (w, .ok ())) ∧
  (∀ (P : Ops) (w : CW), w.eager = [.int 1] → registerEager P (.bool true) w = (w, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (k : Nat) (h : Int), w.eager = [.ukey k] → w.uh k = .ok h →
    registerEager P (.ukey k) w = (w, .ok ())) ∧
  (∀ (P : Ops) (w w1 : CW) (k : Nat) (e : V), w.eager = [.int 5] → w.uh k = .ok 5 →
    P.meth (.ukey k) .eq [.int 5] w = (w1, .error e) → registerEager P (.ukey k) w = (w1, .error e)) ∧
  (∀ (P : Ops) (w : CW) (s : Nat), registerEager P (.set s) w =
    raisedNew w .typeE [.str "cannot use 'set' as a set element (unhashable type: 'set')"])

def UnregisterEagerT : Prop :=
  (∀ (P : Ops) (w : CW) (t : V),
    unregisterEager P t w =
      bindR (match t with
        | .set i => match setContentsHash w (w.sets i) with
          | .ok h => (w, .ok h)
          | .error _ => raisedNew w .modelFuel []
        | _ => keyHash "set element" (qualTypeName w t) t w) fun h w1 =>
      bindR (probe id true (cmpBool P cmpFuel) t (cands w1 .eager id h w1.eager) w1) fun r w2 =>
        match r with
        | some p => ({ w2 with eager := w2.eager.eraseIdx p.1 }, .ok ())
        | none => (w2, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (a s : Nat), w.sets a = [.int 1] → w.sets s = [.bool true] →
    w.eager = [.fset a] → unregisterEager P (.set s) w = ({ w with eager := [] }, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (a b : Nat), w.sets a = [.int 1] → w.sets b = [.bool true] →
    w.eager = [.fset a] → unregisterEager P (.fset b) w = ({ w with eager := [] }, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (k : Nat) (h : Int), w.eager = [.ukey k] → w.uh k = .ok h →
    unregisterEager P (.ukey k) w = ({ w with eager := [] }, .ok ())) ∧
  (∀ (P : Ops) (w w1 : CW) (k : Nat) (e : V), w.eager = [.int 5] → w.uh k = .ok 5 →
    P.meth (.ukey k) .eq [.int 5] w = (w1, .error e) → unregisterEager P (.ukey k) w = (w1, .error e))

theorem setAddSpec_proven : SetAddSpec := setAddSpec_proven'

theorem registerEagerT_proven : RegisterEagerT :=
  ⟨registerEager_run, setAddSpec_proven, cmpSpec_proven, re_fset, re_intT, re_kid, re_kraise, re_set⟩

theorem unregisterEagerT_proven : UnregisterEagerT :=
  ⟨unregisterEager_run, ue_set, ue_fset, ue_kid, ue_kraise⟩

/-! ## Futures and tasks as keys: no user code runs -/

theorem phash_afutF (w : CW) (i : Nat) : phash w hashFuel (.afut i) = .ok (w.hb (.afut i)) := rfl
theorem phash_loopF (w : CW) (i : Nat) : phash w hashFuel (.loop i) = .ok (w.hb (.loop i)) := rfl

/-- Probing a table of futures/tasks for a future/task (no user code runs): the outcome is
`none` exactly when it is absent, and a found entry is at a position holding it. -/
theorem probe_afut_mem (t : Tbl) (ident : Bool) (cmp : V → V → M Bool) (i : Nat)
    (hc : ∀ b w, cmp (.afut b) (.afut i) w = (w, .ok (decide (b = i))))
    (w : CW) (xs : List V) (hx : ∀ v ∈ xs, ∃ b, v = .afut b) :
    ∃ r, probe id ident cmp (.afut i) (cands w t id (w.hb (.afut i)) xs) w = (w, .ok r) ∧
      (r = none ↔ .afut i ∉ xs) ∧ ∀ p, r = some p → xs[p.1]? = some (.afut i) := by
  have hall : ∀ p ∈ cands w t id (w.hb (.afut i)) xs, ∃ b, id p.2 = .afut b := by
    intro p hp
    rw [mem_cands] at hp
    exact hx _ (List.mem_of_getElem? hp.1)
  refine ⟨_, probe_afut id ident cmp i hc _ w hall, ⟨fun h => ?_, fun h => ?_⟩, fun p hp => ?_⟩
  · intro hm
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
    have hmem : (n, V.afut i) ∈ cands w t id (w.hb (.afut i)) xs := by
      rw [mem_cands]; exact ⟨hn, phash_afutF w i⟩
    rw [List.find?_eq_none] at h
    exact h _ hmem (by simp)
  · rw [List.find?_eq_none]
    intro p hp hpe
    rw [mem_cands] at hp
    simp only [id, decide_eq_true_eq] at hpe
    exact h (hpe ▸ List.mem_of_getElem? hp.1)
  · have h1 := List.mem_of_find?_eq_some hp
    have h2 := List.find?_some hp
    rw [mem_cands] at h1
    simp only [id, decide_eq_true_eq] at h2
    exact h2 ▸ h1.1

theorem cmpBool_afutF (P : Ops) (i b : Nat) (w : CW) :
    cmpBool P cmpFuel (.afut b) (.afut i) w = (w, .ok (decide (b = i))) := cmpBool_afut P 63 i b w

/-- `set.add(task)` on a table of futures/tasks. -/
theorem setAdd_afut (P : Ops) (t : Tbl) (w : CW) (xs : List V) (i : Nat) (hx : ∀ v ∈ xs, ∃ b, v = .afut b) :
    setAdd P t xs (.afut i) w = (w, .ok (if .afut i ∈ xs then none else some (xs ++ [.afut i]))) := by
  obtain ⟨r, hr, hn, -⟩ := probe_afut_mem t true (cmpBool P cmpFuel) i (cmpBool_afutF P i) w xs hx
  simp only [setAdd, run_bind, getW_run, bindR_ok, keyHash_run, phash_afutF, hr]
  cases r with
  | none => simp [hn.mp rfl]
  | some p =>
    have : V.afut i ∈ xs := Classical.byContradiction fun h => by simpa using hn.mpr h
    simp [this]

theorem registerEager_afut (P : Ops) (w : CW) (i : Nat) (hx : ∀ v ∈ w.eager, ∃ b, v = .afut b) :
    registerEager P (.afut i) w =
      (if .afut i ∈ w.eager then w else { w with eager := w.eager ++ [.afut i], lay := w.lay + 1 }, .ok ()) := by
  simp only [registerEager, run_bind, getW_run, bindR_ok, setAdd_afut P .eager w w.eager i hx]
  split <;> rfl

theorem registerEager_nil (P : Ops) (w : CW) (i : Nat) (he : w.eager = []) :
    registerEager P (.afut i) w = ({ w with eager := [.afut i], lay := w.lay + 1 }, .ok ()) := by
  rw [registerEager_run, setAddSpec_proven']
  simp [hashFuel_succ, cands, he, probe_nil, bindR]

theorem unregisterEager_one (P : Ops) (w : CW) (i : Nat) (he : w.eager = [.afut i]) :
    unregisterEager P (.afut i) w = ({ w with eager := [] }, .ok ()) := by
  rw [unregisterEager_run]
  simp [hashFuel_succ, cands, he, probe_cons, bindR]

theorem registerTask_nil (P : Ops) (w : CW) (i : Nat) (hs : w.sched = []) :
    registerTask P (.afut i) w = ({ w with sched := [.afut i], lay := w.lay + 1 }, .ok ()) := by
  rw [registerTask_run]
  simp [weakrefable, hashFuel_succ, cands, hs, probe_nil, bindR]

/-! ## `_current_tasks` keyed by loops (identity-hashed; no user code runs) -/

theorem curGet_nil (P : Ops) (w : CW) (l : Nat) (hc : w.cur = []) : curGet P (.loop l) w = (w, .ok .none) := by
  rw [curGetSpec_proven]; simp [hashFuel_succ, cands, hc, probe_nil, bindR]

theorem curGet_one (P : Ops) (w : CW) (l : Nat) (t : V) (hc : w.cur = [(.loop l, t)]) :
    curGet P (.loop l) w = (w, .ok t) := by
  rw [curGetSpec_proven]; simp [hashFuel_succ, cands, hc, probe_cons, bindR]

theorem curSet_nil (P : Ops) (w : CW) (l : Nat) (v : V) (hc : w.cur = []) :
    curSet P (.loop l) v w = ({ w with cur := [(.loop l, v)], lay := w.lay + 1 }, .ok ()) := by
  simp [curSet, run_bind, keyHash_run, hashFuel_succ, cands, hc, probe_nil, bindR]

theorem curSet_one (P : Ops) (w : CW) (l : Nat) (t v : V) (hc : w.cur = [(.loop l, t)]) :
    curSet P (.loop l) v w = ({ w with cur := [(.loop l, v)] }, .ok ()) := by
  simp [curSet, run_bind, keyHash_run, hashFuel_succ, cands, hc, probe_cons, bindR]

theorem curDel_nil (P : Ops) (w : CW) (l : Nat) (hc : w.cur = []) :
    curDel P (.loop l) w = raisedNew w .keyE [.loop l] := by
  simp [curDel, run_bind, keyHash_run, hashFuel_succ, cands, hc, probe_nil, bindR, newExc, raisedNew, raise,
    CW.withExc]

theorem curDel_one (P : Ops) (w : CW) (l : Nat) (t : V) (hc : w.cur = [(.loop l, t)]) :
    curDel P (.loop l) w = ({ w with cur := [] }, .ok ()) := by
  simp [curDel, run_bind, keyHash_run, hashFuel_succ, cands, hc, probe_cons, bindR]

end PyLean.AsyncioFut.H
