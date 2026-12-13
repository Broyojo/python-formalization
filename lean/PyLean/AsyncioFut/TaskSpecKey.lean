import PyLean.AsyncioFut.TaskSpec1

/-!
# `current_task`, `all_tasks` and the task registries (`Lib/asyncio/tasks.py`) over Python's
# hash-table semantics (`TaskHash.lean`)

For every `Ops` (so for every user `__eq__`, which may return any object, raise, or run any code)
and every world (so for every hash of a `str` or identity-hashed object, every user `__hash__`, and
every probe sequence, which may visit an entry more than once, and iteration order of the tables): the exact sequence of hashing, identity tests and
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

theorem mem_eligOf {α} (w : CW) (key : α → V) (h : Int) (es : List α) (p : Nat × α) :
    p ∈ eligOf w key h es ↔ es[p.1]? = some p.2 ∧ phash w hashFuel (key p.2) = .ok h := by
  unfold eligOf
  rw [List.mem_filter, List.mem_map]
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

theorem eligOf_pos {α} (w : CW) (key : α → V) (h : Int) (es : List α) (p q : Nat × α)
    (hp : p ∈ eligOf w key h es) (hq : q ∈ eligOf w key h es) (he : q.1 = p.1) : q = p := by
  rw [mem_eligOf] at hp hq
  have : some q.2 = some p.2 := by rw [← hq.1, ← hp.1, he]
  exact Prod.ext he (Option.some.inj this)

theorem mem_hitsOf {α} (w : CW) (t : Tbl) (key : α → V) (h : Int) (es : List α) (p : Nat × α)
    (hp : p ∈ hitsOf w t key h es) : p ∈ eligOf w key h es := by
  unfold hitsOf at hp
  rw [List.mem_filterMap] at hp
  obtain ⟨q, -, hq⟩ := hp
  exact (List.mem_filter.mp (List.mem_of_getElem? hq)).1

/-- The entries a lookup compares are exactly the entries of equal stored hash (each perhaps
more than once). -/
theorem mem_cands {α} (w : CW) (t : Tbl) (key : α → V) (h : Int) (es : List α) (p : Nat × α) :
    p ∈ cands w t key h es ↔ es[p.1]? = some p.2 ∧ phash w hashFuel (key p.2) = .ok h := by
  rw [← mem_eligOf]
  unfold cands
  rw [List.mem_append, List.mem_filter]
  constructor
  · rintro (hp | ⟨hp, -⟩)
    · exact mem_hitsOf w t key h es p hp
    · exact hp
  · intro hp
    cases hany : (hitsOf w t key h es).any fun r => r.1 == p.1
    · right
      exact ⟨hp, by simp⟩
    · left
      rw [List.any_eq_true] at hany
      obtain ⟨r, hr, hre⟩ := hany
      have := eligOf_pos w key h es p r hp (mem_hitsOf w t key h es r hr) (by simpa using hre)
      exact this ▸ hr

@[simp] theorem cands_nil {α} (w : CW) (t : Tbl) (key : α → V) (h : Int) :
    cands w t key h ([] : List α) = [] := by
  simp [cands, hitsOf, eligOf]

theorem filterMap_eq_replicate {β : Type _} {γ : Type _} [DecidableEq β] (a : β) (x : γ) (f : β → Option γ)
    (hf : ∀ q, f q = if q = a then some x else none) :
    ∀ L : List β, L.filterMap f = List.replicate (L.count a) x := by
  intro L
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [List.filterMap_cons, hf, List.count_cons]
    by_cases hq : q = a
    · simp [hq, ih, List.replicate_succ]
    · simp [hq, ih]

theorem visits_pos (w : CW) (t : Tbl) (h : Int) (v : V) (n : Nat) : 0 < visits w t h v n := by
  unfold visits; dsimp only; split <;> omega

/-- A table of one entry of equal hash: the lookup compares it `visits` times. -/
theorem cands_single {α} (w : CW) (t : Tbl) (key : α → V) (h : Int) (e : α)
    (hk : phash w hashFuel (key e) = .ok h) :
    cands w t key h [e] = List.replicate (visits w t h (key e) 0) (0, e) := by
  have he : eligOf w key h [e] = [(0, e)] := by simp [eligOf, hk]
  have hh : hitsOf w t key h [e] = List.replicate ((w.pseq t w.lay h).count (key e, 0)) (0, e) := by
    unfold hitsOf
    rw [he]
    apply filterMap_eq_replicate
    intro q
    rcases q with ⟨v, n⟩
    by_cases hv : key e = v
    · subst hv
      cases n <;> simp
    · have : (v, n) ≠ (key e, 0) := fun h => hv (congrArg Prod.fst h).symm
      simp [hv, this, Ne.symm hv]
  unfold cands visits
  rw [hh, he]
  generalize (w.pseq t w.lay h).count (key e, 0) = c
  cases c with
  | zero => simp
  | succ c => simp [List.replicate_succ]

/-- A table of one entry of another hash: nothing is compared. -/
theorem cands_single_ne {α} (w : CW) (t : Tbl) (key : α → V) (h h' : Int) (e : α)
    (hk : phash w hashFuel (key e) = .ok h') (hne : h' ≠ h) : cands w t key h [e] = [] := by
  have he : eligOf w key h [e] = [] := by simp [eligOf, hk, hne]
  simp [cands, hitsOf, he]

/-- `n` visits of one comparison: the first that finds the entry equal ends the lookup; an
exception propagates. -/
def eqVisits (c : M Bool) : Nat → M Bool
  | 0 => pure false
  | n + 1 => do if ← c then pure true else eqVisits c n

theorem eqVisits_succ (c : M Bool) (n : Nat) (w : CW) :
    eqVisits c (n + 1) w = bindR (c w) fun b w1 => if b then (w1, .ok true) else eqVisits c n w1 := by
  show (c >>= fun b => if b = true then pure true else eqVisits c n) w = _
  simp only [M.bind_run]
  rcases c w with ⟨w1, e | b⟩
  · rfl
  · cases b <;> rfl

/-- A comparison that returns `b` and changes nothing: `n ≥ 1` visits give `b`. -/
theorem eqVisits_pure (c : M Bool) (w : CW) (b : Bool) (hc : c w = (w, .ok b)) :
    ∀ n, eqVisits c (n + 1) w = (w, .ok b) := by
  intro n
  induction n with
  | zero => rw [eqVisits_succ, hc]; cases b <;> rfl
  | succ n ih => rw [eqVisits_succ, hc]; cases b
                 · exact ih
                 · rfl

/-- `f` applied `n` times. -/
def iterW (f : CW → CW) : Nat → CW → CW
  | 0, w => w
  | n + 1, w => iterW f n (f w)

/-- A comparison that always answers `False` after a step `f` of the world: `n` visits run `f`
`n` times. -/
theorem eqVisits_false (c : M Bool) (f : CW → CW) (hc : ∀ w', c w' = (f w', .ok false)) :
    ∀ n w, eqVisits c n w = (iterW f n w, .ok false) := by
  intro n
  induction n with
  | zero => intro w; rfl
  | succ n ih => intro w; rw [eqVisits_succ, hc]; exact ih (f w)

/-- Probing `n` copies of one entry that is not the key itself: `n` visits of the comparison. -/
theorem probe_rep {α} (key : α → V) (ident : Bool) (cmp : V → V → M Bool) (k : V) (p : Nat × α)
    (hid : (ident && decide (key p.2 = k)) = false) :
    ∀ n w, probe key ident cmp k (List.replicate n p) w =
      bindR (eqVisits (cmp (key p.2) k) n w) fun b w1 => (w1, .ok (if b then some p else none)) := by
  intro n
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    rw [List.replicate_succ, probe_cons, eqVisits_succ]
    simp only [hid, Bool.false_eq_true, ite_false]
    rcases cmp (key p.2) k w with ⟨w1, e | b⟩
    · rfl
    · cases b
      · simp only [bindR_ok, Bool.false_eq_true, ite_false]; exact ih w1
      · rfl

/-- A lookup in a table of one entry of equal hash that is the key itself (identity tested). -/
theorem probe_single_id {α} (w : CW) (t : Tbl) (key : α → V) (h : Int) (e : α) (cmp : V → V → M Bool)
    (hk : phash w hashFuel (key e) = .ok h) :
    probe key true cmp (key e) (cands w t key h [e]) w = (w, .ok (some (0, e))) := by
  rw [cands_single w t key h e hk]
  obtain ⟨n, hn⟩ : ∃ n, visits w t h (key e) 0 = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (visits_pos w t h (key e) 0)).symm⟩
  rw [hn, List.replicate_succ, probe_cons]
  simp

theorem probe_single_id' {α} (w : CW) (t : Tbl) (key : α → V) (h : Int) (e : α) (cmp : V → V → M Bool)
    (k : V) (hke : key e = k) (hk : phash w hashFuel (key e) = .ok h) :
    probe key true cmp k (cands w t key h [e]) w = (w, .ok (some (0, e))) := by
  subst hke; exact probe_single_id w t key h e cmp hk

/-- A lookup in a table of one entry of equal hash that is not the key: `visits` comparisons. -/
theorem probe_single {α} (w : CW) (t : Tbl) (key : α → V) (h : Int) (e : α) (ident : Bool)
    (cmp : V → V → M Bool) (k : V) (hk : phash w hashFuel (key e) = .ok h)
    (hid : (ident && decide (key e = k)) = false) :
    probe key ident cmp k (cands w t key h [e]) w =
      bindR (eqVisits (cmp (key e) k) (visits w t h (key e) 0) w) fun b w1 =>
        (w1, .ok (if b then some (0, e) else none)) := by
  rw [cands_single w t key h e hk]
  exact probe_rep key ident cmp k (0, e) hid _ w

/-- The same, for a comparison that returns `b` and changes nothing. -/
theorem probe_single_pure {α} (w : CW) (t : Tbl) (key : α → V) (h : Int) (e : α) (ident : Bool)
    (cmp : V → V → M Bool) (k : V) (b : Bool) (hk : phash w hashFuel (key e) = .ok h)
    (hid : (ident && decide (key e = k)) = false) (hc : cmp (key e) k w = (w, .ok b)) :
    probe key ident cmp k (cands w t key h [e]) w = (w, .ok (if b then some (0, e) else none)) := by
  rw [probe_single w t key h e ident cmp k hk hid]
  obtain ⟨n, hn⟩ : ∃ n, visits w t h (key e) 0 = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (visits_pos w t h (key e) 0)).symm⟩
  rw [hn, eqVisits_pure _ w b hc n]
  rfl

/-! ## `current_task` -/

/-- `_current_tasks.get(key)` (`dict_get_impl`, `Objects/dictobject.c:4749-4769`), for every
`Ops`, world and key: hash the key (a hash `TypeError` becomes `TypeError("cannot use '<type>' as
a dict key (<message>)")`, any other exception propagates); then probe the entries whose stored
hash is equal, in the world's probe sequence (`cands`, which may visit an entry more than once),
each by identity and then `PyObject_RichCompareBool(stored, key)` (`CmpSpec`); for the first
match, the value its entry holds after the lookup (so after every `__eq__` the lookup ran,
`dictobject.c:1383`), or `None`. -/
def CurGetSpec : Prop :=
  ∀ (P : Ops) (w : CW) (k : V),
    curGet P k w = match phash w hashFuel k with
      | .error e => hashErr "dict key" (qualTypeName w k) e w
      | .ok h => bindR (probe Prod.fst true (cmpBool P cmpFuel) k (cands w .cur Prod.fst h w.cur) w)
          fun r w1 => (w1, .ok (match r with
            | some p => curVal w1 p.1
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

/-- `get` on a table of one entry `(k0, v)` of the key's hash, for a comparison that returns `b`
and changes nothing. -/
theorem curGet_single (P : Ops) (w : CW) (k0 v k : V) (h : Int) (b : Bool) (hc : w.cur = [(k0, v)])
    (hk : phash w hashFuel k = .ok h) (hk0 : phash w hashFuel k0 = .ok h)
    (hb : k0 ≠ k → cmpBool P cmpFuel k0 k w = (w, .ok b)) :
    curGet P k w = (w, .ok (if k0 = k ∨ b then v else .none)) := by
  rw [curGetSpec_proven, hk]
  simp only [hc]
  by_cases h0 : k0 = k
  · rw [probe_single_id' w .cur Prod.fst h (k0, v) (cmpBool P cmpFuel) k h0 hk0]
    simp [bindR, curVal, hc, h0]
  · rw [probe_single_pure w .cur Prod.fst h (k0, v) true (cmpBool P cmpFuel) k b hk0 (by simpa using h0) (hb h0)]
    cases b <;> simp [bindR, curVal, hc, h0]

theorem ct_fset (P : Ops) (w : CW) (a b : Nat) (t : V) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true])
    (hc : w.cur = [(.fset a, t)]) : currentTask P (.fset b) w = (w, .ok t) := by
  have hab : a ≠ b := fun e => by subst e; simp [ha] at hb
  have hpe := (pureEq_fset1T' w a b ha hb).1
  have hcmp : cmpBool P cmpFuel (.fset a) (.fset b) w = (w, .ok true) := by
    simp only [cmpBool_cmpFuel, richCmp, subRev, slotEqI, builtinEq, numV, hpe, hab]
    simp [hab, hpe, bindR, cmpTruth, getW, bind, pure]
  rw [currentTask_ne P _ w (fun h => by cases h),
    curGet_single P w _ _ _ _ true hc (phash_fsetT w b hb) (phash_fset1 w a ha) (fun _ => hcmp)]
  simp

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
  have hcmp : cmpBool P cmpFuel (.tup4 (.int 1) (.str s) .none .none) (.tup4 (.bool true) (.str s) .none .none) w
      = (w, .ok true) := by
    rw [cmpBool_cmpFuel, ite_cond_eq_false _ _ (eq_false hne), hr]
    rfl
  rw [currentTask_ne P _ w (fun h => by cases h), curGet_single P w _ _ _ X true hc h1 h2 (fun _ => hcmp)]
  simp

theorem ct_kid (P : Ops) (w : CW) (k : Nat) (h : Int) (t : V) (hc : w.cur = [(.ukey k, t)]) (hk : w.uh k = .ok h) :
    currentTask P (.ukey k) w = (w, .ok t) := by
  have hh : phash w hashFuel (.ukey k) = .ok (userHash h) := by simp [hashFuel_succ, hk]
  rw [currentTask_ne P _ w (fun h => by cases h), curGet_single P w _ _ _ _ true hc hh hh (fun h => absurd rfl h)]
  simp

theorem ct_hgate (P : Ops) (w : CW) (k : Nat) (t : V) (hc : w.cur = [(.ukey k, t)]) (hk : w.uh k = .ok 5) :
    currentTask P (.int 7) w = (w, .ok .none) := by
  rw [currentTask_ne P _ w (fun h => by cases h), curGetSpec_proven P w]
  have hh : phash w hashFuel (V.ukey k, t).1 = .ok 5 := by simp [hashFuel_succ, hk, userHash_five]
  simp only [hashFuel_succ, phash_int, hashInt_seven, hc]
  rw [cands_single_ne w .cur Prod.fst 7 5 _ hh (by decide)]
  rfl

/-- One visit of the entry `K(k)` by a lookup of `o` (an `int`), or of the entry `o` by a lookup
of `K(k)`: `K.__eq__(o)` runs (directly, or reflected after `int.__eq__` returned
`NotImplemented`); `NotImplemented` again means unequal (`K(k) is not o`); any other result is
read by `PyObject_IsTrue`; an exception propagates. -/
def kVisit (P : Ops) (k : Nat) (o : V) : M Bool := fun w =>
  bindR (P.meth (.ukey k) .eq [o] w) fun r w1 =>
    if r ≠ .notImpl then cmpTruth P r w1 else (w1, .ok false)

theorem cmpBool_k_int (P : Ops) (k : Nat) (n : Int) (w : CW) :
    cmpBool P cmpFuel (.ukey k) (.int n) w = kVisit P k (.int n) w := by
  simp only [cmpBool_cmpFuel, richCmp, slotEqI, builtinEq, numV, kVisit,
    show subRev (.int n) (.ukey k) = false from rfl, show subRev (.ukey k) (.int n) = false from rfl]
  simp only [M.bind_run, getW_run, M.pure_run, reduceCtorEq, ite_false, Bool.false_eq_true]
  rcases P.meth (.ukey k) .eq [.int n] w with ⟨w1, e | r⟩
  · rfl
  · by_cases hr : r = .notImpl
    · subst hr; simp [bindR, bind, pure, getW, cmpTruth]
    · simp [hr, bindR]

theorem cmpBool_int_k (P : Ops) (k : Nat) (n : Int) (w : CW) :
    cmpBool P cmpFuel (.int n) (.ukey k) w = kVisit P k (.int n) w := by
  simp only [cmpBool_cmpFuel, richCmp, slotEqI, builtinEq, numV, kVisit,
    show subRev (.int n) (.ukey k) = false from rfl, show subRev (.ukey k) (.int n) = false from rfl]
  simp only [M.bind_run, getW_run, M.pure_run, reduceCtorEq, ite_false, Bool.false_eq_true, ne_eq,
    not_true_eq_false, ite_true]
  rcases P.meth (.ukey k) .eq [.int n] w with ⟨w1, e | r⟩
  · rfl
  · by_cases hr : r = .notImpl
    · subst hr; simp [bindR, bind, pure, getW, cmpTruth]
    · simp [hr, bindR]

theorem ct_keq (P : Ops) (w : CW) (k : Nat) (t : V) (hc : w.cur = [(.ukey k, t)]) (hk : w.uh k = .ok 5) :
    currentTask P (.int 5) w =
      bindR (eqVisits (kVisit P k (.int 5)) (visits w .cur 5 (.ukey k) 0) w) fun b w1 =>
        (w1, .ok (if b then curVal w1 0 else .none)) := by
  rw [currentTask_ne P _ w (fun h => by cases h), curGetSpec_proven P w]
  have hh : phash w hashFuel (V.ukey k, t).1 = .ok 5 := by simp [hashFuel_succ, hk, userHash_five]
  simp only [hashFuel_succ, phash_int, hashInt_five, hc]
  rw [probe_single w .cur Prod.fst 5 _ true _ _ hh (by simp)]
  have : cmpBool P cmpFuel (V.ukey k, t).1 (.int 5) = kVisit P k (.int 5) := funext (cmpBool_k_int P k 5)
  rw [this]
  rcases eqVisits (kVisit P k (.int 5)) (visits w .cur 5 (.ukey k) 0) w with ⟨w1, e | b⟩
  · rfl
  · cases b <;> rfl

theorem ct_krefl (P : Ops) (w : CW) (k : Nat) (t : V) (hc : w.cur = [(.int 5, t)]) (hk : w.uh k = .ok 5) :
    currentTask P (.ukey k) w =
      bindR (eqVisits (kVisit P k (.int 5)) (visits w .cur 5 (.int 5) 0) w) fun b w1 =>
        (w1, .ok (if b then curVal w1 0 else .none)) := by
  rw [currentTask_ne P _ w (fun h => by cases h), curGetSpec_proven P w]
  have hh : phash w hashFuel (V.int 5, t).1 = .ok 5 := by simp [hashFuel_succ, hashInt_five]
  simp only [hashFuel_succ, phash_ukey, hk, userHash_five, hc]
  rw [probe_single w .cur Prod.fst 5 _ true _ _ hh (by simp)]
  have : cmpBool P cmpFuel (V.int 5, t).1 (.ukey k) = kVisit P k (.int 5) := funext (cmpBool_int_k P k 5)
  rw [this]
  rcases eqVisits (kVisit P k (.int 5)) (visits w .cur 5 (.int 5) 0) w with ⟨w1, e | b⟩
  · rfl
  · cases b <;> rfl

theorem kVisit_false (P : Ops) (k : Nat) (o : V) (w w1 : CW)
    (h : P.meth (.ukey k) .eq [o] w = (w1, .ok (.bool false))) : kVisit P k o w = (w1, .ok false) := by
  simp [kVisit, h, bindR, cmpTruth]

theorem kVisit_true (P : Ops) (k : Nat) (o : V) (w w1 : CW)
    (h : P.meth (.ukey k) .eq [o] w = (w1, .ok (.bool true))) : kVisit P k o w = (w1, .ok true) := by
  simp [kVisit, h, bindR, cmpTruth]

/-- Two or more visits of a comparison that answers `False` and then `True`: `True`, in the world
after the second call. -/
theorem eqVisits_ft (c : M Bool) (w w1 w2 : CW) (n : Nat) (hn : 2 ≤ n)
    (h1 : c w = (w1, .ok false)) (h2 : c w1 = (w2, .ok true)) : eqVisits c n w = (w2, .ok true) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  rw [eqVisits_succ, h1, bindR_ok, if_neg (by simp), eqVisits_succ, h2]
  rfl

/-- Checked on 3.15.2: with `K` (hash 5) stored under a layout whose probe sequence visits it
twice, a `K.__eq__(5)` that returns `False` and then `True` makes `current_task(5)` find it on the
second visit, and the value returned is the one the entry holds after those calls. -/
theorem ct_kft (P : Ops) (w w1 w2 : CW) (k : Nat) (t : V) (hc : w.cur = [(.ukey k, t)]) (hk : w.uh k = .ok 5)
    (hv : 2 ≤ visits w .cur 5 (.ukey k) 0)
    (h1 : P.meth (.ukey k) .eq [.int 5] w = (w1, .ok (.bool false)))
    (h2 : P.meth (.ukey k) .eq [.int 5] w1 = (w2, .ok (.bool true))) :
    currentTask P (.int 5) w = (w2, .ok (curVal w2 0)) := by
  rw [ct_keq P w k t hc hk, eqVisits_ft _ w w1 w2 _ hv (kVisit_false P k _ w w1 h1) (kVisit_true P k _ w1 w2 h2)]
  rfl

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
  have hh : phash w hashFuel (.loop l) = .ok (w.hb (.loop l)) := rfl
  rw [curGet_single P w _ _ _ _ true hc hh hh (fun h => absurd rfl h)]
  simp

/-- **`current_task(loop=None)`** (`tasks.py:37-41`, the pure-Python `_py_current_task`). For every
`Ops`, world and argument: `loop` `None` becomes the running loop (`RuntimeError('no running event
loop')` without one, the C `events.get_running_loop`, `_asynciomodule.c:3684-3697`); then
`_current_tasks.get(loop)` (`CurGetSpec`, with `CmpSpec` and `probe_cons`): the probe sequence may
visit an entry more than once (`cands`), and the value is read after the lookup.

For every `Ops` (whatever `K.__eq__` does) and world (every hash and probe sequence), checked on
3.15.2: `frozenset({True})` finds the task stored under `frozenset({1})`, and `(True, s, None,
None)` the one under `(1, s, None, None)` (`==` by value, not by structure); a key `K` finds its
own entry without calling `K.__eq__` (identity first); a key whose hash differs is not compared;
with `K` (hash 5) stored, `current_task(5)` calls `K.__eq__(5)` once per visit the probe sequence
makes (`visits`) until a true result, and returns the value the entry holds after those calls
(`K.__eq__` may have replaced it), `None`, or `K.__eq__`'s exception; so when the sequence visits
`K` twice and `K.__eq__` returns `False` and then `True`, the task is found; with `5` stored,
`current_task(K)` calls the reflected `K.__eq__(5)` the same way (`int.__eq__` returns
`NotImplemented`); a `set` raises `TypeError("cannot use 'set' as a dict key (unhashable type:
'set')")`, a `K` whose `__hash__` raises `TypeError(m)` raises `TypeError("cannot use 'K' as a dict
key (m)")` and one whose `__hash__` raises another class propagates it; with the running loop `l`
stored, `current_task()` returns its task. -/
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
      bindR (eqVisits (kVisit P k (.int 5)) (visits w .cur 5 (.ukey k) 0) w) fun b w1 =>
        (w1, .ok (if b then curVal w1 0 else .none))) ∧
  (∀ (P : Ops) (w w1 w2 : CW) (k : Nat) (t : V), w.cur = [(.ukey k, t)] → w.uh k = .ok 5 →
    2 ≤ visits w .cur 5 (.ukey k) 0 →
    P.meth (.ukey k) .eq [.int 5] w = (w1, .ok (.bool false)) →
    P.meth (.ukey k) .eq [.int 5] w1 = (w2, .ok (.bool true)) →
    currentTask P (.int 5) w = (w2, .ok (curVal w2 0))) ∧
  (∀ (P : Ops) (w : CW) (k : Nat) (t : V), w.cur = [(.int 5, t)] → w.uh k = .ok 5 →
    currentTask P (.ukey k) w =
      bindR (eqVisits (kVisit P k (.int 5)) (visits w .cur 5 (.int 5) 0) w) fun b w1 =>
        (w1, .ok (if b then curVal w1 0 else .none))) ∧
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
    fun P w a b t ha hb hc => ct_fset P w a b t ha hb hc, fun P w s t hc => ct_tup P w s t hc,
    fun P w k h t hc hk => ct_kid P w k h t hc hk, fun P w k t hc hk => ct_hgate P w k t hc hk,
    fun P w k t hc hk => ct_keq P w k t hc hk,
    fun P w w1 w2 k t hc hk hv h1 h2 => ct_kft P w w1 w2 k t hc hk hv h1 h2,
    fun P w k t hc hk => ct_krefl P w k t hc hk,
    fun P w s => ct_set P w s, fun P w k m hk => ct_herrT P w k m hk, fun P w k n m hk => ct_herrU P w k n m hk,
    fun P w l t hr hc => ct_run P w l t hr hc⟩
  simp only [currentTask, getRunningLoop, run_bind, run_ite, getW_run, bindR_ok]
  split
  · split <;> rfl
  · rfl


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
          | some p => ({ w1 with sched := w1.sched.eraseIdx p.1, lay := w1.lay + 1 }, .ok ())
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

/-- `frozenset({1}) == frozenset({True})` through the weak reference comparison. -/
theorem weakCmp_fset1T (P : Ops) (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true]) :
    weakCmp P (.fset a) (.fset b) w = (w, .ok true) := by
  have hpe := (pureEq_fset1T' w a b ha hb).1
  simp [weakCmp, richCmp, subRev, slotEqI, builtinEq, numV, hpe, cmpTruth, bindR, getW, bind, pure]

/-- One or more visits of a comparison whose first call raises: the exception. -/
theorem eqVisits_raise (c : M Bool) (w w1 : CW) (e : V) (n : Nat) (hn : 1 ≤ n)
    (h : c w = (w1, .error e)) : eqVisits c n w = (w1, .error e) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [eqVisits_succ, h]; rfl

theorem weakCmp_kk (P : Ops) (k : Nat) (w w1 : CW) (r : V) (hr : r ≠ .notImpl)
    (h : P.meth (.ukey k) .eq [.ukey k] w = (w1, .ok r)) :
    weakCmp P (.ukey k) (.ukey k) w = cmpTruth P r w1 := by
  simp [weakCmp, richCmp, subRev, slotEqI, M.bind_run, h, bindR, hr]

theorem weakCmp_kk_raise (P : Ops) (k : Nat) (w w1 : CW) (e : V)
    (h : P.meth (.ukey k) .eq [.ukey k] w = (w1, .error e)) :
    weakCmp P (.ukey k) (.ukey k) w = (w1, .error e) := by
  simp [weakCmp, richCmp, subRev, slotEqI, M.bind_run, h, bindR]

theorem phash_ukeyF (w : CW) (k : Nat) (h : Int) (hk : w.uh k = .ok h) :
    phash w hashFuel (.ukey k) = .ok (userHash h) := by
  simp [hashFuel_succ, hk]

/-- `_register_task(K)` with `K` already in the `WeakSet`: `K.__eq__(K)` (through
`weakref_richcompare`, no identity shortcut) once per visit the probe sequence makes, until a true
result; a second reference is stored when none is. -/
theorem rt_kvis (P : Ops) (w : CW) (k : Nat) (h : Int) (hs : w.sched = [.ukey k]) (hk : w.uh k = .ok h) :
    registerTask P (.ukey k) w =
      bindR (eqVisits (weakCmp P (.ukey k) (.ukey k)) (visits w .sched (userHash h) (.ukey k) 0) w) fun b w1 =>
        if b then (w1, .ok ()) else ({ w1 with sched := w1.sched ++ [.ukey k], lay := w1.lay + 1 }, .ok ()) := by
  rw [registerTask_run]
  simp only [weakrefable, Bool.not_true, Bool.false_eq_true, ite_false, phash_ukeyF w k h hk, hs]
  rw [probe_single w .sched id (userHash h) (.ukey k) false (weakCmp P) (.ukey k) (phash_ukeyF w k h hk) (by simp)]
  simp only [id]
  rcases eqVisits (weakCmp P (.ukey k) (.ukey k)) (visits w .sched (userHash h) (.ukey k) 0) w with ⟨w1, e | b⟩
  · rfl
  · cases b <;> rfl

theorem unregisterTask_kvis (P : Ops) (w : CW) (k : Nat) (h : Int) (hs : w.sched = [.ukey k]) (hk : w.uh k = .ok h) :
    unregisterTask P (.ukey k) w =
      bindR (eqVisits (weakCmp P (.ukey k) (.ukey k)) (visits w .sched (userHash h) (.ukey k) 0) w) fun b w1 =>
        if b then ({ w1 with sched := w1.sched.eraseIdx 0, lay := w1.lay + 1 }, .ok ()) else (w1, .ok ()) := by
  rw [unregisterTask_run]
  simp only [weakrefable, Bool.not_true, Bool.false_eq_true, ite_false, phash_ukeyF w k h hk, hs]
  rw [probe_single w .sched id (userHash h) (.ukey k) false (weakCmp P) (.ukey k) (phash_ukeyF w k h hk) (by simp)]
  simp only [id]
  rcases eqVisits (weakCmp P (.ukey k) (.ukey k)) (visits w .sched (userHash h) (.ukey k) 0) w with ⟨w1, e | b⟩
  · rfl
  · cases b <;> rfl

theorem rt_kfalse (P : Ops) (w : CW) (f : CW → CW) (k : Nat) (h : Int) (hs : w.sched = [.ukey k])
    (hk : w.uh k = .ok h) (hm : ∀ w', P.meth (.ukey k) .eq [.ukey k] w' = (f w', .ok (.bool false))) :
    registerTask P (.ukey k) w =
      (let w1 := iterW f (visits w .sched (userHash h) (.ukey k) 0) w
       ({ w1 with sched := w1.sched ++ [.ukey k], lay := w1.lay + 1 }, .ok ())) := by
  rw [rt_kvis P w k h hs hk, eqVisits_false _ f (fun w' => by
    rw [weakCmp_kk P k w' (f w') _ (by simp) (hm w')]; rfl)]
  rfl

theorem rt_kft (P : Ops) (w w1 w2 : CW) (k : Nat) (h : Int) (hs : w.sched = [.ukey k]) (hk : w.uh k = .ok h)
    (hv : 2 ≤ visits w .sched (userHash h) (.ukey k) 0)
    (h1 : P.meth (.ukey k) .eq [.ukey k] w = (w1, .ok (.bool false)))
    (h2 : P.meth (.ukey k) .eq [.ukey k] w1 = (w2, .ok (.bool true))) :
    registerTask P (.ukey k) w = (w2, .ok ()) := by
  rw [rt_kvis P w k h hs hk, eqVisits_ft _ w w1 w2 _ hv
    (by rw [weakCmp_kk P k w w1 _ (by simp) h1]; rfl) (by rw [weakCmp_kk P k w1 w2 _ (by simp) h2]; rfl)]
  rfl

theorem rt_kraise (P : Ops) (w w1 : CW) (k : Nat) (h : Int) (e : V) (hs : w.sched = [.ukey k]) (hk : w.uh k = .ok h)
    (hm : P.meth (.ukey k) .eq [.ukey k] w = (w1, .error e)) :
    registerTask P (.ukey k) w = (w1, .error e) := by
  rw [rt_kvis P w k h hs hk, eqVisits_raise _ w w1 e _ (visits_pos ..) (weakCmp_kk_raise P k w w1 e hm)]
  rfl

theorem ut_kfalse (P : Ops) (w : CW) (f : CW → CW) (k : Nat) (h : Int) (hs : w.sched = [.ukey k])
    (hk : w.uh k = .ok h) (hm : ∀ w', P.meth (.ukey k) .eq [.ukey k] w' = (f w', .ok (.bool false))) :
    unregisterTask P (.ukey k) w = (iterW f (visits w .sched (userHash h) (.ukey k) 0) w, .ok ()) := by
  rw [unregisterTask_kvis P w k h hs hk, eqVisits_false _ f (fun w' => by
    rw [weakCmp_kk P k w' (f w') _ (by simp) (hm w')]; rfl)]
  rfl

theorem ut_kft (P : Ops) (w w1 w2 : CW) (k : Nat) (h : Int) (hs : w.sched = [.ukey k]) (hk : w.uh k = .ok h)
    (hv : 2 ≤ visits w .sched (userHash h) (.ukey k) 0)
    (h1 : P.meth (.ukey k) .eq [.ukey k] w = (w1, .ok (.bool false)))
    (h2 : P.meth (.ukey k) .eq [.ukey k] w1 = (w2, .ok (.bool true))) :
    unregisterTask P (.ukey k) w = ({ w2 with sched := w2.sched.eraseIdx 0, lay := w2.lay + 1 }, .ok ()) := by
  rw [unregisterTask_kvis P w k h hs hk, eqVisits_ft _ w w1 w2 _ hv
    (by rw [weakCmp_kk P k w w1 _ (by simp) h1]; rfl) (by rw [weakCmp_kk P k w1 w2 _ (by simp) h2]; rfl)]
  rfl

theorem ut_kraise (P : Ops) (w w1 : CW) (k : Nat) (h : Int) (e : V) (hs : w.sched = [.ukey k]) (hk : w.uh k = .ok h)
    (hm : P.meth (.ukey k) .eq [.ukey k] w = (w1, .error e)) :
    unregisterTask P (.ukey k) w = (w1, .error e) := by
  rw [unregisterTask_kvis P w k h hs hk, eqVisits_raise _ w w1 e _ (visits_pos ..) (weakCmp_kk_raise P k w w1 e hm)]
  rfl

theorem rt_int (P : Ops) (w : CW) : registerTask P (.int 0) w =
    raisedNew w .typeE [.str "cannot create weak reference to 'int' object"] := by
  rw [registerTask_run]; simp [weakrefable, typeName]

theorem rt_set (P : Ops) (w : CW) (s : Nat) : registerTask P (.set s) w =
    raisedNew w .typeE [.str "cannot use 'weakref.ReferenceType' as a set element (unhashable type: 'set')"] := by
  rw [registerTask_run]; simp [weakrefable, hashFuel_succ, hashErr]

theorem rt_fset (P : Ops) (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true])
    (hs : w.sched = [.fset a]) : registerTask P (.fset b) w = (w, .ok ()) := by
  rw [registerTask_run, phash_fsetT w b hb]
  simp only [weakrefable, Bool.not_true, Bool.false_eq_true, ite_false, hs]
  rw [probe_single_pure w .sched id _ (.fset a) false (weakCmp P) (.fset b) true (phash_fset1 w a ha) (by simp)
    (weakCmp_fset1T P w a b ha hb)]
  rfl

theorem ut_fset (P : Ops) (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true])
    (hs : w.sched = [.fset a]) : unregisterTask P (.fset b) w = ({ w with sched := [], lay := w.lay + 1 }, .ok ()) := by
  rw [unregisterTask_run, phash_fsetT w b hb]
  simp only [weakrefable, Bool.not_true, Bool.false_eq_true, ite_false, hs]
  rw [probe_single_pure w .sched id _ (.fset a) false (weakCmp P) (.fset b) true (phash_fset1 w a ha) (by simp)
    (weakCmp_fset1T P w a b ha hb)]
  simp [bindR, hs]

theorem rt_afut (P : Ops) (w : CW) (i : Nat) (hs : w.sched = [.afut i]) :
    registerTask P (.afut i) w = (w, .ok ()) := by
  rw [registerTask_run]
  simp only [weakrefable, Bool.not_true, Bool.false_eq_true, ite_false, hs]
  rw [show phash w hashFuel (.afut i) = .ok (w.hb (.afut i)) from rfl]
  dsimp only
  rw [probe_single_pure w .sched id (w.hb (.afut i)) (.afut i) false (weakCmp P) (.afut i) true rfl (by simp)
    (by show weakCmp P (.afut i) (.afut i) w = _; rw [weakCmp_afut]; simp)]
  rfl

theorem ut_two (P : Ops) (w : CW) (i j : Nat) (hij : i ≠ j) (hs : w.sched = [.afut i, .afut j]) :
    unregisterTask P (.afut j) w = ({ w with sched := [.afut i], lay := w.lay + 1 }, .ok ()) := by
  rw [unregisterTask_run]
  simp only [weakrefable, Bool.not_true, Bool.false_eq_true, ite_false, hs]
  rw [show phash w hashFuel (.afut j) = .ok (w.hb (.afut j)) from rfl]
  dsimp only
  obtain ⟨r, hr, hn, hp⟩ := probe_afut_mem .sched false (weakCmp P) j (fun b w => weakCmp_afut P j b w) w
    [.afut i, .afut j] (by simp)
  rw [hr]
  cases r with
  | none => exact absurd (hn.mp rfl) (by simp)
  | some p =>
    have h1 := hp p rfl
    have : p.1 = 1 := by
      rcases p with ⟨_ | _ | n, x⟩
      · simp at h1; exact absurd h1 hij
      · rfl
      · simp at h1
    simp [bindR, hs, this]

/-! ## `_register_task`, `_unregister_task` (the `WeakSet`) -/

/-- **`_register_task(task)`** (`tasks.py:1083-1085`: `_scheduled_tasks.add(task)`, i.e.
`self.data.add(ref(item, self._remove))`, `Lib/_weakrefset.py:45-46`) and **`_unregister_task(task)`**
(`tasks.py:1118-1120`: `self.data.discard(ref(item))`, `_weakrefset.py:67-68`). For every `Ops`,
world and object: `ref(item)` raises `TypeError("cannot create weak reference to '<type>'
object")` for a type without weak references; hashing the reference hashes the referent, a hash
`TypeError` becoming `TypeError("cannot use 'weakref.ReferenceType' as a set element
(<message>)")`; then the stored references with an equal hash are compared in the world's probe
sequence (`cands`, which may visit a reference more than once, comparing it again each time) by
`weakref_richcompare`, which compares the referents with `PyObject_RichCompare` and **no**
identity shortcut (`weakCmp`, `CmpSpec`): `add` inserts when none is equal, `discard` removes the
first equal one. Each exception propagates.

For every `Ops` and world (every hash and probe sequence), checked on 3.15.2: after
`frozenset({1})`, adding `frozenset({True})` keeps one member and discarding it removes
`frozenset({1})` (`==` by value); adding a task again changes nothing; adding or discarding again
a `K` calls `K.__eq__(K)` once per visit of its reference (`visits`) until a true result: if every
call returns `False`, `add` stores a second reference and `discard` keeps the first, after as many
calls as visits; if the first returns `False` and the second `True` and the reference is visited
twice (ten keys of hash 0 and an eleventh lookup do this), `add` changes nothing and `discard`
removes it; if the first call raises, `add` and `discard` raise it; discarding one of two tasks
keeps the other; an `int` raises `TypeError("cannot create weak reference to 'int' object")`, a
`set` `TypeError("cannot use 'weakref.ReferenceType' as a set element (unhashable type:
'set')")`. -/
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
  (∀ (P : Ops) (w : CW) (f : CW → CW) (k : Nat) (h : Int), w.sched = [.ukey k] → w.uh k = .ok h →
    (∀ w', P.meth (.ukey k) .eq [.ukey k] w' = (f w', .ok (.bool false))) →
    registerTask P (.ukey k) w =
      (let w1 := iterW f (visits w .sched (userHash h) (.ukey k) 0) w
       ({ w1 with sched := w1.sched ++ [.ukey k], lay := w1.lay + 1 }, .ok ()))) ∧
  (∀ (P : Ops) (w w1 w2 : CW) (k : Nat) (h : Int), w.sched = [.ukey k] → w.uh k = .ok h →
    2 ≤ visits w .sched (userHash h) (.ukey k) 0 →
    P.meth (.ukey k) .eq [.ukey k] w = (w1, .ok (.bool false)) →
    P.meth (.ukey k) .eq [.ukey k] w1 = (w2, .ok (.bool true)) →
    registerTask P (.ukey k) w = (w2, .ok ())) ∧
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
          | some p => ({ w1 with sched := w1.sched.eraseIdx p.1, lay := w1.lay + 1 }, .ok ())
          | none => (w1, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (a b : Nat), w.sets a = [.int 1] → w.sets b = [.bool true] →
    w.sched = [.fset a] → unregisterTask P (.fset b) w = ({ w with sched := [], lay := w.lay + 1 }, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (i j : Nat), i ≠ j → w.sched = [.afut i, .afut j] →
    unregisterTask P (.afut j) w = ({ w with sched := [.afut i], lay := w.lay + 1 }, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (f : CW → CW) (k : Nat) (h : Int), w.sched = [.ukey k] → w.uh k = .ok h →
    (∀ w', P.meth (.ukey k) .eq [.ukey k] w' = (f w', .ok (.bool false))) →
    unregisterTask P (.ukey k) w = (iterW f (visits w .sched (userHash h) (.ukey k) 0) w, .ok ())) ∧
  (∀ (P : Ops) (w w1 w2 : CW) (k : Nat) (h : Int), w.sched = [.ukey k] → w.uh k = .ok h →
    2 ≤ visits w .sched (userHash h) (.ukey k) 0 →
    P.meth (.ukey k) .eq [.ukey k] w = (w1, .ok (.bool false)) →
    P.meth (.ukey k) .eq [.ukey k] w1 = (w2, .ok (.bool true)) →
    unregisterTask P (.ukey k) w = ({ w2 with sched := w2.sched.eraseIdx 0, lay := w2.lay + 1 }, .ok ())) ∧
  (∀ (P : Ops) (w w1 : CW) (k : Nat) (h : Int) (e : V), w.sched = [.ukey k] → w.uh k = .ok h →
    P.meth (.ukey k) .eq [.ukey k] w = (w1, .error e) → unregisterTask P (.ukey k) w = (w1, .error e))


theorem registerTaskT_proven : RegisterTaskT :=
  ⟨registerTask_run, fun _ _ _ _ => rfl, cmpSpec_proven, rt_fset, rt_afut, rt_kfalse, rt_kft, rt_kraise,
    rt_int, rt_set⟩

theorem unregisterTaskT_proven : UnregisterTaskT :=
  ⟨unregisterTask_run, ut_fset, ut_two, ut_kfalse, ut_kft, ut_kraise⟩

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
        | some p => ({ w2 with eager := w2.eager.eraseIdx p.1, lay := w2.lay + 1 }, .ok ())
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

theorem fset_ne (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true]) : a ≠ b :=
  fun e => by subst e; simp [ha] at hb

theorem re_fset (P : Ops) (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true])
    (he : w.eager = [.fset a]) : registerEager P (.fset b) w = (w, .ok ()) := by
  rw [registerEager_run, setAddSpec_proven', phash_fsetT w b hb]
  dsimp only
  rw [he, probe_single_pure w .eager id _ (.fset a) true (cmpBool P cmpFuel) (.fset b) true (phash_fset1 w a ha)
    (by simpa using fset_ne w a b ha hb) (cmpBool_fset P w a b ha hb).1]
  rfl

theorem re_intT (P : Ops) (w : CW) (he : w.eager = [.int 1]) : registerEager P (.bool true) w = (w, .ok ()) := by
  rw [registerEager_run, setAddSpec_proven']
  simp only [hashFuel_succ, phash_bool, ite_true, he]
  rw [probe_single_pure w .eager id 1 (.int 1) true (cmpBool P cmpFuel) (.bool true) true
    (by simp [hashFuel_succ, hashInt_one]) (by simp) (by rw [show cmpFuel = 63 + 1 from rfl]; exact cb_int_bool P 63 w)]
  rfl

theorem re_kid (P : Ops) (w : CW) (k : Nat) (h : Int) (he : w.eager = [.ukey k]) (hk : w.uh k = .ok h) :
    registerEager P (.ukey k) w = (w, .ok ()) := by
  rw [registerEager_run, setAddSpec_proven', phash_ukeyF w k h hk]
  dsimp only
  rw [he, probe_single_id' w .eager id _ (.ukey k) (cmpBool P cmpFuel) (.ukey k) rfl (phash_ukeyF w k h hk)]
  rfl

theorem phash_int5 (w : CW) : phash w hashFuel (.int 5) = .ok 5 := by simp [hashFuel_succ, hashInt_five]

/-- `set.add(K)` (hash 5) on a set holding `5`: `K.__eq__(5)` (reflected) once per visit of `5`
until a true result; `K` is new when none is. -/
theorem setAdd_kvis (P : Ops) (w : CW) (t : Tbl) (k : Nat) (hk : w.uh k = .ok 5) :
    setAdd P t [.int 5] (.ukey k) w =
      bindR (eqVisits (kVisit P k (.int 5)) (visits w t 5 (.int 5) 0) w) fun b w1 =>
        (w1, .ok (if b then none else some [.int 5, .ukey k])) := by
  rw [setAddSpec_proven', phash_ukeyF w k 5 hk, userHash_five]
  dsimp only
  rw [probe_single w t id 5 (.int 5) true (cmpBool P cmpFuel) (.ukey k) (phash_int5 w) (by simp)]
  have : cmpBool P cmpFuel (id (V.int 5)) (.ukey k) = kVisit P k (.int 5) := funext (cmpBool_int_k P k 5)
  rw [this]
  simp only [id]
  rcases eqVisits (kVisit P k (.int 5)) (visits w t 5 (.int 5) 0) w with ⟨w1, e | b⟩
  · rfl
  · cases b <;> rfl

/-- Checked on 3.15.2: when the probe sequence visits `5` twice and `K.__eq__(5)` returns `False`
and then `True`, `set.add(K)` finds `5` on the second visit and adds nothing. -/
theorem setAdd_kft (P : Ops) (w w1 w2 : CW) (t : Tbl) (k : Nat) (hk : w.uh k = .ok 5)
    (hv : 2 ≤ visits w t 5 (.int 5) 0)
    (h1 : P.meth (.ukey k) .eq [.int 5] w = (w1, .ok (.bool false)))
    (h2 : P.meth (.ukey k) .eq [.int 5] w1 = (w2, .ok (.bool true))) :
    setAdd P t [.int 5] (.ukey k) w = (w2, .ok none) := by
  rw [setAdd_kvis P w t k hk, eqVisits_ft _ w w1 w2 _ hv (kVisit_false P k _ w w1 h1) (kVisit_true P k _ w1 w2 h2)]
  rfl

theorem kVisit_raise (P : Ops) (k : Nat) (o : V) (w w1 : CW) (e : V)
    (h : P.meth (.ukey k) .eq [o] w = (w1, .error e)) : kVisit P k o w = (w1, .error e) := by
  simp [kVisit, h, bindR]

theorem re_kraise (P : Ops) (w w1 : CW) (k : Nat) (e : V) (he : w.eager = [.int 5]) (hk : w.uh k = .ok 5)
    (hm : P.meth (.ukey k) .eq [.int 5] w = (w1, .error e)) : registerEager P (.ukey k) w = (w1, .error e) := by
  rw [registerEager_run, he, setAdd_kvis P w .eager k hk,
    eqVisits_raise _ w w1 e _ (visits_pos ..) (kVisit_raise P k _ w w1 e hm)]
  rfl

theorem re_kft (P : Ops) (w w1 w2 : CW) (k : Nat) (he : w.eager = [.int 5]) (hk : w.uh k = .ok 5)
    (hv : 2 ≤ visits w .eager 5 (.int 5) 0)
    (h1 : P.meth (.ukey k) .eq [.int 5] w = (w1, .ok (.bool false)))
    (h2 : P.meth (.ukey k) .eq [.int 5] w1 = (w2, .ok (.bool true))) :
    registerEager P (.ukey k) w = (w2, .ok ()) := by
  rw [registerEager_run, he, setAdd_kft P w w1 w2 .eager k hk hv h1 h2]
  rfl

theorem kVisit_false' (P : Ops) (k : Nat) (o : V) (f : CW → CW)
    (hm : ∀ w', P.meth (.ukey k) .eq [o] w' = (f w', .ok (.bool false))) :
    ∀ w', kVisit P k o w' = (f w', .ok false) := fun w' => kVisit_false P k o w' (f w') (hm w')

theorem re_kfalse (P : Ops) (w : CW) (f : CW → CW) (k : Nat) (he : w.eager = [.int 5]) (hk : w.uh k = .ok 5)
    (hm : ∀ w', P.meth (.ukey k) .eq [.int 5] w' = (f w', .ok (.bool false))) :
    registerEager P (.ukey k) w =
      (let w1 := iterW f (visits w .eager 5 (.int 5) 0) w
       ({ w1 with eager := [.int 5, .ukey k], lay := w1.lay + 1 }, .ok ())) := by
  rw [registerEager_run, he, setAdd_kvis P w .eager k hk, eqVisits_false _ f (kVisit_false' P k _ f hm)]
  rfl

theorem re_set (P : Ops) (w : CW) (s : Nat) : registerEager P (.set s) w =
    raisedNew w .typeE [.str "cannot use 'set' as a set element (unhashable type: 'set')"] := by
  rw [registerEager_run, setAddSpec_proven']
  simp [hashFuel_succ, hashErr, qualTypeName, typeModule, typeName, bindR_raisedNew]

theorem ue_set (P : Ops) (w : CW) (a s : Nat) (ha : w.sets a = [.int 1]) (hs : w.sets s = [.bool true])
    (he : w.eager = [.fset a]) : unregisterEager P (.set s) w = ({ w with eager := [], lay := w.lay + 1 }, .ok ()) := by
  rw [unregisterEager_run]
  simp only [hs, setContentsHash_T, bindR_ok, he]
  rw [probe_single_pure w .eager id _ (.fset a) true (cmpBool P cmpFuel) (.set s) true
    (by exact phash_fset1 w a ha) (by simp) (cmpBool_fset P w a s ha hs).2]
  simp [bindR, he]

theorem ue_fset (P : Ops) (w : CW) (a b : Nat) (ha : w.sets a = [.int 1]) (hb : w.sets b = [.bool true])
    (he : w.eager = [.fset a]) : unregisterEager P (.fset b) w = ({ w with eager := [], lay := w.lay + 1 }, .ok ()) := by
  rw [unregisterEager_run]
  simp only [keyHash_run, phash_fsetT w b hb, bindR_ok, he]
  rw [probe_single_pure w .eager id _ (.fset a) true (cmpBool P cmpFuel) (.fset b) true (phash_fset1 w a ha)
    (by simpa using fset_ne w a b ha hb) (cmpBool_fset P w a b ha hb).1]
  simp [bindR, he]

theorem ue_kid (P : Ops) (w : CW) (k : Nat) (h : Int) (he : w.eager = [.ukey k]) (hk : w.uh k = .ok h) :
    unregisterEager P (.ukey k) w = ({ w with eager := [], lay := w.lay + 1 }, .ok ()) := by
  rw [unregisterEager_run]
  simp only [keyHash_run, phash_ukeyF w k h hk, bindR_ok, he]
  rw [probe_single_id' w .eager id _ (.ukey k) (cmpBool P cmpFuel) (.ukey k) rfl (phash_ukeyF w k h hk)]
  simp [bindR, he]

theorem unregisterEager_kvis (P : Ops) (w : CW) (k : Nat) (he : w.eager = [.int 5]) (hk : w.uh k = .ok 5) :
    unregisterEager P (.ukey k) w =
      bindR (eqVisits (kVisit P k (.int 5)) (visits w .eager 5 (.int 5) 0) w) fun b w1 =>
        if b then ({ w1 with eager := w1.eager.eraseIdx 0, lay := w1.lay + 1 }, .ok ()) else (w1, .ok ()) := by
  rw [unregisterEager_run]
  simp only [keyHash_run, phash_ukeyF w k 5 hk, userHash_five, bindR_ok, he]
  rw [probe_single w .eager id 5 (.int 5) true (cmpBool P cmpFuel) (.ukey k) (phash_int5 w) (by simp)]
  have : cmpBool P cmpFuel (id (V.int 5)) (.ukey k) = kVisit P k (.int 5) := funext (cmpBool_int_k P k 5)
  rw [this]
  simp only [id]
  rcases eqVisits (kVisit P k (.int 5)) (visits w .eager 5 (.int 5) 0) w with ⟨w1, e | b⟩
  · rfl
  · cases b <;> rfl

theorem ue_kraise (P : Ops) (w w1 : CW) (k : Nat) (e : V) (he : w.eager = [.int 5]) (hk : w.uh k = .ok 5)
    (hm : P.meth (.ukey k) .eq [.int 5] w = (w1, .error e)) : unregisterEager P (.ukey k) w = (w1, .error e) := by
  rw [unregisterEager_kvis P w k he hk, eqVisits_raise _ w w1 e _ (visits_pos ..) (kVisit_raise P k _ w w1 e hm)]
  rfl

theorem ue_kft (P : Ops) (w w1 w2 : CW) (k : Nat) (he : w.eager = [.int 5]) (hk : w.uh k = .ok 5)
    (hv : 2 ≤ visits w .eager 5 (.int 5) 0)
    (h1 : P.meth (.ukey k) .eq [.int 5] w = (w1, .ok (.bool false)))
    (h2 : P.meth (.ukey k) .eq [.int 5] w1 = (w2, .ok (.bool true))) :
    unregisterEager P (.ukey k) w = ({ w2 with eager := w2.eager.eraseIdx 0, lay := w2.lay + 1 }, .ok ()) := by
  rw [unregisterEager_kvis P w k he hk, eqVisits_ft _ w w1 w2 _ hv (kVisit_false P k _ w w1 h1)
    (kVisit_true P k _ w1 w2 h2)]
  rfl

theorem ue_kfalse (P : Ops) (w : CW) (f : CW → CW) (k : Nat) (he : w.eager = [.int 5]) (hk : w.uh k = .ok 5)
    (hm : ∀ w', P.meth (.ukey k) .eq [.int 5] w' = (f w', .ok (.bool false))) :
    unregisterEager P (.ukey k) w = (iterW f (visits w .eager 5 (.int 5) 0) w, .ok ()) := by
  rw [unregisterEager_kvis P w k he hk, eqVisits_false _ f (kVisit_false' P k _ f hm)]
  rfl


/-! ## `_register_eager_task`, `_unregister_eager_task` (a `set`) -/

/-- `set.add(o)` on a table (`set_add_key`, `Objects/setobject.c:601-609`; `set_add_entry`,
`:253-344`), for every `Ops`, world, table and members: hash (`TypeError("cannot use '<type>' as a
set element (<message>)")` on a hash `TypeError`), then the members with an equal hash in the
world's probe sequence (`cands`, which may visit a member more than once, comparing it again each
time), each by identity and then `PyObject_RichCompareBool(member, o)`; the new members when none
is equal. -/
def SetAddSpec : Prop :=
  ∀ (P : Ops) (w : CW) (t : Tbl) (xs : List V) (o : V),
    setAdd P t xs o w = match phash w hashFuel o with
      | .error e => hashErr "set element" (qualTypeName w o) e w
      | .ok h => bindR (probe id true (cmpBool P cmpFuel) o (cands w t id h xs) w) fun r w1 =>
        (w1, .ok (match r with
          | some _ => none
          | none => some (xs ++ [o])))

/-- `set.add(K)` (hash 5) on a set holding `5`, for every `Ops`, world and table: when the probe
sequence visits `5` twice and `K.__eq__(5)` returns `False` and then `True`, nothing is added. -/
def SetAddRevisit : Prop :=
  ∀ (P : Ops) (w w1 w2 : CW) (t : Tbl) (k : Nat), w.uh k = .ok 5 → 2 ≤ visits w t 5 (.int 5) 0 →
    P.meth (.ukey k) .eq [.int 5] w = (w1, .ok (.bool false)) →
    P.meth (.ukey k) .eq [.int 5] w1 = (w2, .ok (.bool true)) →
    setAdd P t [.int 5] (.ukey k) w = (w2, .ok none)

/-- **`_register_eager_task(task)`** (`tasks.py:1088-1090`, `_eager_tasks.add(task)`,
`SetAddSpec`) and **`_unregister_eager_task(task)`** (`tasks.py:1123-1125`,
`_eager_tasks.discard(task)`, `set_discard_impl`, `Objects/setobject.c:2680-2700`): a `set`
argument, whose hash fails with `TypeError` before any lookup, is looked up itself with the hash
of the equal `frozenset` (`:2689-2697`); otherwise as `add`; the first equal member is removed.

For every `Ops` and world (every hash and probe sequence), checked on 3.15.2: adding
`frozenset({True})` or `True` to a set holding `frozenset({1})` or `1` changes nothing; adding a
`K` already present changes nothing and does not call `K.__eq__` (identity first; unlike the
`WeakSet`); with `5` present, adding or discarding `K` (hash 5) calls `K.__eq__(5)` once per visit
of `5` (`visits`) until a true result: if the first call raises, its exception propagates; if
every call returns `False`, `add` adds `K` and `discard` keeps `5`, after as many calls as visits;
if the first returns `False` and the second `True` and `5` is visited twice, `add` adds nothing
and `discard` removes `5`; discarding `{True}` or `frozenset({True})` removes `frozenset({1})`;
discarding a present `K` removes it without calling `K.__eq__`; adding a `set` raises
`TypeError("cannot use 'set' as a set element (unhashable type: 'set')")`. -/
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
  (∀ (P : Ops) (w : CW) (f : CW → CW) (k : Nat), w.eager = [.int 5] → w.uh k = .ok 5 →
    (∀ w', P.meth (.ukey k) .eq [.int 5] w' = (f w', .ok (.bool false))) →
    registerEager P (.ukey k) w =
      (let w1 := iterW f (visits w .eager 5 (.int 5) 0) w
       ({ w1 with eager := [.int 5, .ukey k], lay := w1.lay + 1 }, .ok ()))) ∧
  (∀ (P : Ops) (w w1 w2 : CW) (k : Nat), w.eager = [.int 5] → w.uh k = .ok 5 →
    2 ≤ visits w .eager 5 (.int 5) 0 →
    P.meth (.ukey k) .eq [.int 5] w = (w1, .ok (.bool false)) →
    P.meth (.ukey k) .eq [.int 5] w1 = (w2, .ok (.bool true)) →
    registerEager P (.ukey k) w = (w2, .ok ())) ∧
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
        | some p => ({ w2 with eager := w2.eager.eraseIdx p.1, lay := w2.lay + 1 }, .ok ())
        | none => (w2, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (a s : Nat), w.sets a = [.int 1] → w.sets s = [.bool true] →
    w.eager = [.fset a] → unregisterEager P (.set s) w = ({ w with eager := [], lay := w.lay + 1 }, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (a b : Nat), w.sets a = [.int 1] → w.sets b = [.bool true] →
    w.eager = [.fset a] → unregisterEager P (.fset b) w = ({ w with eager := [], lay := w.lay + 1 }, .ok ())) ∧
  (∀ (P : Ops) (w : CW) (k : Nat) (h : Int), w.eager = [.ukey k] → w.uh k = .ok h →
    unregisterEager P (.ukey k) w = ({ w with eager := [], lay := w.lay + 1 }, .ok ())) ∧
  (∀ (P : Ops) (w w1 : CW) (k : Nat) (e : V), w.eager = [.int 5] → w.uh k = .ok 5 →
    P.meth (.ukey k) .eq [.int 5] w = (w1, .error e) → unregisterEager P (.ukey k) w = (w1, .error e)) ∧
  (∀ (P : Ops) (w : CW) (f : CW → CW) (k : Nat), w.eager = [.int 5] → w.uh k = .ok 5 →
    (∀ w', P.meth (.ukey k) .eq [.int 5] w' = (f w', .ok (.bool false))) →
    unregisterEager P (.ukey k) w = (iterW f (visits w .eager 5 (.int 5) 0) w, .ok ())) ∧
  (∀ (P : Ops) (w w1 w2 : CW) (k : Nat), w.eager = [.int 5] → w.uh k = .ok 5 →
    2 ≤ visits w .eager 5 (.int 5) 0 →
    P.meth (.ukey k) .eq [.int 5] w = (w1, .ok (.bool false)) →
    P.meth (.ukey k) .eq [.int 5] w1 = (w2, .ok (.bool true)) →
    unregisterEager P (.ukey k) w = ({ w2 with eager := w2.eager.eraseIdx 0, lay := w2.lay + 1 }, .ok ()))

theorem setAddSpec_proven : SetAddSpec := setAddSpec_proven'

theorem setAddRevisit_proven : SetAddRevisit := setAdd_kft

theorem registerEagerT_proven : RegisterEagerT :=
  ⟨registerEager_run, setAddSpec_proven, cmpSpec_proven, re_fset, re_intT, re_kid, re_kraise, re_kfalse,
    re_kft, re_set⟩

theorem unregisterEagerT_proven : UnregisterEagerT :=
  ⟨unregisterEager_run, ue_set, ue_fset, ue_kid, ue_kraise, ue_kfalse, ue_kft⟩

/-! ## Futures and tasks as keys: no user code runs -/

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
  simp [hashFuel_succ, he, probe_nil, bindR]

theorem unregisterEager_one (P : Ops) (w : CW) (i : Nat) (he : w.eager = [.afut i]) :
    unregisterEager P (.afut i) w = ({ w with eager := [], lay := w.lay + 1 }, .ok ()) := by
  rw [unregisterEager_run]
  simp only [keyHash_run, phash_afutF, bindR_ok, he]
  rw [probe_single_id' w .eager id _ (.afut i) (cmpBool P cmpFuel) (.afut i) rfl (phash_afutF w i)]
  simp [bindR, he]

theorem registerTask_nil (P : Ops) (w : CW) (i : Nat) (hs : w.sched = []) :
    registerTask P (.afut i) w = ({ w with sched := [.afut i], lay := w.lay + 1 }, .ok ()) := by
  rw [registerTask_run]
  simp [weakrefable, hashFuel_succ, hs, probe_nil, bindR]

/-! ## `_current_tasks` keyed by loops (identity-hashed; no user code runs) -/

theorem curGet_nil (P : Ops) (w : CW) (l : Nat) (hc : w.cur = []) : curGet P (.loop l) w = (w, .ok .none) := by
  rw [curGetSpec_proven]; simp [hashFuel_succ, hc, probe_nil, bindR]

theorem curGet_one (P : Ops) (w : CW) (l : Nat) (t : V) (hc : w.cur = [(.loop l, t)]) :
    curGet P (.loop l) w = (w, .ok t) := by
  have hh : phash w hashFuel (.loop l) = .ok (w.hb (.loop l)) := rfl
  rw [curGet_single P w _ _ _ _ true hc hh hh (fun h => absurd rfl h)]
  simp

theorem probe_cur_one (P : Ops) (w : CW) (l : Nat) (t : V) :
    probe Prod.fst true (cmpBool P cmpFuel) (.loop l) (cands w .cur Prod.fst (w.hb (.loop l)) [(.loop l, t)]) w =
      (w, .ok (some (0, (.loop l, t)))) :=
  probe_single_id w .cur Prod.fst _ (V.loop l, t) (cmpBool P cmpFuel) rfl

theorem curSet_nil (P : Ops) (w : CW) (l : Nat) (v : V) (hc : w.cur = []) :
    curSet P (.loop l) v w = ({ w with cur := [(.loop l, v)], lay := w.lay + 1 }, .ok ()) := by
  simp [curSet, run_bind, keyHash_run, hashFuel_succ, hc, probe_nil, bindR]

theorem curSet_one (P : Ops) (w : CW) (l : Nat) (t v : V) (hc : w.cur = [(.loop l, t)]) :
    curSet P (.loop l) v w = ({ w with cur := [(.loop l, v)] }, .ok ()) := by
  simp only [curSet, run_bind, keyHash_run, getW_run, bindR_ok, phash_loopF, hc, probe_cur_one]
  simp [modW, hc]

theorem curDel_nil (P : Ops) (w : CW) (l : Nat) (hc : w.cur = []) :
    curDel P (.loop l) w = raisedNew w .keyE [.loop l] := by
  simp [curDel, run_bind, keyHash_run, hashFuel_succ, hc, probe_nil, bindR, newExc, raisedNew, raise,
    CW.withExc]

theorem curDel_one (P : Ops) (w : CW) (l : Nat) (t : V) (hc : w.cur = [(.loop l, t)]) :
    curDel P (.loop l) w = ({ w with cur := [], lay := w.lay + 1 }, .ok ()) := by
  simp only [curDel, run_bind, keyHash_run, getW_run, bindR_ok, phash_loopF, hc, probe_cur_one]
  simp [modW, hc]

end PyLean.AsyncioFut.H
