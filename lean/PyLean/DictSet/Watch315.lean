import PyLean.DictSet.Common

/-!
The dict watcher API (CPython 3.15.2, `Objects/dictobject.c:8150-8279`): `validate_watcher_id`,
`PyDict_Watch`, `PyDict_Unwatch`, `PyDict_AddWatcher`, `PyDict_ClearWatcher`, `dict_event_name` and
`_PyDict_SendEvent`. They are C API, reached from Python through `_testcapi.watch_dict`,
`unwatch_dict`, `add_dict_watcher`, `clear_dict_watcher`, and through every watched dict's mutation.

Scope: the GIL build. The `FT_MUTEX_LOCK_FLAGS`/`FT_ATOMIC_*` of the free-threaded build are plain
loads and stores here. The table `interp->dict_state.watchers` is a function from slot to callback
(`WTable`); a dict's `_ma_watcher_tag` is a `uint64_t`, a `Nat`.
-/

namespace PyLean.DictSet

open PyLean

/-- `DICT_MAX_WATCHERS` (`Include/internal/pycore_dict_state.h:11`). -/
def DICT_MAX_WATCHERS : Nat := 8
/-- `FIRST_AVAILABLE_WATCHER` (`Include/internal/pycore_dict.h:300`): ids 0 to 2 are reserved for
CPython (`BUILTINS_WATCHER_ID`, `GLOBALS_WATCHER_ID`, `MODULE_WATCHER_ID`). -/
def FIRST_AVAILABLE_WATCHER : Nat := 3

/-- `interp->dict_state.watchers`: slot `i` holds a callback or `NULL`. -/
abbrev WTable (C : Type) := Nat → Option C

/-- `watchers[i] = c`. -/
def WTable.set {C : Type} (w : WTable C) (i : Nat) (c : Option C) : WTable C :=
  fun j => if j = i then c else w j

/-- `UINT64_MAX`, for `~(1ULL << watcher_id)`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

section
variable {C : Type}

/-- `validate_watcher_id` (:8150-8163): the range test, then the slot test. -/
def validateWatcherId (w : WTable C) (watcherId : Int) : Py Unit :=
  if watcherId < 0 ∨ watcherId ≥ (DICT_MAX_WATCHERS : Int) then
    .error (.valueError s!"Invalid dict watcher ID {watcherId}")
  else
    match w watcherId.toNat with
    | none => .error (.valueError s!"No dict watcher set for ID {watcherId}")
    | some _ => .ok ()

/-- `PyDict_Watch` (:8169-8183). `isDict` is `PyDict_Check(dict)` (subclasses pass, a frozendict
does not); `tag` is the dict's `_ma_watcher_tag`, the result the new one. -/
def pyDictWatch (w : WTable C) (isDict : Bool) (watcherId : Int) (tag : Nat) : Py Nat :=
  if !isDict then .error (.valueError "Cannot watch non-dictionary") else
  match validateWatcherId w watcherId with
  | .error e => .error e
  | .ok () => .ok (tag ||| (1 <<< watcherId.toNat))

/-- `PyDict_Unwatch` (:8185-8199): the same checks, with the message of `PyDict_Watch`. -/
def pyDictUnwatch (w : WTable C) (isDict : Bool) (watcherId : Int) (tag : Nat) : Py Nat :=
  if !isDict then .error (.valueError "Cannot watch non-dictionary") else
  match validateWatcherId w watcherId with
  | .error e => .error e
  | .ok () => .ok (tag &&& (U64_MAX ^^^ (1 <<< watcherId.toNat)))

/-- The loop of `PyDict_AddWatcher` (:8210-8216), `for (int i = FIRST_AVAILABLE_WATCHER;
i < DICT_MAX_WATCHERS; i++)`; past the loop, `RuntimeError` (:8217). The fuel is never short. -/
def addWatcherLoop (cb : C) : Nat → Nat → M (WTable C) Nat
  | 0, _ => M.unreachable
  | fuel + 1, i => fun w =>
    if i < DICT_MAX_WATCHERS then
      match w i with
      | none => (.ok i, w.set i (some cb))
      | some _ => addWatcherLoop cb fuel (i + 1) w
    else (.error (runtimeError "no more dict watcher IDs available"), w)

/-- `PyDict_AddWatcher` (:8202-8221). -/
def pyDictAddWatcher (cb : C) : M (WTable C) Nat :=
  addWatcherLoop cb DICT_MAX_WATCHERS FIRST_AVAILABLE_WATCHER

/-- `PyDict_ClearWatcher` (:8223-8238): validate, then empty the slot. The dicts that carry the bit
keep it. -/
def pyDictClearWatcher (watcherId : Int) : M (WTable C) Unit := fun w =>
  match validateWatcherId w watcherId with
  | .error e => (.error e, w)
  | .ok () => (.ok (), w.set watcherId.toNat none)

end

/-- `PyDict_WatchEvent` (`Include/cpython/dictobject.h:80-92`). -/
inductive DictEvent where
  | added | modified | deleted | cloned | cleared | deallocated
  deriving DecidableEq, Repr, Inhabited

/-- `dict_event_name` (:8240-8250). -/
def dictEventName : DictEvent → String
  | .added => "PyDict_EVENT_ADDED"
  | .modified => "PyDict_EVENT_MODIFIED"
  | .deleted => "PyDict_EVENT_DELETED"
  | .cloned => "PyDict_EVENT_CLONED"
  | .cleared => "PyDict_EVENT_CLEARED"
  | .deallocated => "PyDict_EVENT_DEALLOCATED"

/-- The message of `PyErr_FormatUnraisable` at :8269-8271; `%p` stands for the dict's address. -/
def sendEventMsg (ev : DictEvent) : String :=
  s!"Exception ignored in {dictEventName ev} watcher callback for <dict at %p>"

section
variable {σ C : Type}

/-- The loop of `_PyDict_SendEvent` (:8260-8277). `W s` is `interp->dict_state.watchers` as world
`s` has it, read afresh at each turn (:8262-8263); `call cb` is `cb(event, mp, key, value)`, code
that may change the world, the watcher table and the dict included, and may fail (`< 0`), which
`report` hands to `PyErr_FormatUnraisable` (it runs `sys.unraisablehook`, whose own failure is
printed, not raised). `bits` is `int watcher_bits`, which the caller masks with `DICT_WATCHER_MASK`,
so it is not negative: `& 1` is `% 2` and `>>= 1` is `/ 2`. -/
def sendEventLoop (W : σ → WTable C) (call : C → M σ Unit) (report : String → PyExc → σ → σ)
    (msg : String) : Nat → Nat → Nat → σ → σ
  | 0, _, _, s => s
  | fuel + 1, i, bits, s =>
    if i < DICT_MAX_WATCHERS then
      let s' :=
        if bits % 2 = 1 then
          match W s i with
          | none => s
          | some cb =>
            match call cb s with
            | (.ok (), s1) => s1
            | (.error e, s1) => report msg e s1
        else s
      sendEventLoop W call report msg fuel (i + 1) (bits / 2) s'
    else s

/-- `_PyDict_SendEvent` (:8252-8279). `call cb ev` runs callback `cb` on event `ev`. -/
def pyDictSendEvent (W : σ → WTable C) (call : C → DictEvent → M σ Unit)
    (report : String → PyExc → σ → σ) (bits : Nat) (ev : DictEvent) : σ → σ :=
  sendEventLoop W (fun cb => call cb ev) report (sendEventMsg ev) (DICT_MAX_WATCHERS + 1) 0 bits

/-- What one watcher slot does to the world: nothing unless bit `i` of `bits` is set and slot `i`
holds a callback now; then the callback runs, and its failure goes to the unraisable hook. -/
def sendEventSlot (W : σ → WTable C) (call : C → M σ Unit) (report : String → PyExc → σ → σ)
    (msg : String) (bits : Nat) (s : σ) (i : Nat) : σ :=
  if bits.testBit i then
    match W s i with
    | none => s
    | some cb =>
      match call cb s with
      | (.ok (), s1) => s1
      | (.error e, s1) => report msg e s1
  else s

end

/-! ### Theorems -/

/-- `validate_watcher_id`, `PyDict_Watch` and `PyDict_Unwatch`, for every table, id and tag:
`PyDict_Check` comes first, whatever the id; then an id outside `0..7` is "Invalid dict watcher ID",
then an empty slot "No dict watcher set for ID", each with the id printed by `%d`; otherwise watch
sets bit `id` of the tag and nothing else, and unwatch clears bit `id` of its low 64 bits and keeps
the others. Source: `Doc/c-api/dict.rst` (`PyDict_Watch`: "Mark dictionary dict as watched";
`PyDict_Unwatch`: "Mark dictionary dict as no longer watched"; both "Return 0 on success or -1 on
error"). -/
def WatchUnwatchSpec : Prop :=
  ∀ (C : Type) (w : WTable C) (watcherId : Int) (tag : Nat),
    (pyDictWatch w false watcherId tag = .error (.valueError "Cannot watch non-dictionary") ∧
      pyDictUnwatch w false watcherId tag = .error (.valueError "Cannot watch non-dictionary")) ∧
    ((watcherId < 0 ∨ watcherId ≥ 8) →
      pyDictWatch w true watcherId tag = .error (.valueError s!"Invalid dict watcher ID {watcherId}") ∧
      pyDictUnwatch w true watcherId tag =
        .error (.valueError s!"Invalid dict watcher ID {watcherId}")) ∧
    (0 ≤ watcherId → watcherId < 8 → w watcherId.toNat = none →
      pyDictWatch w true watcherId tag =
        .error (.valueError s!"No dict watcher set for ID {watcherId}") ∧
      pyDictUnwatch w true watcherId tag =
        .error (.valueError s!"No dict watcher set for ID {watcherId}")) ∧
    (0 ≤ watcherId → watcherId < 8 → w watcherId.toNat ≠ none →
      ∃ t1 t2, pyDictWatch w true watcherId tag = .ok t1 ∧ pyDictUnwatch w true watcherId tag = .ok t2 ∧
        ∀ j, t1.testBit j = (tag.testBit j || decide (j = watcherId.toNat)) ∧
          t2.testBit j = (tag.testBit j && (decide (j < 64) && !decide (j = watcherId.toNat))))

theorem watchUnwatchSpec_proven : WatchUnwatchSpec := by
  intro C w watcherId tag
  refine ⟨⟨rfl, rfl⟩, fun h => ?_, fun h0 h8 hn => ?_, fun h0 h8 hs => ?_⟩
  · have hv : validateWatcherId w watcherId =
        .error (.valueError s!"Invalid dict watcher ID {watcherId}") := by
      simp [validateWatcherId, DICT_MAX_WATCHERS]; omega
    simp [pyDictWatch, pyDictUnwatch, hv]
  · have hv : validateWatcherId w watcherId =
        .error (.valueError s!"No dict watcher set for ID {watcherId}") := by
      have : ¬ (watcherId < 0 ∨ watcherId ≥ (DICT_MAX_WATCHERS : Int)) := by
        simp [DICT_MAX_WATCHERS]; omega
      simp only [validateWatcherId]; rw [ite_eq_right_of_eq_false _ _ (eq_false this), hn]
    simp [pyDictWatch, pyDictUnwatch, hv]
  · have hv : validateWatcherId w watcherId = .ok () := by
      have : ¬ (watcherId < 0 ∨ watcherId ≥ (DICT_MAX_WATCHERS : Int)) := by
        simp [DICT_MAX_WATCHERS]; omega
      simp only [validateWatcherId]; rw [ite_eq_right_of_eq_false _ _ (eq_false this)]
      cases hw : w watcherId.toNat with
      | none => exact absurd hw hs
      | some _ => rfl
    have h64 : watcherId.toNat < 64 := by omega
    refine ⟨_, _, by simp [pyDictWatch, hv]; rfl, by simp [pyDictUnwatch, hv]; rfl, fun j => ?_⟩
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, U64_MAX, Nat.shiftLeft_eq,
      Nat.one_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
    constructor
    · by_cases hj : j = watcherId.toNat <;> simp [hj, eq_comm]
    · by_cases hj : j = watcherId.toNat
      · subst hj; simp [h64]
      · have : (watcherId.toNat = j) = False := by simp; omega
        simp [hj, this]

theorem addWatcherLoop_ok {C : Type} (cb : C) :
    ∀ (fuel i : Nat) (w w' : WTable C) (r : Nat), addWatcherLoop cb fuel i w = (.ok r, w') →
      i ≤ r ∧ r < DICT_MAX_WATCHERS ∧ w r = none ∧ (∀ j, i ≤ j → j < r → w j ≠ none) ∧
        w' = w.set r (some cb) := by
  intro fuel
  induction fuel with
  | zero => intro i w w' r h; simp [addWatcherLoop, M.unreachable, M.throw] at h
  | succ n ih =>
    intro i w w' r h
    simp only [addWatcherLoop] at h
    split at h
    · rename_i hi
      cases hw : w i with
      | none =>
        rw [hw] at h; simp only [Prod.mk.injEq, Except.ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Nat.le_refl _, hi, hw, fun j h1 h2 => absurd h2 (by omega), rfl⟩
      | some c =>
        rw [hw] at h
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (i + 1) w w' r h
        refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_, h5⟩
        by_cases hji : j = i
        · subst hji; simp [hw]
        · exact h4 j (by omega) hj2
    · simp at h

/-- `PyDict_AddWatcher`, for every table and callback: it stores the callback in the lowest empty
slot from `FIRST_AVAILABLE_WATCHER` (3) on and returns that id, touching no other slot; when slots 3
to 7 are all taken it raises "no more dict watcher IDs available" and leaves the table as it was.
`PyDict_ClearWatcher`: an id `validate_watcher_id` refuses is its error with the table unchanged,
otherwise the slot is emptied and no other; so clearing the id `PyDict_AddWatcher` just returned
gives back the table it started from. Source: `Doc/c-api/dict.rst` (`PyDict_AddWatcher`: "Return
the watcher ID on success, or -1 on error"; `PyDict_ClearWatcher`: "Clear watcher identified by
watcher_id previously returned from PyDict_AddWatcher()"), the reservation comment at :8209. -/
def AddClearWatcherSpec : Prop :=
  ∀ (C : Type) (cb : C) (w : WTable C),
    ((∀ i, 3 ≤ i → i < 8 → w i ≠ none) →
      pyDictAddWatcher cb w = (.error (runtimeError "no more dict watcher IDs available"), w)) ∧
    (∀ i, 3 ≤ i → i < 8 → w i = none → (∀ j, 3 ≤ j → j < i → w j ≠ none) →
      pyDictAddWatcher cb w = (.ok i, w.set i (some cb))) ∧
    (∀ (watcherId : Int) e, validateWatcherId w watcherId = .error e →
      pyDictClearWatcher watcherId w = (.error e, w)) ∧
    (∀ (watcherId : Int), validateWatcherId w watcherId = .ok () →
      pyDictClearWatcher watcherId w = (.ok (), w.set watcherId.toNat none)) ∧
    (∀ i w', pyDictAddWatcher cb w = (.ok i, w') → pyDictClearWatcher (i : Int) w' = (.ok (), w))

theorem addClearWatcherSpec_proven : AddClearWatcherSpec := by
  intro C cb w
  refine ⟨fun hfull => ?_, fun i h3 h8 hi hlow => ?_, fun watcherId e h => ?_,
    fun watcherId h => ?_, fun i w' h => ?_⟩
  · have h3 := hfull 3 (by omega) (by omega)
    have h4 := hfull 4 (by omega) (by omega)
    have h5 := hfull 5 (by omega) (by omega)
    have h6 := hfull 6 (by omega) (by omega)
    have h7 := hfull 7 (by omega) (by omega)
    obtain ⟨c3, e3⟩ := Option.ne_none_iff_exists'.mp h3
    obtain ⟨c4, e4⟩ := Option.ne_none_iff_exists'.mp h4
    obtain ⟨c5, e5⟩ := Option.ne_none_iff_exists'.mp h5
    obtain ⟨c6, e6⟩ := Option.ne_none_iff_exists'.mp h6
    obtain ⟨c7, e7⟩ := Option.ne_none_iff_exists'.mp h7
    simp [pyDictAddWatcher, addWatcherLoop, DICT_MAX_WATCHERS, FIRST_AVAILABLE_WATCHER,
      e3, e4, e5, e6, e7]
  · have hs : ∀ j, 3 ≤ j → j < i → ∃ c, w j = some c := fun j a b =>
      Option.ne_none_iff_exists'.mp (hlow j a b)
    have : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · simp [pyDictAddWatcher, addWatcherLoop, DICT_MAX_WATCHERS, FIRST_AVAILABLE_WATCHER, hi]
    · obtain ⟨_, e3⟩ := hs 3 (by omega) (by omega)
      simp [pyDictAddWatcher, addWatcherLoop, DICT_MAX_WATCHERS, FIRST_AVAILABLE_WATCHER, hi, e3]
    · obtain ⟨_, e3⟩ := hs 3 (by omega) (by omega)
      obtain ⟨_, e4⟩ := hs 4 (by omega) (by omega)
      simp [pyDictAddWatcher, addWatcherLoop, DICT_MAX_WATCHERS, FIRST_AVAILABLE_WATCHER, hi, e3, e4]
    · obtain ⟨_, e3⟩ := hs 3 (by omega) (by omega)
      obtain ⟨_, e4⟩ := hs 4 (by omega) (by omega)
      obtain ⟨_, e5⟩ := hs 5 (by omega) (by omega)
      simp [pyDictAddWatcher, addWatcherLoop, DICT_MAX_WATCHERS, FIRST_AVAILABLE_WATCHER, hi, e3, e4,
        e5]
    · obtain ⟨_, e3⟩ := hs 3 (by omega) (by omega)
      obtain ⟨_, e4⟩ := hs 4 (by omega) (by omega)
      obtain ⟨_, e5⟩ := hs 5 (by omega) (by omega)
      obtain ⟨_, e6⟩ := hs 6 (by omega) (by omega)
      simp [pyDictAddWatcher, addWatcherLoop, DICT_MAX_WATCHERS, FIRST_AVAILABLE_WATCHER, hi, e3, e4,
        e5, e6]
  · simp [pyDictClearWatcher, h]
  · simp [pyDictClearWatcher, h]
  · obtain ⟨hlo, hhi, hnone, _, rfl⟩ := addWatcherLoop_ok cb _ _ w w' i h
    have hv : validateWatcherId (w.set i (some cb)) (i : Int) = .ok () := by
      have h8 : i < 8 := hhi
      simp [validateWatcherId, WTable.set, DICT_MAX_WATCHERS]; omega
    simp only [pyDictClearWatcher, hv]
    congr 2
    funext j
    by_cases hj : j = i
    · subst hj; simp [WTable.set, hnone]
    · simp [WTable.set, hj]

theorem sendEventLoop_eq_slots {σ C : Type} (W : σ → WTable C) (call : C → M σ Unit)
    (report : String → PyExc → σ → σ) (msg : String) (b : Nat) :
    ∀ (n i : Nat) (s : σ), i + n = DICT_MAX_WATCHERS →
      sendEventLoop W call report msg (n + 1) i (b / 2 ^ i) s =
        (List.range' i n).foldl (sendEventSlot W call report msg b) s := by
  intro n
  induction n with
  | zero =>
    intro i s h
    simp [sendEventLoop, show ¬ i < DICT_MAX_WATCHERS by omega]
  | succ n ih =>
    intro i s h
    have hi : i < DICT_MAX_WATCHERS := by omega
    have hbit : (b / 2 ^ i % 2 = 1) = (b.testBit i = true) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp
    have hdiv : b / 2 ^ i / 2 = b / 2 ^ (i + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [sendEventLoop, ite_eq_left_of_eq_true _ _ (eq_true hi), List.range'_succ, List.foldl_cons, hdiv, ih (i + 1) _ (by omega)]
    congr 1
    simp only [sendEventSlot, hbit]

/-- `_PyDict_SendEvent` and `dict_event_name`, for every world, watcher table, callbacks (which
may fail and may change the world, the table included) and unraisable hook: the call is the walk of
slots 0 to 7 in order, where slot `i` runs its callback exactly when bit `i` of `watcher_bits` is
set and the table, as the world stands at that slot, holds one there; a callback that fails is
reported with "Exception ignored in PyDict_EVENT_<event> watcher callback for <dict at %p>" and the
walk goes on. So a watcher that an earlier callback cleared is not called, and one an earlier
callback installed in a later slot whose bit is set is. The six event names are distinct and each
is `PyDict_EVENT_` and the event's name. Source: `Doc/c-api/dict.rst` (`PyDict_WatchCallback`: "If
the callback sets an exception, it must return -1; this exception will be printed as an unraisable
exception using PyErr_WriteUnraisable()"; `PyDict_Watch`: callbacks of watchers that watch the
dict are called). -/
def SendEventSpec : Prop :=
  ∀ (σ C : Type) (W : σ → WTable C) (call : C → DictEvent → M σ Unit)
    (report : String → PyExc → σ → σ) (bits : Nat) (ev : DictEvent) (s : σ),
    pyDictSendEvent W call report bits ev s =
      (List.range 8).foldl
        (sendEventSlot W (fun cb => call cb ev) report
          s!"Exception ignored in {dictEventName ev} watcher callback for <dict at %p>" bits) s ∧
    (∀ e1 e2, dictEventName e1 = dictEventName e2 → e1 = e2) ∧
    (∀ e, ∃ t, dictEventName e = "PyDict_EVENT_" ++ t ∧ t = (match e with
      | .added => "ADDED" | .modified => "MODIFIED" | .deleted => "DELETED"
      | .cloned => "CLONED" | .cleared => "CLEARED" | .deallocated => "DEALLOCATED"))

theorem sendEventSpec_proven : SendEventSpec := by
  intro σ C W call report bits ev s
  refine ⟨?_, ?_, ?_⟩
  · have := sendEventLoop_eq_slots W (fun cb => call cb ev) report (sendEventMsg ev) bits 8 0 s
      (by simp [DICT_MAX_WATCHERS])
    simp only [Nat.pow_zero, Nat.div_one] at this
    simp only [pyDictSendEvent, DICT_MAX_WATCHERS, this, List.range_eq_range']
    rfl
  · intro e1 e2 h; cases e1 <;> cases e2 <;> simp_all [dictEventName]
  · intro e; cases e <;> exact ⟨_, rfl, rfl⟩

end PyLean.DictSet
