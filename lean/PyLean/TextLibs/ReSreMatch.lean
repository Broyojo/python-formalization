import PyLean.TextLibs.ReSreRepr
import PyLean.CoreLibs.EnumDC.EffRun

/-!
The match methods of `Modules/_sre/sre.c`, CPython 3.15.2, whole: `match_getslice_by_index`, `match_getindex`,
`match_getslice`, `match_group`, `Match.groups`, `Match.groupdict`, `Match.start`, `Match.end` and `Match.span`.

Scope. The matching engine is not modelled here: a match object is what `pattern_new_match` stored, its marks
(`mark`, one pair per group, group 0 first), its subject and its pattern's `groupindex`. The marks never change. Everything
the methods do to other objects is an operation of an `MWorld σ` on a state `σ`: `__index__`, the hash and the comparisons
of a dict lookup, the buffer request. Each is any function of the state, so it may raise anything, change the subject
(shorten a `bytearray`, release a `memoryview`) and answer differently the next time. `EM σ`, `Then` and `Stops` are those
of CoreLibs/Functools/Eff.lean; `Ref` is an object's identity. Allocation failures are out of the model.
-/

namespace PyLean.TextLibs.Re.Sre.Live

open PyLean PyLean.TextLibs.Re PyLean.TextLibs.Re.Sre PyLean.CoreLibs.Functools.Eff

/-- What a match method hands out for a group: an object it was given (the default), or a slice of the subject. -/
inductive Item where
  | obj (o : Ref)
  | val (v : Val)
  deriving Repr, Inhabited, DecidableEq

/-- A dict that a method builds: its items in order. -/
abbrev Dict := List (Ref × Item)

/-- What the match methods ask of other objects. -/
structure MWorld (σ : Type) where
  /-- `Py_None`. -/
  none : Ref
  /-- `_PyLong_GetZero()`. -/
  zero : Ref
  /-- `PyIndex_Check(o)`. -/
  isIndex : Ref → σ → Bool
  /-- `_PyNumber_Index(o)`: the value of the `int`. -/
  index : Ref → EM σ Int
  /-- `PyDict_GetItemWithError(groupindex, key)`; `none` when `self->pattern->groupindex` is `NULL`. -/
  lookup : Option (Ref → EM σ (Option Ref))
  /-- `PyLong_Check(o)`, and the value of the `int`, which never changes. -/
  intVal : Ref → Option Int
  /-- `_PyDict_Next(groupindex, &pos, &key, &value, &hash)`: the new position, the key and its hash. -/
  next : Nat → σ → Option (Nat × Ref × Int)
  /-- `_PyDict_SetItem_KnownHash(result, key, value, hash)`: the dict after it. -/
  insert : Dict → Ref → Int → Item → EM σ Dict
  /-- `self->string == Py_None`. -/
  strNone : Bool
  /-- The subject as `getstring` finds it: a `str`, or what the buffer request gives. -/
  subject : σ → SObj × σ
  /-- `PyBuffer_Release`. -/
  release : σ → σ
  zero_isIndex : ∀ s, isIndex zero s = true
  zero_index : ∀ s, index zero s = (.ok 0, s)

section
variable {σ : Type}

/-! ### The bodies -/

/-- A test that runs no code. -/
def ask {α : Type} (p : σ → α) : EM σ α := fun s => (.ok (p s), s)
/-- The result `r`, after `f` changed the state. -/
def finish {α : Type} (r : Py α) (f : σ → σ) : EM σ α := fun s => (r, f s)

theorem ask_run {α : Type} (p : σ → α) (s : σ) : (ask p : EM σ α) s = (.ok (p s), s) := rfl
theorem finish_run {α : Type} (r : Py α) (f : σ → σ) (s : σ) : (finish r f : EM σ α) s = (r, f s) := rfl

/-- `ptr = getstring(self->string, ..., &view)`, `Modules/_sre/sre.c:502-537`. A view whose `buf` is `NULL` is released
before the `ValueError` goes out (`:530-535`). -/
def getstringE (W : MWorld σ) : EM σ (GS × SObj) := fun s =>
  let (o, s) := W.subject s
  match getstring o with
  | .ok g => (.ok (g, o), s)
  | .error e => (.error e, match o with
    | .buf _ _ true _ => W.release s
    | _ => s)

/-- `match_getslice_by_index`, `Modules/_sre/sre.c:2301-2331`. -/
def getsliceByIndexE (W : MWorld σ) (mark : List (Int × Int)) (index : Nat) (dflt : Ref) : EM σ Item :=
  let p := mark.getD index (-1, -1)
  if W.strNone ∨ p.1 < 0 then pure (.obj dflt)
  else do
    let (g, o) ← getstringE W
    let i := min p.1 g.length
    let j := min p.2 g.length
    let result := getslice g.isbytes g.data o i j
    finish (Item.val <$> result) fun s => if g.isbytes ∧ g.held then W.release s else s

/-- `PyNumber_AsSsize_t(o, NULL)`, `Objects/abstract.c:1467-1515`: an `int` outside `Py_ssize_t` is clipped. -/
def asSsizeClipE (W : MWorld σ) (o : Ref) : EM σ Int := do
  let v ← W.index o
  return if v < PY_SSIZE_T_MIN then PY_SSIZE_T_MIN else if v > PY_SSIZE_T_MAX then PY_SSIZE_T_MAX else v

def noGroup : PyExc := .indexError "no such group"

/-- The number that a given argument stands for, `Modules/_sre/sre.c:2342-2354`: `-1` when it names no group. -/
def indexNumE (W : MWorld σ) (o : Ref) : EM σ Int := do
  if ← ask (W.isIndex o) then asSsizeClipE W o
  else match W.lookup with
    | none => pure (-1)
    | some look => do
      match ← look o with
      | none => pure (-1)
      | some v => match W.intVal v with
        | some n => lift (asSsize n)
        | none => pure (-1)

/-- `match_getindex`, `Modules/_sre/sre.c:2333-2366`: `groups` is `self->groups`, a missing argument (`NULL`) is `none`. A
pending error of the conversion or the lookup goes out instead of the `IndexError` (`:2356-2361`). -/
def getindexE (W : MWorld σ) (groups : Nat) (index : Option Ref) : EM σ Nat :=
  match index with
  | none => pure 0
  | some o => do
    let i ← indexNumE W o
    if i < 0 ∨ i ≥ groups then raise noGroup
    else return i.toNat

/-- `match_getslice`, `Modules/_sre/sre.c:2368-2378`. -/
def getsliceE (W : MWorld σ) (mark : List (Int × Int)) (index : Option Ref) (dflt : Ref) : EM σ Item := do
  let i ← getindexE W mark.length index
  getsliceByIndexE W mark i dflt

/-- What `group` returns. -/
inductive GroupOut where
  | one (i : Item)
  | tuple (l : List Item)
  deriving Repr, Inhabited, DecidableEq

/-- `match_group`, `Modules/_sre/sre.c:2403-2437`. -/
def groupE (W : MWorld σ) (mark : List (Int × Int)) : List Ref → EM σ GroupOut
  | [] => do return .one (← getsliceE W mark (some W.zero) W.none)
  | [a] => do return .one (← getsliceE W mark (some a) W.none)
  | args => do return .tuple (← mapE (fun a => getsliceE W mark (some a) W.none) args)

/-- `_sre_SRE_Match_groups_impl`, `Modules/_sre/sre.c:2455-2477`: `index` from 1 to `groups - 1`. -/
def groupsE (W : MWorld σ) (mark : List (Int × Int)) (dflt : Ref) : EM σ (List Item) :=
  mapE (fun i => getsliceByIndexE W mark i dflt) (List.range' 1 (mark.length - 1))

/-- The `while` loop of `_sre_SRE_Match_groupdict_impl`, `Modules/_sre/sre.c:2504-2520`. -/
def groupdictLoop (W : MWorld σ) (mark : List (Int × Int)) (dflt : Ref) : Nat → Nat → Dict → EM σ Dict
  | 0, _, _ => raise .modelFuel
  | fuel + 1, pos, result => do
    match ← ask (W.next pos) with
    | none => return result
    | some (pos, key, hash) => do
      let value ← getsliceE W mark (some key) dflt
      let result ← W.insert result key hash value
      groupdictLoop W mark dflt fuel pos result

/-- `_sre_SRE_Match_groupdict_impl`, `Modules/_sre/sre.c:2489-2525`. -/
def groupdictE (W : MWorld σ) (fuel : Nat) (mark : List (Int × Int)) (dflt : Ref) : EM σ Dict :=
  if W.lookup.isNone then pure [] else groupdictLoop W mark dflt fuel 0 []

/-- `_sre_SRE_Match_start_impl`, `Modules/_sre/sre.c:2536-2548`; its wrapper returns `NULL` for the `-1` of an error. -/
def startE (W : MWorld σ) (mark : List (Int × Int)) (group : Option Ref) : EM σ Int := do
  let index ← getindexE W mark.length group
  return (mark.getD index (-1, -1)).1

/-- `_sre_SRE_Match_end_impl`, `Modules/_sre/sre.c:2559-2571`. -/
def endE (W : MWorld σ) (mark : List (Int × Int)) (group : Option Ref) : EM σ Int := do
  let index ← getindexE W mark.length group
  return (mark.getD index (-1, -1)).2

/-- `_sre_SRE_Match_span_impl`, `Modules/_sre/sre.c:2599-2611`. -/
def spanE (W : MWorld σ) (mark : List (Int × Int)) (group : Option Ref) : EM σ (Int × Int) := do
  let index ← getindexE W mark.length group
  return pair (mark.getD index (-1, -1)).1 (mark.getD index (-1, -1)).2

/-! ### What they do -/

/-- The type invariants of a match object: it has group 0 and at most `PY_SSIZE_T_MAX` groups (`_sre.compile` allows
`SRE_MAXGROUPS`); a group either took part, and its start is not negative nor past its end (`pattern_new_match` refuses
others, `Modules/_sre/sre.c:2770-2776`), or both its marks are -1. -/
structure MarksOK (mark : List (Int × Int)) : Prop where
  pos : 0 < mark.length
  max : (mark.length : Int) ≤ PY_SSIZE_T_MAX
  each : ∀ p ∈ mark, p = (-1, -1) ∨ (0 ≤ p.1 ∧ p.1 ≤ p.2)

/-- The slice `[a, b)` of the subject `o`, which `getstring` accepts, as a value: the subject itself when it is an exact
`str` or `bytes` and the slice is all of it, otherwise a new `str` or `bytes`. Bounds past the end are cut to it. -/
def sliceOf (o : SObj) (a b : Nat) : Val :=
  match o with
  | .str cs e _ => if e = true ∧ slice cs a b = cs then ⟨o, .subject⟩ else ⟨mkStr (slice cs a b), .fresh⟩
  | .buf bs k _ _ => if k = .bytes ∧ slice bs a b = bs then ⟨o, .subject⟩ else ⟨mkBytes (slice bs a b), .fresh⟩
  | _ => ⟨o, .subject⟩

/-- `match_getslice_by_index(self, i, def)`: `def` itself, and nothing else happens, when the subject is `None` or the
group did not take part. Otherwise the subject is read now, whatever it was when it was matched: characters `start` to
`end` of the group, less what is past its present end; a buffer is released after that. A subject that gives no buffer now
is a `TypeError`, a view without memory a `ValueError`. -/
def SliceIs (f : {σ : Type} → MWorld σ → List (Int × Int) → Nat → Ref → EM σ Item) : Prop :=
  ∀ (σ : Type) (W : MWorld σ) (mark : List (Int × Int)) (i : Nat) (dflt : Ref) (s : σ), MarksOK mark → i < mark.length →
    let r := f W mark i dflt s
    (W.strNone = true ∨ mark[i]? = some (-1, -1) → r = (.ok (.obj dflt), s)) ∧
    ∀ a b : Nat, W.strNone = false → mark[i]? = some ((a : Int), (b : Int)) → ∀ o s1, W.subject s = (o, s1) →
      (o.isStr = true → r = (.ok (.val (sliceOf o a b)), s1)) ∧
      (∀ bs k c, o = .buf bs k false c → r = (.ok (.val (sliceOf o a b)), W.release s1)) ∧
      (∀ bs k c, o = .buf bs k true c → r = (.error (.valueError "Buffer is NULL"), W.release s1)) ∧
      ((∃ c x, o = .badbuf c x) ∨ (∃ c, o = .other c) →
        r = (.error (.typeError ("expected string or bytes-like object, got '" ++ trunc 200 o.tpName ++ "'")), s1))

/-- `match_getindex(self, index)`. Without an argument: group 0. An object with `__index__` is asked for its `int`, once,
and names the group of that number, however large it is; `groupindex` is not looked at. Any other object is looked up in
`groupindex`, when the pattern has one: a value that is an `int` names the group (`OverflowError` outside `Py_ssize_t`),
no value or one that is no `int` names none. A number that is no group (negative ones included) and an object that names
none are an `IndexError`; what `__index__` or the lookup raises goes out unchanged. -/
def GetindexIs (f : {σ : Type} → MWorld σ → Nat → Option Ref → EM σ Nat) : Prop :=
  ∀ (σ : Type) (W : MWorld σ) (groups : Nat) (index : Option Ref) (s : σ), (groups : Int) ≤ PY_SSIZE_T_MAX →
    let r := f W groups index s
    let names (n : Int) (s : σ) : Prop :=
      (∀ i : Nat, n = i → i < groups → r = (.ok i, s)) ∧
      (n < 0 ∨ (groups : Int) ≤ n → r = (.error (.indexError "no such group"), s))
    (index = none → r = (.ok 0, s)) ∧
    ∀ o, index = some o →
      (W.isIndex o s = true → Then (W.index o s) r names) ∧
      (W.isIndex o s = false →
        (W.lookup = none → r = (.error (.indexError "no such group"), s)) ∧
        ∀ look, W.lookup = some look → Then (look o s) r fun v s =>
          (v = none ∨ (∃ x, v = some x ∧ W.intVal x = none) → r = (.error (.indexError "no such group"), s)) ∧
          (∀ x n, v = some x → W.intVal x = some n →
            (n < -2 ^ 63 ∨ 2 ^ 63 ≤ n → r = (.error (.overflowError "Python int too large to convert to C ssize_t"), s)) ∧
            (-2 ^ 63 ≤ n → n < 2 ^ 63 → names n s)))

/-- `match_getslice(self, index, def)`: the group `index` names, then its slice with that default. -/
def GetsliceIs (f : {σ : Type} → MWorld σ → List (Int × Int) → Option Ref → Ref → EM σ Item) : Prop :=
  ∀ (σ : Type) (W : MWorld σ) (mark : List (Int × Int)) (index : Option Ref) (dflt : Ref) (s : σ),
    let r := f W mark index dflt s
    Then (getindexE W mark.length index s) r fun i s => r = getsliceByIndexE W mark i dflt s

/-- `m.group(*args)`: without arguments the whole match, group 0; with one argument that group; with more a tuple of one
item for each argument, in order, the first argument that fails ending the call with its exception, before any later one
is looked at. A group that did not take part is `None`. -/
def GroupIs (f : {σ : Type} → MWorld σ → List (Int × Int) → List Ref → EM σ GroupOut) : Prop :=
  ∀ (σ : Type) (W : MWorld σ) (mark : List (Int × Int)) (args : List Ref) (s : σ), MarksOK mark →
    let r := f W mark args s
    (args = [] → Then (getsliceByIndexE W mark 0 W.none s) r fun x s => r = (.ok (.one x), s)) ∧
    (∀ a, args = [a] → Then (getsliceE W mark (some a) W.none s) r fun x s => r = (.ok (.one x), s)) ∧
    (2 ≤ args.length → MapThen (fun a => getsliceE W mark (some a) W.none) args s r fun l s =>
      l.length = args.length ∧ r = (.ok (.tuple l), s))

/-- `m.groups(default)`: a tuple of the groups 1, 2, ... in order, one item less than there are marks, each a slice or the
default; the first slice that fails ends the call. -/
def GroupsIs (f : {σ : Type} → MWorld σ → List (Int × Int) → Ref → EM σ (List Item)) : Prop :=
  ∀ (σ : Type) (W : MWorld σ) (mark : List (Int × Int)) (dflt : Ref) (s : σ), MarksOK mark →
    let r := f W mark dflt s
    MapThen (fun i => getsliceByIndexE W mark (i + 1) dflt) (List.range (mark.length - 1)) s r fun l s =>
      l.length + 1 = mark.length ∧ r = (.ok l, s)

/-- `n` passes of the loop of `groupdict` went through: each took the next item of `groupindex` as it was then, looked its
key up as `group(key)` does, and stored the result under the key. -/
def Passes (W : MWorld σ) (mark : List (Int × Int)) (dflt : Ref) : Nat → Nat → Dict → σ → Nat → Dict → σ → Prop
  | 0, pos, d, s, pos1, d1, s1 => pos1 = pos ∧ d1 = d ∧ s1 = s
  | n + 1, pos, d, s, pos1, d1, s1 => ∃ pos' key hash v s2 d' s3, W.next pos s = some (pos', key, hash) ∧
      getsliceE W mark (some key) dflt s = (.ok v, s2) ∧ W.insert d key hash v s2 = (.ok d', s3) ∧
      Passes W mark dflt n pos' d' s3 pos1 d1 s1

/-- `m.groupdict(default)`: `{}` for a pattern without named groups; otherwise a walk over the live `groupindex`, one
item of the result for each key, in that order, the slice or the default of the group that the key (not the number stored
with it) names. The first lookup, slice or store that raises ends the call with its exception. A walk that still runs after
`fuel` items is left open. -/
def GroupdictIs (f : {σ : Type} → MWorld σ → Nat → List (Int × Int) → Ref → EM σ Dict) : Prop :=
  ∀ (σ : Type) (W : MWorld σ) (fuel : Nat) (mark : List (Int × Int)) (dflt : Ref) (s : σ),
    let r := f W fuel mark dflt s
    (W.lookup = none → r = (.ok [], s)) ∧
    (W.lookup ≠ none → ∀ n pos d s1, Passes W mark dflt n 0 [] s pos d s1 →
      (n = fuel → r = (.error .modelFuel, s1)) ∧
      (n < fuel →
        (W.next pos s1 = none → r = (.ok d, s1)) ∧
        ∀ pos' key hash, W.next pos s1 = some (pos', key, hash) →
          Then (getsliceE W mark (some key) dflt s1) r fun v s2 => Stops (W.insert d key hash v s2) r))

/-- `m.start(group)`: the start of the group that the argument names (group 0 without one, every failure of
`match_getindex` going out), which is -1 when the group did not take part. -/
def StartIs (f : {σ : Type} → MWorld σ → List (Int × Int) → Option Ref → EM σ Int) : Prop :=
  ∀ (σ : Type) (W : MWorld σ) (mark : List (Int × Int)) (group : Option Ref) (s : σ), MarksOK mark →
    let r := f W mark group s
    Then (getindexE W mark.length group s) r fun i s => ∀ a b, mark[i]? = some (a, b) → r = (.ok a, s)

/-- `m.end(group)`, likewise the end. -/
def EndIs (f : {σ : Type} → MWorld σ → List (Int × Int) → Option Ref → EM σ Int) : Prop :=
  ∀ (σ : Type) (W : MWorld σ) (mark : List (Int × Int)) (group : Option Ref) (s : σ), MarksOK mark →
    let r := f W mark group s
    Then (getindexE W mark.length group s) r fun i s => ∀ a b, mark[i]? = some (a, b) → r = (.ok b, s)

/-- `m.span(group)`, likewise the pair of the two, `(-1, -1)` when the group did not take part. -/
def SpanIs (f : {σ : Type} → MWorld σ → List (Int × Int) → Option Ref → EM σ (Int × Int)) : Prop :=
  ∀ (σ : Type) (W : MWorld σ) (mark : List (Int × Int)) (group : Option Ref) (s : σ), MarksOK mark →
    let r := f W mark group s
    Then (getindexE W mark.length group s) r fun i s => ∀ a b, mark[i]? = some (a, b) → r = (.ok (a, b), s)

/-! ### Proofs -/

theorem mark_get {mark : List (Int × Int)} {i : Nat} (h : i < mark.length) : mark[i]? = some (mark.getD i (-1, -1)) := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem slice_all (cs : List Nat) (a b : Nat) (h : a ≤ b) :
    slice cs a b = cs ↔ min (a : Int) cs.length = 0 ∧ min (b : Int) cs.length = cs.length := by
  unfold slice
  constructor
  · intro he
    have := congrArg List.length he
    simp only [List.length_take, List.length_drop] at this
    omega
  · intro ⟨h1, h2⟩
    by_cases ha : a = 0
    · subst ha; rw [List.drop_zero]; exact List.take_of_length_le (by omega)
    · have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp

theorem slice_min (cs : List Nat) (a b : Nat) :
    slice cs (min (a : Int) cs.length).toNat (min (b : Int) cs.length).toNat = slice cs a b := by
  unfold slice
  have e1 : (min (a : Int) cs.length).toNat = min a cs.length := by omega
  have e2 : (min (b : Int) cs.length).toNat = min b cs.length := by omega
  rw [e1, e2]
  by_cases ha : a < cs.length
  · rw [Nat.min_eq_left (Nat.le_of_lt ha)]
    by_cases hb : b ≤ cs.length
    · rw [Nat.min_eq_left hb]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]
  · rw [Nat.min_eq_right (a := a) (by omega), List.drop_eq_nil_of_le (Nat.le_refl _), List.drop_eq_nil_of_le (by omega)]
    simp

theorem getslice_str (cs : List Nat) (e : Bool) (c : String) (a b : Nat) (h : a ≤ b) :
    getslice false cs (.str cs e c) (min (a : Int) cs.length) (min (b : Int) cs.length) =
      .ok (sliceOf (.str cs e c) a b) := by
  unfold getslice sliceOf
  simp only [Bool.false_eq_true, ite_false]
  have e1 : min (min (b : Int) cs.length) (cs.length : Int) = min (b : Int) cs.length := by omega
  rw [e1]
  by_cases h1 : slice cs a b = cs
  · rw [if_pos ((slice_all cs a b h).1 h1)]
    cases e <;> simp [SObj.isExactStr, h1]
  · rw [if_neg (fun h2 => h1 ((slice_all cs a b h).2 h2)), if_neg (by omega)]
    simp only [h1, and_false, ite_false]
    rw [slice_min]
    split
    · rename_i h2
      have : slice cs a b = [] := by unfold slice; rw [List.drop_eq_nil_of_le (by omega)]; simp
      rw [this]
    · rfl

theorem getslice_buf (bs : List Nat) (k : BKind) (n : Bool) (c : String) (a b : Nat) (h : a ≤ b) :
    getslice true bs (.buf bs k n c) (min (a : Int) bs.length) (min (b : Int) bs.length) =
      .ok (sliceOf (.buf bs k n c) a b) := by
  unfold getslice sliceOf
  simp only [ite_true]
  by_cases h1 : slice bs a b = bs
  · have h2 := (slice_all bs a b h).1 h1
    cases k <;> simp only [SObj.isExactBytes, h2, h1, and_self, and_true, true_and, ite_true, ite_false, Bool.false_eq_true,
      reduceCtorEq, false_and]
    all_goals
      rw [if_neg (by omega)]
      simp [slice]
  · have h2 := fun h2 => h1 ((slice_all bs a b h).2 h2)
    rw [if_neg (fun h3 => h2 h3.2), if_neg (by omega), slice_min]
    simp only [h1, and_false, ite_false]

theorem slice_is : SliceIs (fun {_} W => getsliceByIndexE W) := by
  intro σ W mark i dflt s hm hi
  dsimp only
  have hg := mark_get hi
  rw [hg]
  refine ⟨fun h => ?_, fun a b hn hab o s1 hs => ?_⟩
  · unfold getsliceByIndexE
    rw [if_pos]
    · rfl
    · rcases h with h | h
      · exact .inl h
      · right; rw [Option.some.inj h]; decide
  · have hp := Option.some.inj hab
    have hmem : ((a : Int), (b : Int)) ∈ mark := by
      rw [← hp]; exact List.mem_of_getElem? hg
    have hle : a ≤ b := by
      rcases hm.each _ hmem with h | h
      · have := congrArg Prod.fst h; simp at this
      · have := h.2; dsimp only at this; omega
    have hc : ¬ (W.strNone = true ∨ ((a : Int), (b : Int)).1 < 0) := by simp [hn]
    have run : getsliceByIndexE W mark i dflt s = (do
        let (g, o) ← getstringE W
        finish (Item.val <$> getslice g.isbytes g.data o (min (a : Int) g.length) (min (b : Int) g.length))
          fun s => if g.isbytes ∧ g.held then W.release s else s : EM σ Item) s := by
      unfold getsliceByIndexE
      rw [hp, if_neg hc]
    rw [run]
    simp only [bind_run, getstringE, hs, finish_run]
    refine ⟨fun h => ?_, fun bs k c h => ?_, fun bs k c h => ?_, fun h => ?_⟩
    · cases o with
      | str cs e c => simp only [getstring]; rw [getslice_str cs e c a b hle]; simp [Functor.map, Except.map]
      | _ => exact nomatch h
    · subst h; simp only [getstring, Bool.false_eq_true, ite_false]; rw [getslice_buf bs k false c a b hle]
      simp [Functor.map, Except.map]
    · subst h; simp [getstring]
    · rcases h with ⟨c, x, rfl⟩ | ⟨c, rfl⟩ <;> rfl

theorem names_run {σ : Type} {groups : Nat} {n i : Int} {s : σ} (hg : (groups : Int) ≤ PY_SSIZE_T_MAX)
    (hi : i = n ∨ (n < PY_SSIZE_T_MIN ∧ i = PY_SSIZE_T_MIN) ∨ (n > PY_SSIZE_T_MAX ∧ i = PY_SSIZE_T_MAX))
    {R : Py Nat × σ} (hR : R = (if i < 0 ∨ i ≥ groups then raise noGroup else pure i.toNat : EM σ Nat) s) :
    (∀ j : Nat, n = j → j < groups → R = (.ok j, s)) ∧ (n < 0 ∨ (groups : Int) ≤ n → R = (.error noGroup, s)) := by
  unfold PY_SSIZE_T_MIN PY_SSIZE_T_MAX at *
  refine ⟨fun j hj hl => ?_, fun h => ?_⟩
  · have : i = j := by omega
    subst this
    rw [hR, if_neg (by omega)]; rfl
  · rw [hR, if_pos (by omega)]; rfl

theorem getindex_is : GetindexIs (fun {_} W => getindexE W) := by
  intro σ W groups index s hg
  dsimp only
  refine ⟨fun h => by subst h; rfl, fun o ho => ?_⟩
  subst ho
  generalize hR : getindexE W groups (some o) s = R
  replace hR := hR.symm
  simp only [getindexE] at hR
  refine ⟨fun hx => ?_, fun hx => ⟨fun hl => ?_, fun look hl => ?_⟩⟩
  · have hn : indexNumE W o s = asSsizeClipE W o s := by
      simp only [indexNumE, bind_run, ask_run, ite_run, hx, ite_true]
    rw [bind_run, hn, asSsizeClipE, bind_run] at hR
    refine ⟨fun e s1 h => ?_, fun n s1 h => ?_⟩
    · rw [hR, h]
    · rw [h] at hR
      refine names_run hg ?_ hR
      split
      · right; left; exact ⟨‹_›, rfl⟩
      · split
        · right; right; exact ⟨‹_›, rfl⟩
        · left; rfl
  · have hn : indexNumE W o s = (.ok (-1), s) := by
      simp only [indexNumE, bind_run, ask_run, ite_run, hx, Bool.false_eq_true, ite_false, hl, pure_run]
    rw [bind_run, hn] at hR
    exact (names_run hg (.inl rfl) hR).2 (.inl (by decide))
  · have hn : indexNumE W o s = (do
        match ← look o with
        | none => pure (-1)
        | some v => match W.intVal v with
          | some n => lift (asSsize n)
          | none => pure (-1) : EM σ Int) s := by
      simp only [indexNumE, bind_run, ask_run, ite_run, hx, Bool.false_eq_true, ite_false, hl]
    rw [bind_run, hn, bind_run] at hR
    refine ⟨fun e s1 h => ?_, fun v s1 h => ⟨fun hv => ?_, fun x n hv hn => ?_⟩⟩
    · rw [hR, h]
    · rw [h] at hR
      rcases hv with rfl | ⟨x, rfl, hv⟩
      · exact (names_run hg (.inl rfl) hR).2 (.inl (by decide))
      · simp only [hv] at hR
        exact (names_run hg (.inl rfl) hR).2 (.inl (by decide))
    · subst hv
      rw [h] at hR
      simp only [hn, asSsize, lift_run] at hR
      unfold PY_SSIZE_T_MIN PY_SSIZE_T_MAX at hR
      refine ⟨fun ho => ?_, fun h1 h2 => ?_⟩
      · rw [if_pos (by omega)] at hR; exact hR
      · rw [if_neg (by omega)] at hR
        exact names_run hg (.inl rfl) hR

theorem getslice_is : GetsliceIs (fun {_} W => getsliceE W) := by
  intro σ W mark index dflt s
  exact then_run rfl fun i s _ h => h

theorem getindex_zero (W : MWorld σ) {groups : Nat} (h : 0 < groups) (s : σ) :
    getindexE W groups (some W.zero) s = (.ok 0, s) := by
  have : ¬ ((0 : Int) < 0 ∨ (0 : Int) ≥ groups) := by omega
  have hn : indexNumE W W.zero s = (.ok 0, s) := by
    simp only [indexNumE, bind_run, ask_run, ite_run, W.zero_isIndex, ite_true, asSsizeClipE, W.zero_index, pure_run,
      PY_SSIZE_T_MIN, PY_SSIZE_T_MAX]
    rfl
  simp only [getindexE, bind_run, hn, ite_false, this]
  rfl

theorem group_is : GroupIs (fun {_} W => groupE W) := by
  intro σ W mark args s hm
  dsimp only
  refine ⟨fun h => ?_, fun a h => ?_, fun h => ?_⟩
  · subst h
    have : groupE W mark [] s = (getsliceByIndexE W mark 0 W.none >>= fun x => pure (.one x)) s := by
      simp only [groupE, bind_run, getsliceE, getindex_zero W hm.pos]
    exact then_run this fun x s _ h => h
  · subst h; exact then_run rfl fun x s _ h => h
  · match args, h with
    | a :: b :: l, _ =>
      exact map_then (rfl : groupE W mark (a :: b :: l) s = _) fun ys s1 hr h => ⟨allRun_length _ _ _ _ _ hr, h⟩

theorem mapE_map {α β γ : Type} (g : α → β) (f : β → EM σ γ) : ∀ (xs : List α) (s : σ),
    mapE f (xs.map g) s = mapE (fun a => f (g a)) xs s
  | [], _ => rfl
  | x :: xs, s => by
    simp only [List.map_cons, mapE, bind_run]
    rcases f (g x) s with ⟨_ | _, s1⟩
    · rfl
    · simp only [mapE_map g f xs s1]

theorem range1 (n : Nat) : List.range' 1 n = (List.range n).map (· + 1) := by
  apply List.ext_getElem <;> simp [Nat.add_comm]

theorem groups_is : GroupsIs (fun {_} W => groupsE W) := by
  intro σ W mark dflt s hm
  dsimp only
  have e : groupsE W mark dflt s =
      (mapE (fun i => getsliceByIndexE W mark (i + 1) dflt) (List.range (mark.length - 1)) >>= pure) s := by
    unfold groupsE
    rw [range1, mapE_map, bind_run]
    rcases mapE _ _ s with ⟨_ | _, _⟩ <;> rfl
  refine map_then e fun ys s1 hr h => ⟨?_, h⟩
  have := allRun_length _ _ _ _ _ hr
  have := hm.pos
  simp at *; omega

theorem passes_run (W : MWorld σ) (mark : List (Int × Int)) (dflt : Ref) : ∀ (n pos : Nat) (d : Dict) (s : σ) (pos1 : Nat)
    (d1 : Dict) (s1 : σ) (fuel : Nat), Passes W mark dflt n pos d s pos1 d1 s1 →
    groupdictLoop W mark dflt (fuel + n) pos d s = groupdictLoop W mark dflt fuel pos1 d1 s1
  | 0, _, _, _, _, _, _, _, h => by obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | n + 1, pos, d, s, pos1, d1, s1, fuel, h => by
    obtain ⟨pos', key, hash, v, s2, d', s3, h1, h2, h3, h4⟩ := h
    show groupdictLoop W mark dflt ((fuel + n) + 1) pos d s = _
    simp only [groupdictLoop, ask_run, h1, bind_run, h2, h3]
    exact passes_run W mark dflt n pos' d' s3 pos1 d1 s1 fuel h4

theorem groupdict_is : GroupdictIs (fun {_} W => groupdictE W) := by
  intro σ W fuel mark dflt s
  dsimp only
  refine ⟨fun h => ?_, fun h n pos d s1 hp => ?_⟩
  · simp only [groupdictE, h]; rfl
  · have e : groupdictE W fuel mark dflt s = groupdictLoop W mark dflt fuel 0 [] s := by
      unfold groupdictE
      cases hl : W.lookup with
      | none => exact absurd hl h
      | some _ => rfl
    rw [e]
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · subst hf
      have := passes_run W mark dflt n 0 [] s pos d s1 0 hp
      rw [Nat.zero_add] at this
      rw [this]; rfl
    · obtain ⟨k, rfl⟩ : ∃ k, fuel = (k + 1) + n := ⟨fuel - n - 1, by omega⟩
      rw [passes_run W mark dflt n 0 [] s pos d s1 (k + 1) hp]
      refine ⟨fun hx => by simp only [groupdictLoop, bind_run, ask_run, hx, pure_run], fun pos' key hash hx => ?_⟩
      simp only [groupdictLoop, bind_run, ask_run, hx]
      refine ⟨fun e s2 he => by rw [he], fun v s2 hv e s3 he => by rw [hv]; simp only [he]⟩

theorem read_mark {α : Type} (W : MWorld σ) (mark : List (Int × Int)) (group : Option Ref) (s : σ) (g : Int × Int → α)
    {R : Py α × σ} (hR : R = (getindexE W mark.length group >>= fun i => pure (g (mark.getD i (-1, -1)))) s) :
    Then (getindexE W mark.length group s) R fun i s => ∀ a b, mark[i]? = some (a, b) → R = (.ok (g (a, b)), s) := by
  refine then_run hR fun i s _ h a b hi => ?_
  rw [h, List.getD, hi]; rfl

theorem start_is : StartIs (fun {_} W => startE W) := fun _ W mark group s _ => read_mark W mark group s (·.1) rfl
theorem end_is : EndIs (fun {_} W => endE W) := fun _ W mark group s _ => read_mark W mark group s (·.2) rfl
theorem span_is : SpanIs (fun {_} W => spanE W) := fun _ W mark group s _ => read_mark W mark group s (fun p => (p.1, p.2)) rfl

/-! ### The statements leave no choice -/

theorem getindex_lt (W : MWorld σ) {groups : Nat} (hp : 0 < groups) (index : Option Ref) (s s1 : σ) (i : Nat)
    (h : getindexE W groups index s = (.ok i, s1)) : i < groups := by
  cases index with
  | none => cases congrArg Prod.fst h; exact hp
  | some o =>
    simp only [getindexE, bind_run] at h
    split at h
    · exact nomatch congrArg Prod.fst h
    · rename_i j s2 _
      by_cases hj : j < 0 ∨ j ≥ groups
      · rw [if_pos hj] at h; exact nomatch congrArg Prod.fst h
      · rw [if_neg hj] at h
        have := Except.ok.inj (congrArg Prod.fst h)
        omega

theorem slice_unique {f : {σ : Type} → MWorld σ → List (Int × Int) → Nat → Ref → EM σ Item} (hf : SliceIs f)
    (W : MWorld σ) (mark : List (Int × Int)) (i : Nat) (dflt : Ref) (s : σ) (hm : MarksOK mark) (hi : i < mark.length) :
    f W mark i dflt s = getsliceByIndexE W mark i dflt s := by
  obtain ⟨f1, f2⟩ := hf σ W mark i dflt s hm hi
  obtain ⟨m1, m2⟩ := slice_is σ W mark i dflt s hm hi
  have hg := mark_get hi
  by_cases hn : W.strNone = true ∨ mark[i]? = some (-1, -1)
  · exact (f1 hn).trans (m1 hn).symm
  · have hs : W.strNone = false := by
      cases h : W.strNone
      · rfl
      · exact absurd (.inl h) hn
    generalize hp : mark.getD i (-1, -1) = p at hg
    rcases hm.each p (List.mem_of_getElem? hg) with h | ⟨h1, h2⟩
    · subst h; exact absurd (.inr hg) hn
    obtain ⟨a, b⟩ := p
    dsimp only at h1 h2
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_trans h1 h2)
    rcases ho : W.subject s with ⟨o, s1⟩
    obtain ⟨g1, g2, g3, g4⟩ := f2 a b hs hg o s1 ho
    obtain ⟨n1, n2, n3, n4⟩ := m2 a b hs hg o s1 ho
    cases o with
    | str cs e c => exact (g1 rfl).trans (n1 rfl).symm
    | buf bs k n c => cases n
                      · exact (g2 bs k c rfl).trans (n2 bs k c rfl).symm
                      · exact (g3 bs k c rfl).trans (n3 bs k c rfl).symm
    | badbuf c x => exact (g4 (.inl ⟨c, x, rfl⟩)).trans (n4 (.inl ⟨c, x, rfl⟩)).symm
    | other c => exact (g4 (.inr ⟨c, rfl⟩)).trans (n4 (.inr ⟨c, rfl⟩)).symm

theorem names_det {groups : Nat} {n : Int} {s : σ} {R R' : Py Nat × σ}
    (h : (∀ i : Nat, n = i → i < groups → R = (.ok i, s)) ∧
      (n < 0 ∨ (groups : Int) ≤ n → R = (.error (.indexError "no such group"), s)))
    (h' : (∀ i : Nat, n = i → i < groups → R' = (.ok i, s)) ∧
      (n < 0 ∨ (groups : Int) ≤ n → R' = (.error (.indexError "no such group"), s))) : R = R' := by
  by_cases hn : n < 0 ∨ (groups : Int) ≤ n
  · exact (h.2 hn).trans (h'.2 hn).symm
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    exact (h.1 i rfl (by omega)).trans (h'.1 i rfl (by omega)).symm

theorem getindex_unique {f : {σ : Type} → MWorld σ → Nat → Option Ref → EM σ Nat} (hf : GetindexIs f)
    (W : MWorld σ) (groups : Nat) (index : Option Ref) (s : σ) (hg : (groups : Int) ≤ PY_SSIZE_T_MAX) :
    f W groups index s = getindexE W groups index s := by
  obtain ⟨f1, f2⟩ := hf σ W groups index s hg
  obtain ⟨m1, m2⟩ := getindex_is σ W groups index s hg
  cases index with
  | none => exact (f1 rfl).trans (m1 rfl).symm
  | some o =>
    obtain ⟨f3, f4⟩ := f2 o rfl
    obtain ⟨m3, m4⟩ := m2 o rfl
    cases hx : W.isIndex o s with
    | true => exact then_det (f3 hx) (m3 hx) fun n s1 _ h h' => names_det h h'
    | false =>
      cases hl : W.lookup with
      | none => exact ((f4 hx).1 hl).trans ((m4 hx).1 hl).symm
      | some look =>
        refine then_det ((f4 hx).2 look hl) ((m4 hx).2 look hl) fun v s1 _ h h' => ?_
        rcases v with _ | x
        · exact (h.1 (.inl rfl)).trans (h'.1 (.inl rfl)).symm
        · cases hv : W.intVal x with
          | none => exact (h.1 (.inr ⟨x, rfl, hv⟩)).trans (h'.1 (.inr ⟨x, rfl, hv⟩)).symm
          | some n =>
            by_cases hn : n < -2 ^ 63 ∨ 2 ^ 63 ≤ n
            · exact ((h.2 x n rfl hv).1 hn).trans ((h'.2 x n rfl hv).1 hn).symm
            · exact names_det ((h.2 x n rfl hv).2 (by omega) (by omega)) ((h'.2 x n rfl hv).2 (by omega) (by omega))

theorem getslice_unique {f : {σ : Type} → MWorld σ → List (Int × Int) → Option Ref → Ref → EM σ Item} (hf : GetsliceIs f)
    (W : MWorld σ) (mark : List (Int × Int)) (index : Option Ref) (dflt : Ref) (s : σ) :
    f W mark index dflt s = getsliceE W mark index dflt s :=
  then_det (hf σ W mark index dflt s) (getslice_is σ W mark index dflt s) fun _ _ _ h h' => h.trans h'.symm

theorem group_unique {f : {σ : Type} → MWorld σ → List (Int × Int) → List Ref → EM σ GroupOut} (hf : GroupIs f)
    (W : MWorld σ) (mark : List (Int × Int)) (args : List Ref) (s : σ) (hm : MarksOK mark) :
    f W mark args s = groupE W mark args s := by
  obtain ⟨f1, f2, f3⟩ := hf σ W mark args s hm
  obtain ⟨m1, m2, m3⟩ := group_is σ W mark args s hm
  match args with
  | [] => exact then_det (f1 rfl) (m1 rfl) fun _ _ _ h h' => h.trans h'.symm
  | [a] => exact then_det (f2 a rfl) (m2 a rfl) fun _ _ _ h h' => h.trans h'.symm
  | a :: b :: l => exact map_det (f3 (by simp)) (m3 (by simp)) fun _ _ h h' => h.2.trans h'.2.symm

theorem groups_unique {f : {σ : Type} → MWorld σ → List (Int × Int) → Ref → EM σ (List Item)} (hf : GroupsIs f)
    (W : MWorld σ) (mark : List (Int × Int)) (dflt : Ref) (s : σ) (hm : MarksOK mark) :
    f W mark dflt s = groupsE W mark dflt s :=
  map_det (hf σ W mark dflt s hm) (groups_is σ W mark dflt s hm) fun _ _ h h' => h.2.trans h'.2.symm

theorem passes_or (W : MWorld σ) (mark : List (Int × Int)) (dflt : Ref) : ∀ (fuel pos : Nat) (d : Dict) (s : σ),
    ∃ n pos1 d1 s1, Passes W mark dflt n pos d s pos1 d1 s1 ∧ (n = fuel ∨ (n < fuel ∧
      ∀ pos' key hash v s2 d' s3, W.next pos1 s1 = some (pos', key, hash) → getsliceE W mark (some key) dflt s1 = (.ok v, s2) →
        W.insert d1 key hash v s2 ≠ (.ok d', s3)))
  | 0, pos, d, s => ⟨0, pos, d, s, ⟨rfl, rfl, rfl⟩, .inl rfl⟩
  | fuel + 1, pos, d, s => by
    by_cases h : ∃ pos' key hash v s2 d' s3, W.next pos s = some (pos', key, hash) ∧
        getsliceE W mark (some key) dflt s = (.ok v, s2) ∧ W.insert d key hash v s2 = (.ok d', s3)
    · obtain ⟨pos', key, hash, v, s2, d', s3, h1, h2, h3⟩ := h
      obtain ⟨n, pos1, d1, s1, h4, h5⟩ := passes_or W mark dflt fuel pos' d' s3
      refine ⟨n + 1, pos1, d1, s1, ⟨pos', key, hash, v, s2, d', s3, h1, h2, h3, h4⟩, ?_⟩
      rcases h5 with h5 | ⟨h5, h6⟩
      · exact .inl (by rw [h5])
      · exact .inr ⟨by omega, h6⟩
    · exact ⟨0, pos, d, s, ⟨rfl, rfl, rfl⟩, .inr ⟨by omega, fun pos' key hash v s2 d' s3 h1 h2 h3 =>
        h ⟨pos', key, hash, v, s2, d', s3, h1, h2, h3⟩⟩⟩

theorem groupdict_unique {f : {σ : Type} → MWorld σ → Nat → List (Int × Int) → Ref → EM σ Dict} (hf : GroupdictIs f)
    (W : MWorld σ) (fuel : Nat) (mark : List (Int × Int)) (dflt : Ref) (s : σ) :
    f W fuel mark dflt s = groupdictE W fuel mark dflt s := by
  obtain ⟨f1, f2⟩ := hf σ W fuel mark dflt s
  obtain ⟨m1, m2⟩ := groupdict_is σ W fuel mark dflt s
  by_cases hl : W.lookup = none
  · exact (f1 hl).trans (m1 hl).symm
  obtain ⟨n, pos, d, s1, hp, h⟩ := passes_or W mark dflt fuel 0 [] s
  obtain ⟨f3, f4⟩ := f2 hl n pos d s1 hp
  obtain ⟨m3, m4⟩ := m2 hl n pos d s1 hp
  rcases h with h | ⟨h, hno⟩
  · exact (f3 h).trans (m3 h).symm
  · obtain ⟨f5, f6⟩ := f4 h
    obtain ⟨m5, m6⟩ := m4 h
    rcases hx : W.next pos s1 with _ | ⟨pos', key, hash⟩
    · exact (f5 hx).trans (m5 hx).symm
    · refine then_det (f6 pos' key hash hx) (m6 pos' key hash hx) fun v s2 hv h h' => ?_
      rcases hi : W.insert d key hash v s2 with ⟨e | d', s3⟩
      · exact (h e s3 hi).trans (h' e s3 hi).symm
      · exact absurd hi (hno pos' key hash v s2 d' s3 hx hv)

theorem mark_det {α : Type} (W : MWorld σ) (mark : List (Int × Int)) (group : Option Ref) (s : σ) (hm : MarksOK mark)
    {R R' : Py α × σ} {g : Int → Int → α}
    (h : Then (getindexE W mark.length group s) R fun i s => ∀ a b, mark[i]? = some (a, b) → R = (.ok (g a b), s))
    (h' : Then (getindexE W mark.length group s) R' fun i s => ∀ a b, mark[i]? = some (a, b) → R' = (.ok (g a b), s)) :
    R = R' :=
  then_det h h' fun i _ hi h h' =>
    have hg := mark_get (getindex_lt W hm.pos group s _ i hi)
    (h _ _ hg).trans (h' _ _ hg).symm

theorem start_unique {f : {σ : Type} → MWorld σ → List (Int × Int) → Option Ref → EM σ Int} (hf : StartIs f)
    (W : MWorld σ) (mark : List (Int × Int)) (group : Option Ref) (s : σ) (hm : MarksOK mark) :
    f W mark group s = startE W mark group s := mark_det W mark group s hm (hf σ W mark group s hm) (start_is σ W mark group s hm)
theorem end_unique {f : {σ : Type} → MWorld σ → List (Int × Int) → Option Ref → EM σ Int} (hf : EndIs f)
    (W : MWorld σ) (mark : List (Int × Int)) (group : Option Ref) (s : σ) (hm : MarksOK mark) :
    f W mark group s = endE W mark group s := mark_det W mark group s hm (hf σ W mark group s hm) (end_is σ W mark group s hm)
theorem span_unique {f : {σ : Type} → MWorld σ → List (Int × Int) → Option Ref → EM σ (Int × Int)} (hf : SpanIs f)
    (W : MWorld σ) (mark : List (Int × Int)) (group : Option Ref) (s : σ) (hm : MarksOK mark) :
    f W mark group s = spanE W mark group s := mark_det W mark group s hm (hf σ W mark group s hm) (span_is σ W mark group s hm)

/-! ### An ordinary match -/

/-- An ordinary match object at an ordinary time: the subject is a `str` or a buffer with memory that stays as it is (`o`),
and `groupindex` holds `names`, distinct keys without `__index__` with the numbers of groups; looking a key up, iterating
and storing run no user code. -/
structure Plain (W : MWorld σ) (mark : List (Int × Int)) (o : SObj) (names : List (Ref × Nat)) (s : σ) : Prop where
  marks : MarksOK mark
  str : W.strNone = false
  subject : W.subject s = (o, s)
  good : o.isStr = true ∨ ((∃ bs k c, o = .buf bs k false c) ∧ W.release s = s)
  noIndex : ∀ p ∈ names, W.isIndex p.1 s = false
  lookup : ∃ look, W.lookup = some look ∧ ∀ p ∈ names, ∃ v, look p.1 s = (.ok (some v), s) ∧ W.intVal v = some p.2
  small : ∀ p ∈ names, p.2 < mark.length
  next : ∀ i, ∃ h, W.next i s = names[i]?.map fun p => (i + 1, p.1, h)
  distinct : (names.map (·.1)).Nodup
  insert : ∀ d k h v, k ∉ d.map (·.1) → W.insert d k h v s = (.ok (d ++ [(k, v)]), s)

/-- What group `i` is: the slice between its marks, or the default when they are -1. -/
def itemOf (o : SObj) (mark : List (Int × Int)) (dflt : Ref) (i : Nat) : Item :=
  match mark.getD i (-1, -1) with
  | (.ofNat a, .ofNat b) => .val (sliceOf o a b)
  | _ => .obj dflt

/-- What the methods return for an ordinary match (the reading of the documentation). `groups(default)` is one item for
each group from 1 on; `groupdict(default)` has exactly the names of `groupindex`, in its order, each with the item of its
group; both have the default, whatever object it is, for a group that did not take part. For the name of group `i`,
`group(name)` is the item with `None`, and `start`, `end` and `span` are the two marks. -/
def MatchPlain : Prop :=
  ∀ (σ : Type) (W : MWorld σ) (mark : List (Int × Int)) (o : SObj) (names : List (Ref × Nat)) (dflt : Ref) (fuel : Nat) (s : σ),
    Plain W mark o names s → names.length < fuel →
    groupsE W mark dflt s = (.ok ((List.range (mark.length - 1)).map fun i => itemOf o mark dflt (i + 1)), s) ∧
    groupdictE W fuel mark dflt s = (.ok (names.map fun p => (p.1, itemOf o mark dflt p.2)), s) ∧
    ∀ p ∈ names, ∀ a b, mark[p.2]? = some (a, b) →
      groupE W mark [p.1] s = (.ok (.one (itemOf o mark W.none p.2)), s) ∧
      startE W mark (some p.1) s = (.ok a, s) ∧ endE W mark (some p.1) s = (.ok b, s) ∧
      spanE W mark (some p.1) s = (.ok (a, b), s)

theorem plain_item {W : MWorld σ} {mark : List (Int × Int)} {o : SObj} {names : List (Ref × Nat)} {s : σ}
    (h : Plain W mark o names s) (dflt : Ref) (i : Nat) (hi : i < mark.length) :
    getsliceByIndexE W mark i dflt s = (.ok (itemOf o mark dflt i), s) := by
  obtain ⟨m1, m2⟩ := slice_is σ W mark i dflt s h.marks hi
  have hg := mark_get hi
  unfold itemOf
  rcases hp : mark.getD i (-1, -1) with ⟨a, b⟩
  rw [hp] at hg
  rcases h.marks.each _ (List.mem_of_getElem? hg) with he | ⟨h1, h2⟩
  · rw [he] at hg
    cases he
    exact m1 (.inr hg)
  · dsimp only at h1 h2
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h1
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_trans h1 h2)
    obtain ⟨g1, g2, _⟩ := m2 a b h.str hg o s h.subject
    rcases h.good with hs | ⟨⟨bs, k, c, hs⟩, hr⟩
    · exact g1 hs
    · have := g2 bs k c hs
      rw [hr] at this
      exact this

theorem plain_index {W : MWorld σ} {mark : List (Int × Int)} {o : SObj} {names : List (Ref × Nat)} {s : σ}
    (h : Plain W mark o names s) (p : Ref × Nat) (hp : p ∈ names) :
    getindexE W mark.length (some p.1) s = (.ok p.2, s) := by
  obtain ⟨look, hl, hv⟩ := h.lookup
  obtain ⟨v, h1, h2⟩ := hv p hp
  have hs := h.small p hp
  have hm := h.marks.max
  have := (((getindex_is σ W mark.length (some p.1) s hm).2 p.1 rfl).2 (h.noIndex p hp)).2 look hl
  have := (this.2 _ _ h1).2 v p.2 rfl h2
  unfold PY_SSIZE_T_MAX at hm
  exact (this.2 (by omega) (by omega)).1 p.2 rfl hs

theorem allRun_pure {α β : Type} (f : α → EM σ β) (g : α → β) (s : σ) : ∀ (xs : List α), (∀ x ∈ xs, f x s = (.ok (g x), s)) →
    mapE f xs s = (.ok (xs.map g), s)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [mapE, bind_run, h x (by simp), allRun_pure f g s xs (fun y hy => h y (by simp [hy])), pure_run, List.map_cons]

theorem plain_loop {W : MWorld σ} {mark : List (Int × Int)} {o : SObj} {names : List (Ref × Nat)} {s : σ}
    (h : Plain W mark o names s) (dflt : Ref) : ∀ (k i fuel : Nat), i + k = names.length → k < fuel →
    groupdictLoop W mark dflt fuel i ((names.take i).map fun p => (p.1, itemOf o mark dflt p.2)) s =
      (.ok (names.map fun p => (p.1, itemOf o mark dflt p.2)), s)
  | 0, i, fuel + 1, hi, _ => by
    obtain ⟨_, hn⟩ := h.next i
    rw [List.getElem?_eq_none (by omega)] at hn
    simp only [groupdictLoop, bind_run, ask_run, hn, Option.map_none, pure_run]
    rw [List.take_of_length_le (by omega)]
  | k + 1, i, fuel + 1, hi, hf => by
    obtain ⟨hs, hn⟩ := h.next i
    have hlt : i < names.length := by omega
    rw [List.getElem?_eq_getElem hlt] at hn
    have hmem : names[i] ∈ names := List.getElem_mem hlt
    have hnot : names[i].1 ∉ ((names.take i).map fun p => (p.1, itemOf o mark dflt p.2)).map (·.1) := by
      simp only [List.map_map, List.mem_map, Function.comp_apply, not_exists, not_and]
      intro q hq he
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      simp only [List.length_take] at hj
      rw [List.getElem_take] at he
      have := (List.pairwise_iff_getElem.1 h.distinct) j i (by simp; omega) (by simpa using hlt) (by omega)
      simp only [List.getElem_map] at this
      exact this he
    simp only [groupdictLoop, ask_run, hn, Option.map_some, bind_run, getsliceE, plain_index h _ hmem,
      plain_item h dflt _ (h.small _ hmem), h.insert _ _ _ _ hnot]
    have := plain_loop h dflt k (i + 1) fuel (by omega) (by omega)
    rw [List.take_succ_eq_append_getElem hlt, List.map_append] at this
    exact this

theorem matchPlain_proven : MatchPlain := by
  intro σ W mark o names dflt fuel s h hf
  refine ⟨?_, ?_, fun p hp a b hab => ⟨?_, ?_, ?_, ?_⟩⟩
  · unfold groupsE
    rw [range1, mapE_map]
    exact allRun_pure _ _ s _ fun i hi => plain_item h dflt (i + 1) (by simp at hi; omega)
  · obtain ⟨look, hl, _⟩ := h.lookup
    simp only [groupdictE, hl, Option.isNone_some, Bool.false_eq_true, ite_false]
    exact plain_loop h dflt names.length 0 fuel (by omega) hf
  · simp only [groupE, bind_run, getsliceE, plain_index h p hp, plain_item h W.none _ (h.small p hp), pure_run]
  · simp only [startE, bind_run, plain_index h p hp, List.getD, hab, pure_run, Option.getD_some]
  · simp only [endE, bind_run, plain_index h p hp, List.getD, hab, pure_run, Option.getD_some]
  · simp only [spanE, bind_run, plain_index h p hp, List.getD, hab, pure_run, Option.getD_some, pair]

/-! ### The registered statements -/

/-- `match_getindex`, `match_getslice_by_index` and `match_getslice`. -/
def MatchIndexBody : Prop :=
  GetindexIs (fun {_} W => getindexE W) ∧ SliceIs (fun {_} W => getsliceByIndexE W) ∧ GetsliceIs (fun {_} W => getsliceE W)

/-- `group`, `groups` and `groupdict`, and what they give for an ordinary match. -/
def MatchGroupsBody : Prop :=
  GroupIs (fun {_} W => groupE W) ∧ GroupsIs (fun {_} W => groupsE W) ∧ GroupdictIs (fun {_} W => groupdictE W) ∧ MatchPlain

/-- `start`, `end` and `span`. -/
def MatchSpanBody : Prop :=
  StartIs (fun {_} W => startE W) ∧ EndIs (fun {_} W => endE W) ∧ SpanIs (fun {_} W => spanE W)

theorem matchIndexBody_proven : MatchIndexBody := ⟨getindex_is, slice_is, getslice_is⟩
theorem matchGroupsBody_proven : MatchGroupsBody := ⟨group_is, groups_is, groupdict_is, matchPlain_proven⟩
theorem matchSpanBody_proven : MatchSpanBody := ⟨start_is, end_is, span_is⟩

end

end PyLean.TextLibs.Re.Sre.Live
