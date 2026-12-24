import PyLean.Sequences.ArrayCtor

/-!
The rest of `array_new`, `_array_reconstructor` and `array_ass_subscr` (`Modules/arraymodule.c`,
CPython 3.15.2): the `u`/`w` str, tuple and iterator initialisers of `array_new` (:3117-3155,
:3087-3104, :3161-3168), the UTF-16 and UTF-32 decoding of the reconstructor's slow path
(:2465-2484), and the key dispatch of `array_ass_subscr` (:2803-2836).
-/

namespace PyLean.Sequences

open PyLean

set_option linter.unusedSectionVars false

/-! ### `array_ass_subscr`: the key dispatch -/

/-- `array_ass_subscr`, whole body, for every array, key and value (a store or a deletion):
* a key that is neither an index (`PyIndex_Check`) nor a slice raises
  `TypeError("array indices must be integers")` (:2832-2836) whatever the value, before the value
  is looked at (so `a['x'] = 'str'` does not raise the "can only assign array" error);
* an index key whose `__index__` raises raises that exception; a key of any type `t` (an int, an
  int subclass or an `__index__` class) whose value is outside `Py_ssize_t` raises
  `IndexError("cannot fit 't' into an index-sized integer")`, naming the key's own type cut by
  `%.200s` (`PyNumber_AsSsize_t(item, PyExc_IndexError)`, :2804-2807, Objects/abstract.c:1507-1509),
  not `int` nor the type of an `__index__` result, and not `OverflowError`; after `i += len(a)` for a negative `i` (:2808-2809), an index
  outside the array raises `IndexError("array assignment index out of range")` (:2810-2814) for a
  store and a deletion alike, before the value is converted;
* a valid index: a deletion is the one-item slice deletion `start = i, stop = i + 1, step = 1,
  slicelength = 1` (:2815-2821), which removes item `i` when no buffer is exported; a store is the
  typecode's `setitem` of the value (:2823), its error or the array with item `i` replaced;
* a slice key goes to the slice branch (:2825-2831 then :2837-2950) with the value as that branch
  sees it: `del`, an array (with whether it is `a` itself), or a non-array named by its type.
Smoke-tested on 3.15.2: `a['x'] = 1`, `a[1.5] = array('b')`, `del a['x']`, `del a[None]`,
`a['x'] = 'notarray'` raise `TypeError('array indices must be integers')`; an `__index__` raising
`KeyError` raises it for a store and a deletion; `a[2**70] = 5` and `del a[-2**70]` raise the
"cannot fit 'int'" `IndexError`, `a[I(2**100)] = 1` and `del a[J(-2**63-1)]` (`I` an `__index__`
class, `J` an int subclass) "cannot fit 'I'" and "cannot fit 'J'", `I(J(2**100))` "cannot fit 'I'",
a 201-character class name is cut to 200; `a[10] = 'x'` on 3 items the out-of-range `IndexError`. -/
def ArrayAssSubscr : Prop :=
  ∀ (a : Arr) (value : AssValue),
    arrAssSubscr a .other value = .error (.typeError "array indices must be integers") ∧
    (∀ t e, arrAssSubscr a (.index t (.error e)) value = .error e) ∧
    (∀ (t : String) (i : Int), (i < ssizeMin ∨ i > ssizeMax) →
      arrAssSubscr a (.index t (.ok i)) value =
        .error (.indexError s!"cannot fit '{tname200 t}' into an index-sized integer")) ∧
    (∀ (t : String) (i : Int), ssizeMin ≤ i → i ≤ ssizeMax → (i < -(a.items.length : Int) ∨ i ≥ a.items.length) →
      arrAssSubscr a (.index t (.ok i)) value = .error (.indexError "array assignment index out of range")) ∧
    (∀ (t : String) (i : Int), ssizeMin ≤ i → i ≤ ssizeMax → -(a.items.length : Int) ≤ i → i < a.items.length →
      arrAssSubscr a (.index t (.ok i)) .delete =
        arrAssCore a (if i < 0 then i + a.items.length else i)
          ((if i < 0 then i + a.items.length else i) + 1) 1 1 none ∧
      (a.exports = 0 → a.Fits a.items.length →
        (arrAssSubscr a (.index t (.ok i)) .delete).map (·.items) =
          .ok (a.items.eraseIdx (if i < 0 then i + a.items.length else i).toNat)) ∧
      ∀ v o, arrAssSubscr a (.index t (.ok i)) (.obj v o) =
        (tcSetitem a.tc true v).map
          (fun x => { a with items := a.items.set (if i < 0 then i + a.items.length else i).toNat x })) ∧
    (∀ s, arrAssSubscr a (.slice s) .delete = arrAssSlice a s .delete) ∧
    (∀ s v o same, arrAssSubscr a (.slice s) (.obj v (some (o, same))) = arrAssSlice a s (.arr o same)) ∧
    (∀ s v, arrAssSubscr a (.slice s) (.obj v none) = arrAssSlice a s (.other v.typeName))

theorem arrayAssSubscr_proven : ArrayAssSubscr := by
  intro a value
  refine ⟨rfl, fun t e => rfl, fun t i hi => ?_, fun t i h0 h1 hi => ?_, fun t i h0 h1 hl hh => ⟨?_, ?_, ?_⟩,
    fun s => rfl, fun s v o same => rfl, fun s v => rfl⟩
  · have hs : subIndexOf t i =
        .error (.indexError s!"cannot fit '{tname200 t}' into an index-sized integer") := by
      unfold subIndexOf; rw [iteF (by omega)]
    cases value <;> simp [arrAssSubscr, arrAssIndex, hs, bind, Except.bind]
  · have hs : subIndexOf t i = .ok i := by unfold subIndexOf; rw [iteT ⟨h0, h1⟩]
    have hb : (if i < 0 then i + a.items.length else i) < 0 ∨
        (if i < 0 then i + a.items.length else i) ≥ a.items.length := by split <;> omega
    cases value <;> simp only [arrAssSubscr, arrAssIndex, hs, bind, Except.bind, iteT hb] <;> rfl
  · have hs : subIndexOf t i = .ok i := by unfold subIndexOf; rw [iteT ⟨h0, h1⟩]
    have hb : ¬ ((if i < 0 then i + a.items.length else i) < 0 ∨
        (if i < 0 then i + a.items.length else i) ≥ a.items.length) := by split <;> omega
    simp only [arrAssSubscr, arrAssIndex, hs, bind, Except.bind, iteF hb]
  · intro hx hf
    have hs : subIndexOf t i = .ok i := by unfold subIndexOf; rw [iteT ⟨h0, h1⟩]
    have hb : ¬ ((if i < 0 then i + a.items.length else i) < 0 ∨
        (if i < 0 then i + a.items.length else i) ≥ a.items.length) := by split <;> omega
    simp only [arrAssSubscr, arrAssIndex, hs, bind, Except.bind, iteF hb]
    exact arrAssCore_del1 a _ hx (by split <;> omega) (by split <;> omega) hf
  · intro v o
    have hs : subIndexOf t i = .ok i := by unfold subIndexOf; rw [iteT ⟨h0, h1⟩]
    have hb : ¬ ((if i < 0 then i + a.items.length else i) < 0 ∨
        (if i < 0 then i + a.items.length else i) ≥ a.items.length) := by split <;> omega
    simp only [arrAssSubscr, arrAssIndex, hs, bind, Except.bind, iteF hb]
    cases tcSetitem a.tc true v <;> rfl

/-! ### `array_new`: the str, tuple and iterator initialisers -/

theorem arrNewBad_uw (s : String) (i : Init) (h : s = "u" ∨ s = "w") : arrNewBad s i = .ok () := by
  unfold arrNewBad
  rcases h with h | h <;> subst h <;> rfl

theorem arrNewBad_tuple (s : String) (vs : List PyVal) : arrNewBad s (.tuple vs) = .ok () := by
  unfold arrNewBad; split <;> rfl

theorem arrNewBad_iter (s : String) (src : PyIterable PyVal) : arrNewBad s (.iter src) = .ok () := by
  unfold arrNewBad; split <;> rfl

theorem newArr_zero (t : String) (tc : TC) : newArr t tc 0 = .ok ⟨tc, [], 0, false, 0, t⟩ :=
  newArr_ok t tc 0 (fits_zero ⟨tc, [], 0, false, 0, t⟩)

/-- `array_new`'s initialisers that `ArrayNewInit` leaves open, for every type name:
* a str for `w` (:3139-3154): the array holds the str's code points (`PyUnicode_AsUCS4Copy`), its
  buffer the copy, `allocated` the length, the empty str included (a buffer of no items); for `u`
  (:3118-3138, `sizeof(wchar_t) == 4`, so one item per code point): the same for a non-empty str,
  and the empty array without a buffer for the empty str (`n > 0` fails, the copy is freed);
* a tuple, like a list, for every typecode and every length `newarrayobject` accepts: the new
  array of that length (:3072-3085) filled by `setitem` item by item from index 0 (:3087-3104), the
  first refusal raised;
* any other iterable (:3050-3066) is iterated by `array_iter_extend` into the new empty array
  (:3161-3168): the items are stored one by one through `ins1`, so the first item `ins1` refuses
  raises its error, then an exception of the iterator (anything but the end of iteration) is
  raised, and otherwise the array holds the stored items.
Smoke-tested on 3.15.2: `array('w', 'ab')` and `array('u', 'ab')` hold `a b`, `array('w', '')` has a
non-zero `buffer_info()[0]` and `array('u', '')` zero; `array('b', (1, 2, 3))`, `(1, 1000)` raises
`OverflowError('signed char is greater than maximum')`; `array('b', iter([1, 2]))` is `[1, 2]`,
`iter([1, 1000])` raises the same `OverflowError`, a generator yielding 1 and raising `KeyError`
raises it. -/
def ArrayNewPaths : Prop :=
  ∀ (t : String),
    (∀ cps : List Nat, arrNew t "w" (.str cps) =
      .ok ⟨.w, cps.map (fun c : Nat => (c : Int)), cps.length, true, 0, t⟩) ∧
    (∀ cps : List Nat, arrNew t "u" (.str cps) =
      .ok (if cps = [] then ⟨.u, [], 0, false, 0, t⟩
        else ⟨.u, cps.map (fun c : Nat => (c : Int)), cps.length, true, 0, t⟩)) ∧
    ∀ tc : TC,
      (∀ vs : List PyVal, (vs.length : Int) ≤ ssizeMax / tc.itemsize →
        arrNew t tc.code (.tuple vs) = (vs.mapM (tcSetitem tc true)).map
          (fun xs => ⟨tc, xs, vs.length, decide ((vs.length : Int) > 0), 0, t⟩) ∧
        arrNew t tc.code (.list vs) = (vs.mapM (tcSetitem tc true)).map
          (fun xs => ⟨tc, xs, vs.length, decide ((vs.length : Int) > 0), 0, t⟩)) ∧
      (∀ xs e, arrNew t tc.code (.iter (.iter xs e)) =
        match arrIterExtend ⟨tc, [], 0, false, 0, t⟩ (.iter xs e) with
        | (b, none) => .ok b
        | (_, some err) => .error err) ∧
      (∀ xs e, (xs.length : Int) ≤ ssizeMax / tc.itemsize →
        (∀ err, (storeAllS tc xs).2 = some err → arrNew t tc.code (.iter (.iter xs e)) = .error err) ∧
        ((storeAllS tc xs).2 = none → ∀ err, e = some err → err ≠ .stopIteration →
          arrNew t tc.code (.iter (.iter xs e)) = .error err) ∧
        ((storeAllS tc xs).2 = none → (e = none ∨ e = some .stopIteration) →
          ∃ b, arrNew t tc.code (.iter (.iter xs e)) = .ok b ∧ b.items = (storeAllS tc xs).1 ∧
            b.tc = tc ∧ b.tname = t))

theorem arrNew_iter (t : String) (tc : TC) (xs : List PyVal) (e : Option PyExc) :
    arrNew t tc.code (.iter (.iter xs e)) =
      match arrIterExtend ⟨tc, [], 0, false, 0, t⟩ (.iter xs e) with
      | (b, none) => .ok b
      | (_, some err) => .error err := by
  unfold arrNew
  simp only [arrNewBad_iter, find_code, Option.isSome_some, ite_true, newArr_zero]
  cases arrIterExtend ⟨tc, [], 0, false, 0, t⟩ (.iter xs e) with
  | mk b r => cases r <;> rfl

theorem arrIns1S_keeps (a : Arr) (w : Int) (v : PyVal) :
    (arrIns1S a w v).1.tc = a.tc ∧ (arrIns1S a w v).1.tname = a.tname := by
  unfold arrIns1S
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · next a1 hr =>
      have k := arrResize_keeps a a1 _ hr
      split
      · exact k
      · split
        · exact k
        · exact k

theorem arrIterItems_keeps : ∀ (ys : List PyVal) (a : Arr),
    (arrIterItems a ys).1.tc = a.tc ∧ (arrIterItems a ys).1.tname = a.tname
  | [], a => ⟨rfl, rfl⟩
  | y :: ys, a => by
    have k := arrIns1S_keeps a a.items.length y
    simp only [arrIterItems]
    cases h : arrIns1S a a.items.length y with
    | mk a' r =>
      rw [h] at k
      cases r with
      | none =>
        obtain ⟨h1, h2⟩ := arrIterItems_keeps ys a'
        exact ⟨h1.trans k.1, h2.trans k.2⟩
      | some e => exact k

theorem arrayNewPaths_proven : ArrayNewPaths := by
  intro t
  have hw : TC.all.find? (fun x => x.code == "w") = some .w := find_code .w
  have hu : TC.all.find? (fun x => x.code == "u") = some .u := find_code .u
  refine ⟨fun cps => ?_, fun cps => ?_, fun tc => ⟨fun vs hf => ⟨?_, ?_⟩, fun xs e => arrNew_iter t tc xs e,
    fun xs e hf => ?_⟩⟩
  · unfold arrNew
    rw [arrNewBad_uw "w" _ (Or.inr rfl)]
    simp only [hw, Option.isSome_none, Bool.false_eq_true, ite_false, newArr_zero]
    rfl
  · unfold arrNew
    rw [arrNewBad_uw "u" _ (Or.inl rfl)]
    simp only [hu, Option.isSome_none, Bool.false_eq_true, ite_false, newArr_zero]
    cases cps with
    | nil => rfl
    | cons c cs => rfl
  · unfold arrNew
    simp only [arrNewBad_tuple, find_code, Option.isSome_none, Bool.false_eq_true, ite_false,
      newArr_ok t tc vs.length hf]
    cases vs.mapM (tcSetitem tc true) <;> rfl
  · unfold arrNew
    simp only [arrNewBad_list, find_code, Option.isSome_none, Bool.false_eq_true, ite_false,
      newArr_ok t tc vs.length hf]
    cases vs.mapM (tcSetitem tc true) <;> rfl
  · let a0 : Arr := ⟨tc, [], 0, false, 0, t⟩
    have hspec := arrIterItems_spec xs a0 rfl (by simpa [a0, Arr.Fits] using hf)
    have htc := arrIterItems_keeps xs a0
    rw [arrNew_iter]
    refine ⟨fun err he => ?_, fun hn err he hne => ?_, fun hn he => ?_⟩
    · simp only [arrIterExtend]
      cases h : arrIterItems a0 xs with
      | mk b r =>
        rw [h] at hspec
        have hr : r = some err := hspec.2.trans he
        subst hr
        rfl
    · simp only [arrIterExtend]
      cases h : arrIterItems a0 xs with
      | mk b r =>
        rw [h] at hspec
        have hr : r = none := hspec.2.trans hn
        subst hr he
        cases err with
        | stopIteration => exact absurd rfl hne
        | _ => rfl
    · simp only [arrIterExtend]
      cases h : arrIterItems a0 xs with
      | mk b r =>
        rw [h] at hspec htc
        have hr : r = none := hspec.2.trans hn
        subst hr
        refine ⟨b, ?_, by simpa [a0] using hspec.1, htc.1, htc.2⟩
        rcases he with he | he <;> subst he <;> rfl

/-! ### UTF decoding in the slow path of `_array_reconstructor` -/

/-- The two bytes of a UTF-16 code unit, little- or big-endian. -/
def u16Bytes (big : Bool) (u : Nat) : List Nat :=
  if big then [u / 256 % 256, u % 256] else [u % 256, u / 256 % 256]

/-- The UTF-16 code units of a code point below `0x110000`. -/
def utf16Of (c : Nat) : List Nat :=
  if c < 65536 then [c] else [55296 + (c - 65536) / 1024, 56320 + (c - 65536) % 1024]

/-- `s.encode('utf-16-le')` / `'utf-16-be'` of the code points `cps` (no byte order mark). -/
def utf16Bytes (big : Bool) (cps : List Nat) : List Nat :=
  (cps.flatMap utf16Of).flatMap (u16Bytes big)

/-- The four bytes of a 32-bit unit, little- or big-endian. -/
def u32Bytes (big : Bool) (c : Nat) : List Nat :=
  if big then [c / 16777216 % 256, c / 65536 % 256, c / 256 % 256, c % 256]
  else [c % 256, c / 256 % 256, c / 65536 % 256, c / 16777216 % 256]

/-- The 32-bit units `ds` as bytes (`s.encode('utf-32-le')` / `'utf-32-be'` when they are the code
points of `s`). -/
def utf32Bytes (big : Bool) (ds : List Nat) : List Nat := ds.flatMap (u32Bytes big)

/-- Unicode scalar values: below `0x110000`, no surrogate. -/
def Scalars (cps : List Nat) : Prop := ∀ c ∈ cps, c ≤ 1114111 ∧ ¬ (55296 ≤ c ∧ c ≤ 57343)

theorem chunks_flatMap_const (f : Nat → List Nat) (n : Nat) (hn : 0 < n) (hf : ∀ x, (f x).length = n) :
    ∀ (xs : List Nat) (fuel : Nat), xs.length ≤ fuel → chunks n (xs.flatMap f) fuel = xs.map f
  | [], fuel, _ => by cases fuel <;> rfl
  | x :: xs, 0, h => by simp at h
  | x :: xs, fuel + 1, h => by
    simp only [chunks, List.flatMap_cons, List.map_cons]
    have hl := hf x
    have hne : (f x ++ xs.flatMap f).isEmpty = false := by
      apply List.isEmpty_eq_false_iff.mpr
      intro he
      have := congrArg List.length he
      simp only [List.length_append, List.length_nil] at this
      omega
    rw [hne]
    simp only [Bool.false_eq_true, ite_false]
    rw [← hl, List.take_left', List.drop_left', hl,
      chunks_flatMap_const f n hn hf xs fuel (by simp at h; omega)]
    all_goals rfl

theorem length_flatMap_const (f : Nat → List Nat) (n : Nat) (hf : ∀ x, (f x).length = n) :
    ∀ xs : List Nat, (xs.flatMap f).length = xs.length * n
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, hf, length_flatMap_const f n hf xs,
      List.length_cons]
    rw [Nat.add_mul]; omega

theorem length_u16Bytes (big : Bool) (u : Nat) : (u16Bytes big u).length = 2 := by
  unfold u16Bytes; split <;> rfl

theorem length_u32Bytes (big : Bool) (u : Nat) : (u32Bytes big u).length = 4 := by
  unfold u32Bytes; split <;> rfl

theorem units16 (big : Bool) (us : List Nat) (h : ∀ u ∈ us, u < 65536) :
    ((us.flatMap (u16Bytes big)).length = us.length * 2) ∧
    (chunks 2 (us.flatMap (u16Bytes big)) (us.flatMap (u16Bytes big)).length).map
      (fun c => leValue (if big then c.reverse else c)) = us := by
  have hl := length_flatMap_const (u16Bytes big) 2 (length_u16Bytes big) us
  refine ⟨hl, ?_⟩
  rw [chunks_flatMap_const (u16Bytes big) 2 (by decide) (length_u16Bytes big) us _ (by omega),
    List.map_map]
  conv => rhs; rw [← List.map_id us]
  apply List.map_congr_left
  intro u hu
  have := h u hu
  cases big <;> simp [u16Bytes, leValue] <;> omega

theorem units32 (big : Bool) (ds : List Nat) (h : ∀ d ∈ ds, d < 4294967296) :
    ((utf32Bytes big ds).length = ds.length * 4) ∧ utf32Units (utf32Bytes big ds) big = ds := by
  have hl := length_flatMap_const (u32Bytes big) 4 (length_u32Bytes big) ds
  refine ⟨hl, ?_⟩
  unfold utf32Units utf32Bytes
  rw [chunks_flatMap_const (u32Bytes big) 4 (by decide) (length_u32Bytes big) ds _ (by omega),
    List.map_map]
  conv => rhs; rw [← List.map_id ds]
  apply List.map_congr_left
  intro d hd
  have := h d hd
  cases big <;> simp [u32Bytes, leValue] <;> omega

theorem decodeUTF16_eq (big : Bool) (us : List Nat) (h : ∀ u ∈ us, u < 65536) :
    decodeUTF16 (us.flatMap (u16Bytes big)) big = decodeUTF16.go us (us.length + 1) := by
  obtain ⟨hl, hu⟩ := units16 big us h
  unfold decodeUTF16
  rw [iteF (by omega)]
  simp only
  rw [hu]

theorem utf16Of_lt (c : Nat) (hc : c ≤ 1114111) : ∀ u ∈ utf16Of c, u < 65536 := by
  intro u hu
  unfold utf16Of at hu
  split at hu <;> simp at hu <;> omega

theorem length_utf16 (cps : List Nat) : cps.length ≤ (cps.flatMap utf16Of).length := by
  induction cps with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (utf16Of c).length := by unfold utf16Of; split <;> simp
    omega

theorem go_cons (u : Nat) (us : List Nat) (fuel : Nat) :
    decodeUTF16.go (u :: us) (fuel + 1) =
      if u < 55296 ∨ u > 57343 then
        match decodeUTF16.go us fuel with
        | .ok r => .ok (u :: r)
        | e => e
      else if u ≥ 56320 then .error (.named "UnicodeDecodeError" "~illegal encoding")
      else
        match us with
        | v :: rest =>
          if 56320 ≤ v ∧ v ≤ 57343 then
            match decodeUTF16.go rest fuel with
            | .ok r => .ok ((65536 + (u - 55296) * 1024 + (v - 56320)) :: r)
            | e => e
          else .error (.named "UnicodeDecodeError" "~illegal UTF-16 surrogate")
        | [] => .error (.named "UnicodeDecodeError" "~unexpected end of data") := by
  cases us with
  | nil =>
    show decodeUTF16.go [u] (Nat.succ fuel) = _
    rw [decodeUTF16.go.eq_4]
    rfl
  | cons v rest =>
    show decodeUTF16.go (u :: v :: rest) (Nat.succ fuel) = _
    rw [decodeUTF16.go.eq_3]
    rfl

/-- The decoding loop over the units of scalar values, then anything: the values, then what the
loop makes of the rest. -/
theorem go_append (tail : List Nat) (k : Nat) :
    ∀ cps : List Nat, Scalars cps →
      decodeUTF16.go (cps.flatMap utf16Of ++ tail) (k + cps.length) =
        match decodeUTF16.go tail k with
        | .ok r => .ok (cps ++ r)
        | .error e => .error e
  | [], _ => by
    show decodeUTF16.go tail k = _
    cases decodeUTF16.go tail k <;> rfl
  | c :: cs, hv => by
    have hc := hv c (by simp)
    have ih := go_append tail k cs (fun x hx => hv x (by simp [hx]))
    simp only [List.flatMap_cons, List.length_cons, List.append_assoc]
    rw [show k + (cs.length + 1) = (k + cs.length) + 1 by omega]
    by_cases hlt : c < 65536
    · rw [show utf16Of c = [c] by unfold utf16Of; rw [iteT hlt]]
      try simp only [List.singleton_append]
      rw [go_cons]
      rw [iteT (show c < 55296 ∨ c > 57343 by omega), ih]
      cases decodeUTF16.go tail k <;> rfl
    · rw [show utf16Of c = [55296 + (c - 65536) / 1024, 56320 + (c - 65536) % 1024] by
        unfold utf16Of; rw [iteF hlt]]
      try simp only [List.cons_append, List.nil_append]
      rw [go_cons]
      rw [iteF (by omega), iteF (by omega)]
      simp only
      rw [iteT (by omega), ih]
      cases decodeUTF16.go tail k <;> simp <;> omega

theorem decodeUTF16_append (big : Bool) (cps tail : List Nat) (hv : Scalars cps)
    (ht : ∀ u ∈ tail, u < 65536) :
    decodeUTF16 ((cps.flatMap utf16Of ++ tail).flatMap (u16Bytes big)) big =
      match decodeUTF16.go tail ((cps.flatMap utf16Of).length + tail.length + 1 - cps.length) with
      | .ok r => .ok (cps ++ r)
      | .error e => .error e := by
  have hall : ∀ u ∈ cps.flatMap utf16Of ++ tail, u < 65536 := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨c, hc, hu⟩ := List.mem_flatMap.mp hu
      exact utf16Of_lt c (hv c hc).1 u hu
    · exact ht u hu
  rw [decodeUTF16_eq big _ hall, ← go_append tail _ cps hv]
  have := length_utf16 cps
  congr 1
  simp only [List.length_append]
  omega

theorem go_nil (k : Nat) : decodeUTF16.go [] k = .ok [] := by cases k <;> rfl

theorem decodeUTF16_scalars (big : Bool) (cps : List Nat) (hv : Scalars cps) :
    decodeUTF16 (utf16Bytes big cps) big = .ok cps := by
  have := decodeUTF16_append big cps [] hv (by simp)
  simp only [List.append_nil, go_nil] at this
  unfold utf16Bytes
  rw [this]

theorem decodeUTF32_eq (big : Bool) (ds : List Nat) (h : ∀ d ∈ ds, d < 4294967296) :
    decodeUTF32 (utf32Bytes big ds) big =
      if ds.any (fun u => decide (u > 1114111 ∨ (55296 ≤ u ∧ u ≤ 57343))) then
        .error (.named "UnicodeDecodeError" "~bad code point")
      else .ok ds := by
  obtain ⟨hl, hu⟩ := units32 big ds h
  unfold decodeUTF32
  rw [iteF (by omega), hu]

/-- `mformatConvert` for the UTF rows, and the length check, through `reconstructImpl`. -/
theorem reconstruct_slow (env : NewEnv) (n : String) (tc : TC) (m : Int) (bs : List Nat)
    (h0 : 0 ≤ m) (h1 : m ≤ 27) (hne : m ≠ mformatOf tc) (hl : bs.length % (mformatDescr m).1 = 0) :
    reconstructImpl env (.type n true) tc.code m (.bytes bs) =
      match mformatConvert tc tc.code m bs with
      | .error e => .error e
      | .ok (s, conv) => makeArray env n s conv := by
  have hA : ¬ (m < 0 ∨ m > 27) := by omega
  have hB : ¬ (m = mformatOf tc ∨ m = -1) := by omega
  simp only [reconstructImpl, find_code, hA, hB, ite_false, reconstructBytes]
  rw [iteF (by omega)]
  rcases mformatConvert tc tc.code m bs with e | ⟨s, conv⟩ <;> rfl

theorem mformat_ne_utf (tc : TC) : mformatOf tc ≠ 18 ∧ mformatOf tc ≠ 19 ∧ mformatOf tc ≠ 21 := by
  cases tc <;> decide

/-- The UTF rows of the reconstructor's slow path (arraymodule.c:2465-2484), for every
audit/warning environment, array subtype, typecode and str:
* `UTF16_LE`/`UTF16_BE` (18, 19; never a typecode's own code here) decode the bytes with
  `PyUnicode_DecodeUTF16` in the row's byte order (`byteorder` -1 or 1, so a byte order mark is a
  character), surrogate pairs included: `s.encode('utf-16-le'/'utf-16-be')` gives `make_array` the
  str `s`, for every scalar-value `s` whose encoding passes the length check of the row size 4
  (:2350-2354); after the units of such an `s`, a lone low surrogate, a high surrogate at the end,
  or a high surrogate followed by anything but a low one raises `UnicodeDecodeError`;
* `UTF32_BE` (21) and `UTF32_LE` (20, when it is not the typecode's own code, so not for `u`/`w`)
  decode with `PyUnicode_DecodeUTF32`: the code points of `s` give `make_array` the str `s` (row
  size 8), and a unit above `0x10FFFF` or in the surrogate range anywhere raises
  `UnicodeDecodeError`;
* `make_array` then runs `array_new` with the str: with the audit hook passing, `w` gets an array
  of the code points and a typecode other than `u`/`w` raises
  `TypeError("cannot use a str to initialize an array with typecode 'T'")`.
Smoke-tested on 3.15.2: `(array, 'w', 18, 'ab'.encode('utf-16-le'))` and `(array, 'w', 19,
'ab'.encode('utf-16-be'))` give `array('w', 'ab')`; an astral character through 18 rebuilds;
`'\ufeffx'` keeps the mark; `(array, 'b', 18, ...)` raises the str `TypeError`; `b'\x00\xdca\x00'`
('illegal encoding'), `b'a\x00\x00\xd8'` ('unexpected end of data') and `b'\x00\xd8a\x00'`
('illegal UTF-16 surrogate') raise `UnicodeDecodeError`; `(array, 'w', 21, 'ab'.encode('utf-32-be'))`
gives `array('w', 'ab')`, a unit `0x110000` or `0xD800` raises `UnicodeDecodeError`. -/
def ArrayReconstructUTFDecode : Prop :=
  ∀ (env : NewEnv) (n : String) (tc : TC) (big : Bool) (cps : List Nat), Scalars cps →
    ((utf16Bytes big cps).length % 4 = 0 →
      reconstructImpl env (.type n true) tc.code (if big then 19 else 18) (.bytes (utf16Bytes big cps)) =
        makeArray env n tc.code (.str cps)) ∧
    (∀ u rest, 56320 ≤ u → u ≤ 57343 → (∀ x ∈ rest, x < 65536) →
      ((cps.flatMap utf16Of ++ u :: rest).flatMap (u16Bytes big)).length % 4 = 0 →
      ∃ m, reconstructImpl env (.type n true) tc.code (if big then 19 else 18)
        (.bytes ((cps.flatMap utf16Of ++ u :: rest).flatMap (u16Bytes big))) = .error (.named "UnicodeDecodeError" m)) ∧
    (∀ u rest, 55296 ≤ u → u < 56320 → (∀ x ∈ rest, x < 65536) →
      (rest = [] ∨ ∃ v r, rest = v :: r ∧ ¬ (56320 ≤ v ∧ v ≤ 57343)) →
      ((cps.flatMap utf16Of ++ u :: rest).flatMap (u16Bytes big)).length % 4 = 0 →
      ∃ m, reconstructImpl env (.type n true) tc.code (if big then 19 else 18)
        (.bytes ((cps.flatMap utf16Of ++ u :: rest).flatMap (u16Bytes big))) = .error (.named "UnicodeDecodeError" m)) ∧
    ((big = true ∨ mformatOf tc ≠ 20) → (utf32Bytes big cps).length % 8 = 0 →
      reconstructImpl env (.type n true) tc.code (if big then 21 else 20) (.bytes (utf32Bytes big cps)) =
        makeArray env n tc.code (.str cps)) ∧
    (∀ ds : List Nat, (∀ d ∈ ds, d < 4294967296) → (∃ d ∈ ds, d > 1114111 ∨ (55296 ≤ d ∧ d ≤ 57343)) →
      (big = true ∨ mformatOf tc ≠ 20) → (utf32Bytes big ds).length % 8 = 0 →
      reconstructImpl env (.type n true) tc.code (if big then 21 else 20) (.bytes (utf32Bytes big ds)) =
        .error (.named "UnicodeDecodeError" "~bad code point")) ∧
    (env.audit = .ok () → makeArray env n "w" (.str cps) =
      .ok ⟨.w, cps.map (fun c : Nat => (c : Int)), cps.length, true, 0, n⟩) ∧
    (env.audit = .ok () → tc ≠ .u → tc ≠ .w → makeArray env n tc.code (.str cps) =
      .error (.typeError s!"cannot use a str to initialize an array with typecode '{tc.code}'"))

theorem arrayReconstructUTFDecode_proven : ArrayReconstructUTFDecode := by
  intro env n tc big cps hv
  obtain ⟨h18, h19, h21⟩ := mformat_ne_utf tc
  have hm16 : ∀ bs : List Nat, bs.length % 4 = 0 →
      reconstructImpl env (.type n true) tc.code (if big then 19 else 18) (.bytes bs) =
        match decodeUTF16 bs big with
        | .error e => .error e
        | .ok s => makeArray env n tc.code (.str s) := by
    intro bs hl
    rw [reconstruct_slow env n tc _ bs (by split <;> omega) (by split <;> omega)
      (by split <;> omega) (by cases big <;> simpa [mformatDescr] using hl)]
    unfold mformatConvert
    cases big <;> simp only [mformatDescr, Bool.false_eq_true, ite_false, ite_true] <;>
      (simp only [Int.reduceEq, or_self, ite_false, or_false, false_or, ite_true, decide_true,
        decide_false, Bool.false_eq_true]) <;> (cases decodeUTF16 bs _ <;> rfl)
  have hm32 : ∀ bs : List Nat, (big = true ∨ mformatOf tc ≠ 20) → bs.length % 8 = 0 →
      reconstructImpl env (.type n true) tc.code (if big then 21 else 20) (.bytes bs) =
        match decodeUTF32 bs big with
        | .error e => .error e
        | .ok s => makeArray env n tc.code (.str s) := by
    intro bs hb hl
    rw [reconstruct_slow env n tc _ bs (by split <;> omega) (by split <;> omega)
      (by cases big <;> simp_all <;> omega) (by cases big <;> simpa [mformatDescr] using hl)]
    unfold mformatConvert
    cases big <;> simp only [mformatDescr, Bool.false_eq_true, ite_false, ite_true] <;>
      (simp only [Int.reduceEq, or_self, ite_false, or_false, false_or, ite_true, decide_true,
        decide_false, Bool.false_eq_true]) <;> (cases decodeUTF32 bs _ <;> rfl)
  have hlt16 : ∀ x ∈ cps.flatMap utf16Of, x < 65536 := by
    intro u hu
    obtain ⟨c, hc, hu⟩ := List.mem_flatMap.mp hu
    exact utf16Of_lt c (hv c hc).1 u hu
  refine ⟨fun hl => ?_, fun u rest hu0 hu1 hr hl => ?_, fun u rest hu0 hu1 hr hk hl => ?_,
    fun hb hl => ?_, fun ds hd hbad hb hl => ?_, fun ha => ?_, fun ha hnu hnw => ?_⟩
  · rw [hm16 _ hl, decodeUTF16_scalars big cps hv]
  · rw [hm16 _ hl, decodeUTF16_append big cps (u :: rest) hv (by
      intro x hx; rcases List.mem_cons.mp hx with h | h
      · omega
      · exact hr x h)]
    have hlen := length_utf16 cps
    rw [show (cps.flatMap utf16Of).length + (u :: rest).length + 1 - cps.length =
      ((cps.flatMap utf16Of).length + rest.length + 1 - cps.length) + 1 by
        simp only [List.length_cons]; omega]
    rw [go_cons, iteF (by omega), iteT (by omega)]
    exact ⟨_, rfl⟩
  · rw [hm16 _ hl, decodeUTF16_append big cps (u :: rest) hv (by
      intro x hx; rcases List.mem_cons.mp hx with h | h
      · omega
      · exact hr x h)]
    have hlen := length_utf16 cps
    rw [show (cps.flatMap utf16Of).length + (u :: rest).length + 1 - cps.length =
      ((cps.flatMap utf16Of).length + rest.length + 1 - cps.length) + 1 by
        simp only [List.length_cons]; omega]
    rcases hk with hk | ⟨v, r, hk, hv'⟩
    · subst hk
      rw [go_cons, iteF (by omega), iteF (by omega)]
      exact ⟨_, rfl⟩
    · subst hk
      rw [go_cons, iteF (by omega), iteF (by omega)]
      simp only
      rw [iteF hv']
      exact ⟨_, rfl⟩
  · have hcl : ∀ d ∈ cps, d < 4294967296 := fun d hd => by have := (hv d hd).1; omega
    rw [hm32 _ hb hl, decodeUTF32_eq big cps hcl]
    have : cps.any (fun u => decide (u > 1114111 ∨ (55296 ≤ u ∧ u ≤ 57343))) = false := by
      rw [List.any_eq_false]
      intro c hc
      have := hv c hc
      simp only [decide_eq_true_eq]
      omega
    rw [this]
    rfl
  · rw [hm32 _ hb hl, decodeUTF32_eq big ds hd]
    have : ds.any (fun u => decide (u > 1114111 ∨ (55296 ≤ u ∧ u ≤ 57343))) = true := by
      rw [List.any_eq_true]
      obtain ⟨d, hdm, hdb⟩ := hbad
      exact ⟨d, hdm, by simpa using hdb⟩
    rw [this]
    rfl
  · show makeArray env n TC.w.code (.str cps) = _
    rw [makeArray_quiet env n .w _ ha (by intro h; cases h)]
    exact (arrayNewPaths_proven n).1 cps
  · rw [makeArray_quiet env n tc _ ha (by intro h; exact absurd h hnu)]
    exact (arrayNewInit_proven n tc.code).1 (by cases tc <;> simp_all [TC.code])
      (by cases tc <;> simp_all [TC.code]) cps

end PyLean.Sequences
