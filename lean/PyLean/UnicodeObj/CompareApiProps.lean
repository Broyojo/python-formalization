import PyLean.UnicodeObj.CompareApi
import PyLean.UnicodeObj.SearchApiProps

/-!
Whole-body properties of `unicode_compare`, `unicode_eq`, `_PyUnicode_Equal`, `PyUnicode_Equal`,
`PyUnicode_Compare`, `PyUnicode_RichCompare`, `PyUnicode_Contains` and
`_PyUnicode_EqualToASCIIString`: for every pair of objects (strings of every kind, `str` subclass
instances, other objects), the byte-level `memcmp`/`wmemcmp`/`COMPARE` dispatch computes the
order by code point (`ObjectKinds.unicodeCompare`) and equality of the code points.
-/

namespace PyLean.UnicodeObj.CmpApi

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.SrchApi
open PyLean.StrSearch (findL optOff optIdx Occ)

/-! ## `cmpZ` -/

theorem cmpZ_val {a b : List Int} {c : Int} (h : cmpZ a b = some c) : c = -1 ∨ c = 1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [cmpZ] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [cmpZ] at h
    | cons y ys =>
      simp only [cmpZ] at h
      split at h
      · exact ih h
      · cases h; split <;> simp

theorem cmpZ_take (a b : List Int) (n : Nat) (h : a.length ≤ n ∨ b.length ≤ n) :
    cmpZ (a.take n) (b.take n) = cmpZ a b := by
  induction a generalizing b n with
  | nil => simp [cmpZ]
  | cons x xs ih =>
    cases b with
    | nil => simp [cmpZ]
    | cons y ys =>
      cases n with
      | zero => simp at h
      | succ k =>
        simp only [List.take_succ_cons, cmpZ]
        rw [ih ys k (by simp at h; omega)]

theorem cmpZ_eq_none {a b : List Int} (hl : a.length = b.length) : cmpZ a b = none ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [cmpZ]
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [cmpZ, List.cons.injEq]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      by_cases hxy : x = y
      · simp [hxy, ih hl]
      · simp [hxy]

/-- The order by code point, computed by `cmpZ` over the whole lists and the length tie-break. -/
theorem cmpZ_lex (a b : List Nat) :
    (match cmpZ (a.map Int.ofNat) (b.map Int.ofNat) with
      | some c => c
      | none => if a.length = b.length then 0 else if a.length < b.length then -1 else 1) =
    unicodeCompare a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [cmpZ, unicodeCompare]
  | cons x xs ih =>
    cases b with
    | nil => simp [cmpZ, unicodeCompare]
    | cons y ys =>
      have := ih ys
      simp only [List.map_cons, cmpZ, unicodeCompare, List.length_cons, Nat.add_right_cancel_iff,
        Nat.add_lt_add_iff_right]
      by_cases hxy : x = y
      · subst hxy; simpa using this
      · have h1 : ¬ (Int.ofNat x = Int.ofNat y) := fun e => hxy (Int.ofNat.inj e)
        simp only [h1, hxy, ↓reduceIte]
        by_cases hl : x < y
        · have : Int.ofNat x < Int.ofNat y := by simpa using hl
          simp [this, hl]
        · have : ¬ Int.ofNat x < Int.ofNat y := by simpa using hl
          simp [this, hl]

/-! ## Bytes -/

theorem length_leBytes (n x : Nat) : (leBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

theorem leBytes_inj (n : Nat) : ∀ x y : Nat, x < 256 ^ n → y < 256 ^ n →
    leBytes n x = leBytes n y → x = y := by
  induction n with
  | zero => intro x y hx hy _; simp at hx hy; omega
  | succ k ih =>
    intro x y hx hy h
    simp only [leBytes, List.cons.injEq] at h
    have hx' : x / 256 < 256 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at hx; exact hx
    have hy' : y / 256 < 256 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at hy; exact hy
    have := ih _ _ hx' hy' h.2
    have e1 := Nat.div_add_mod x 256
    have e2 := Nat.div_add_mod y 256
    omega

theorem pow_eight (w : Nat) : 2 ^ (8 * w) = 256 ^ w := by
  rw [Nat.pow_mul]

theorem flatMap_leBytes_inj (w : Nat) : ∀ a b : List Nat, a.length = b.length →
    (∀ x ∈ a, x < 256 ^ w) → (∀ x ∈ b, x < 256 ^ w) →
    a.flatMap (leBytes w) = b.flatMap (leBytes w) → a = b := by
  intro a
  induction a with
  | nil => intro b hl _ _ _; cases b <;> simp_all
  | cons x xs ih =>
    intro b hl ha hb h
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      have hlen : (leBytes w x).length = (leBytes w y).length := by simp [length_leBytes]
      obtain ⟨h1, h2⟩ := List.append_inj h hlen
      have hxy := leBytes_inj w x y (ha x (by simp)) (hb y (by simp)) h1
      subst hxy
      congr 1
      exact ih ys (by simpa using hl) (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) h2

theorem length_flatMap_leBytes (w : Nat) (s : List Nat) :
    (s.flatMap (leBytes w)).length = s.length * w := by
  induction s with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, length_leBytes, ih, Nat.add_mul, Nat.add_comm]

theorem length_dataBytes (s : Str) : (dataBytes s).length = s.length * kindWidth s :=
  length_flatMap_leBytes _ _

theorem map_ofNat_inj {a b : List Nat} (h : a.map Int.ofNat = b.map Int.ofNat) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Int.ofNat.inj h.1, ih h.2]

/-- `memcmp` of two buffers of exactly `n` bytes is 0 exactly when they are equal. -/
theorem memcmp_zero_iff {a b : List Nat} {n : Nat} (ha : a.length = n) (hb : b.length = n) :
    memcmp a b n = 0 ↔ a = b := by
  unfold memcmp
  rw [show a.take n = a by rw [← ha]; exact List.take_length,
    show b.take n = b by rw [← hb]; exact List.take_length]
  have hl : (a.map Int.ofNat).length = (b.map Int.ofNat).length := by
    rw [List.length_map, List.length_map]; omega
  cases hc : cmpZ (a.map Int.ofNat) (b.map Int.ofNat) with
  | none =>
    simp only [true_iff]
    exact map_ofNat_inj ((cmpZ_eq_none hl).1 hc)
  | some c =>
    have hne : a.map Int.ofNat ≠ b.map Int.ofNat := fun e => by
      rw [(cmpZ_eq_none hl).2 e] at hc; cases hc
    have hc' := cmpZ_val hc
    constructor
    · intro h; simp only at h; omega
    · intro h; subst h; exact absurd rfl hne

theorem fit_256 {s : Str} (hs : Str.Valid s) : ∀ x ∈ s, x < 256 ^ kindWidth s :=
  fun x hx => by rw [← pow_eight]; exact mem_lt_kindWidth hs hx

theorem dataBytes_one {s : Str} (hs : Str.Valid s) (h1 : kindWidth s = 1) : dataBytes s = s := by
  have hfit : ∀ x ∈ s, x < 256 := fun x hx => by have := fit_256 hs x hx; rw [h1] at this; simpa using this
  unfold dataBytes
  rw [h1]
  clear h1 hs
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hx : leBytes 1 x = [x] := by
      show [x % 256] = [x]
      rw [Nat.mod_eq_of_lt (hfit x (by simp))]
    rw [List.flatMap_cons, hx, ih (fun y hy => hfit y (by simp [hy]))]
    rfl

theorem valid_lt_wchar {s : Str} (hs : Str.Valid s) : ∀ x ∈ s, toWchar x = Int.ofNat x := by
  intro x hx
  have := hs x hx
  unfold maxUnicode at this
  unfold toWchar
  rw [if_pos (by omega)]
  rfl

theorem kindWidth_eq_of_eq {s1 s2 : Str} (h : s1 = s2) : kindWidth s1 = kindWidth s2 := by rw [h]

/-! ## `unicode_compare` -/

theorem compareKinds_eq (s1 s2 : Str) (h1 : Str.Valid s1) (h2 : Str.Valid s2) (len : Nat) :
    compareKinds s1 s2 len = cmpZ ((s1.take len).map Int.ofNat) ((s2.take len).map Int.ofNat) := by
  unfold compareKinds
  split
  · rename_i hk1 hk2
    rw [dataBytes_one h1 hk1, dataBytes_one h2 hk2]
    unfold memcmp
    cases hc : cmpZ ((s1.take len).map Int.ofNat) ((s2.take len).map Int.ofNat) with
    | none => simp
    | some c => rcases cmpZ_val hc with rfl | rfl <;> simp
  · have e1 : (s1.take len).map toWchar = (s1.take len).map Int.ofNat :=
      List.map_congr_left (fun x hx => valid_lt_wchar h1 x (List.mem_of_mem_take hx))
    have e2 : (s2.take len).map toWchar = (s2.take len).map Int.ofNat :=
      List.map_congr_left (fun x hx => valid_lt_wchar h2 x (List.mem_of_mem_take hx))
    rw [e1, e2]
    cases hc : cmpZ ((s1.take len).map Int.ofNat) ((s2.take len).map Int.ofNat) with
    | none => rfl
    | some c => rcases cmpZ_val hc with rfl | rfl <;> simp
  · rfl

/-- `unicode_compare(str1, str2)`, its whole body, for every pair of strings of every kind: the
`memcmp` of the bytes of two 1-byte strings, the `wmemcmp` of two 4-byte strings (signed
`wchar_t`), the seven `COMPARE` loops and the length tie-break all compute the order by code
point: -1, 0 or 1 as `unicodeCompare` (lexicographic, a prefix first). With `CompareOrder` it is
a total order that is 0 exactly on equal strings. Type invariants: `Str.Valid`.

Wrong functions this rejects on 3.15.2: `memcmp` of the bytes for every same-kind pair
(little-endian `'\u0201'` vs `'\u0102'` would order by the low byte: CPython has
`'\u0201' > '\u0102'`), comparing lengths first (`'b' > 'ab'` is True), the length tie-break
reversed (`'a' < 'ab'` is True), `wmemcmp` on unsigned units read as bytes (`'\U00010000' >
'\uffff'` is True). -/
def UnicodeCompareExact : Prop :=
  ∀ s1 s2 : Str, Str.Valid s1 → Str.Valid s2 → unicodeCompareK s1 s2 = unicodeCompare s1 s2

theorem unicodeCompareExact_proven : UnicodeCompareExact := by
  intro s1 s2 h1 h2
  unfold unicodeCompareK
  dsimp only
  rw [compareKinds_eq s1 s2 h1 h2, List.map_take, List.map_take,
    cmpZ_take _ _ _ (by simp; omega)]
  exact cmpZ_lex s1 s2

theorem unicodeCompare_self (s : Str) : unicodeCompare s s = 0 :=
  ((compareOrder_proven s s).2).2 rfl

/-! ## `unicode_eq`, `_PyUnicode_Equal`, `PyUnicode_Equal` -/

theorem unicodeEq_eq (s1 s2 : Str) (h1 : Str.Valid s1) (h2 : Str.Valid s2) :
    unicodeEq s1 s2 = decide (s1 = s2) := by
  unfold unicodeEq
  by_cases hl : s2.length ≠ s1.length
  · rw [if_pos hl]
    have : s1 ≠ s2 := fun e => hl (by rw [e])
    simp [this]
  · rw [if_neg hl]
    by_cases hk : kindWidth s2 ≠ kindWidth s1
    · rw [if_pos hk]
      have : s1 ≠ s2 := fun e => hk (kindWidth_eq_of_eq e).symm
      simp [this]
    · rw [if_neg hk]
      have hk' : kindWidth s2 = kindWidth s1 := by omega
      have hl' : s2.length = s1.length := by omega
      rw [decide_eq_decide]
      rw [memcmp_zero_iff (by rw [length_dataBytes]) (by rw [length_dataBytes, hk', hl'])]
      constructor
      · intro h
        unfold dataBytes at h
        rw [hk'] at h
        exact flatMap_leBytes_inj (kindWidth s1) s1 s2 hl'.symm (fit_256 h1)
          (by rw [← hk']; exact fit_256 h2) h
      · intro h; rw [h]

/-- `_PyUnicode_Equal(str1, str2)`, its whole body, for every pair of strings of every kind and
every pair of identities: 1 exactly when the code points are equal. The identity shortcut agrees
(one identity, one object: `IdsUnique`), and `unicode_eq`'s length check, kind check and
`memcmp` of `len * kind` bytes decide equality. Type invariants: `Str.Valid`.

Wrong functions this rejects on 3.15.2 (through ctypes `_PyUnicode_Equal`): `memcmp` of `len`
bytes instead of `len * kind` (`'\u0100'` and `'\u0200'` share their first byte; CPython
answers 0), dropping the length check (`'a'` vs `'ab'`, 0), answering 1 for equal kinds and
lengths (`'ab'` vs `'ac'`, 0). -/
def EqualPrivExact : Prop :=
  ∀ (i1 i2 : Nat) (s1 s2 : Str), Str.Valid s1 → Str.Valid s2 → (i1 = i2 → s1 = s2) →
    pyUnicodeEqualPriv i1 s1 i2 s2 = decide (s1 = s2)

theorem equalPrivExact_proven : EqualPrivExact := by
  intro i1 i2 s1 s2 h1 h2 hid
  unfold pyUnicodeEqualPriv
  by_cases hi : i1 = i2
  · simp [hi, hid hi]
  · simp only [hi, ↓reduceIte]
    exact unicodeEq_eq s1 s2 h1 h2

/-- Type invariant of the objects: a string's characters are code points. -/
def CObj.Valid : CObj → Prop
  | .str _ _ s => Str.Valid s
  | .other _ _ _ => True

theorem ids_str {i1 i2 : Nat} {t1 t2 : String} {s1 s2 : Str}
    (h : IdsUnique (.str i1 t1 s1) (.str i2 t2 s2)) : i1 = i2 → s1 = s2 := by
  intro e
  have := h e
  cases this
  rfl

/-- `PyUnicode_Equal(a, b)`, its whole body, for every pair of objects: a first argument that is
not a `str` raises `TypeError("first argument must be str, not T")` with `T` its fully qualified
type name (whatever the second is), then the same for the second argument ("second argument
..."); two strings (subclasses included, their `__eq__` never called) give 1 exactly when their
code points are equal. Type invariants: `CObj.Valid`, `IdsUnique`.

Wrong functions this rejects on 3.15.2 (through `_testlimitedcapi.unicode_equal`): checking the
second argument first (`PyUnicode_Equal(1, b'a')` names `int` as the first argument), printing
`tp_name` instead of `%T` (equal here for builtins and classes in `__main__`), calling a
subclass's `__eq__` (`SccStr('a')` whose `__eq__` answers True compares unequal to `'b'`). -/
def PyUnicodeEqualExact : Prop :=
  ∀ a b : CObj, a.Valid → b.Valid → IdsUnique a b →
    pyUnicodeEqual a b =
      match a, b with
      | .other _ _ fq, _ => .error (.typeError s!"first argument must be str, not {fq}")
      | .str _ _ _, .other _ _ fq => .error (.typeError s!"second argument must be str, not {fq}")
      | .str _ _ s1, .str _ _ s2 => .ok (decide (s1 = s2))

theorem pyUnicodeEqualExact_proven : PyUnicodeEqualExact := by
  intro a b ha hb hid
  cases a with
  | other => rfl
  | str i1 t1 s1 =>
    cases b with
    | other => rfl
    | str i2 t2 s2 =>
      show Except.ok _ = _
      rw [equalPrivExact_proven i1 i2 s1 s2 ha hb (ids_str hid)]

/-! ## `PyUnicode_Compare` -/

/-- `PyUnicode_Compare(left, right)`, its whole body, for every pair of objects: two strings
(subclasses included) give -1, 0 or 1 by code point (`unicodeCompare`), the identity shortcut
included; anything else raises `TypeError("Can't compare A and B")` with both type names cut to
100 bytes (`%.100s`). Type invariants: `CObj.Valid`, `IdsUnique`.

Wrong functions this rejects on 3.15.2 (through `_testlimitedcapi.unicode_compare`): returning
-1 without an error for a non-str (it raises), naming only the offending argument
(`PyUnicode_Compare('a', 1)` names both `str` and `int`), not cutting a 120-character type name
(the message holds its first 100 characters), ordering by length first (`('b', 'ab')` is 1). -/
def PyUnicodeCompareExact : Prop :=
  ∀ a b : CObj, a.Valid → b.Valid → IdsUnique a b →
    pyUnicodeCompare a b =
      match a, b with
      | .str _ _ s1, .str _ _ s2 => .ok (unicodeCompare s1 s2)
      | _, _ => .error (.typeError s!"Can't compare {tp100 a.tpName} and {tp100 b.tpName}")

theorem pyUnicodeCompareExact_proven : PyUnicodeCompareExact := by
  intro a b ha hb hid
  cases a with
  | other => cases b <;> rfl
  | str i1 t1 s1 =>
    cases b with
    | other => rfl
    | str i2 t2 s2 =>
      simp only [pyUnicodeCompare]
      by_cases hi : i1 = i2
      · rw [if_pos hi, ids_str hid hi, unicodeCompare_self]
      · rw [if_neg hi, unicodeCompareExact_proven s1 s2 ha hb]

/-! ## `PyUnicode_RichCompare` -/

/-- What `op` asks of the order `c` (-1, 0, 1). -/
def opHolds (op c : Int) : Bool :=
  if op = 0 then c < 0 else if op = 1 then c ≤ 0 else if op = 2 then c = 0
  else if op = 3 then c ≠ 0 else if op = 4 then c > 0 else c ≥ 0

/-- `PyUnicode_RichCompare(left, right, op)`, its whole body, for every pair of objects and every
`op`: `NotImplemented` unless both are strings (subclasses included, their `__eq__`/`__lt__`
never called); for two strings and `op` in `Py_LT..Py_GE` the answer is `op` applied to the
order by code point, whether the identity shortcut, the `unicode_eq` path of `==`/`!=` or
`unicode_compare` answers; an `op` outside that range raises
`TypeError("bad argument type for built-in operation")` for one object compared with itself and
is `Py_UNREACHABLE()` (`none`) otherwise. Type invariants: `CObj.Valid`, `IdsUnique`.

Wrong functions this rejects on 3.15.2: answering `False` instead of `NotImplemented` for a
non-str (`str.__eq__('a', 1)` is `NotImplemented`), `!=` without the xor (`'a' != 'b'` is True),
calling the subclass's lying `__lt__` (`str.__lt__(SccStr('b'), 'a')` is False), `<=` by
`unicode_eq` alone (`'a' <= 'b'` is True), identity answering True for `!=`
(`unicode_richcompare(s, s, Py_NE)` is False). -/
def RichCompareExact : Prop :=
  ∀ (a b : CObj) (op : Int), a.Valid → b.Valid → IdsUnique a b →
    richCompare a b op =
      match a, b with
      | .str i1 _ s1, .str i2 _ s2 =>
        if 0 ≤ op ∧ op ≤ 5 then some (.ok (.bool (opHolds op (unicodeCompare s1 s2))))
        else if i1 = i2 then some (.error (.typeError "bad argument type for built-in operation"))
        else none
      | _, _ => some (.ok .notImplemented)

theorem unicodeCompare_vals (a b : Str) :
    unicodeCompare a b = -1 ∨ unicodeCompare a b = 0 ∨ unicodeCompare a b = 1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [unicodeCompare]
  | cons x xs ih =>
    cases b with
    | nil => simp [unicodeCompare]
    | cons y ys =>
      simp only [unicodeCompare]
      split
      · exact ih ys
      · split <;> simp

theorem richCompareExact_proven : RichCompareExact := by
  intro a b op ha hb hid
  cases a with
  | other => cases b <;> rfl
  | str i1 t1 s1 =>
    cases b with
    | other => rfl
    | str i2 t2 s2 =>
      have hv := unicodeCompare_vals s1 s2
      have hz : unicodeCompare s1 s2 = 0 ↔ s1 = s2 := (compareOrder_proven s1 s2).2
      simp only [richCompare]
      by_cases hi : i1 = i2
      · have hs := ids_str hid hi
        subst hs
        rw [unicodeCompare_self]
        simp only [hi, ↓reduceIte]
        by_cases hop : 0 ≤ op ∧ op ≤ 5
        · rw [if_pos hop]
          unfold opHolds
          have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · rw [if_neg hop]
          have h1 : ¬ (op = 2 ∨ op = 1 ∨ op = 5) := by omega
          have h2 : ¬ (op = 3 ∨ op = 0 ∨ op = 4) := by omega
          simp only [h1, h2, ↓reduceIte]
      · simp only [hi, ↓reduceIte]
        by_cases heq : op = 2 ∨ op = 3
        · rw [if_pos heq, if_pos (by omega)]
          rw [unicodeEq_eq s1 s2 ha hb]
          unfold opHolds
          rcases heq with rfl | rfl
          · by_cases e : s1 = s2
            · simp [e, unicodeCompare_self]
            · have : unicodeCompare s1 s2 ≠ 0 := fun h => e (hz.1 h)
              simp [e, this]
          · by_cases e : s1 = s2
            · simp [e, unicodeCompare_self]
            · have : unicodeCompare s1 s2 ≠ 0 := fun h => e (hz.1 h)
              simp [e, this]
        · rw [if_neg heq, unicodeCompareExact_proven s1 s2 ha hb]
          unfold returnRichcompare opHolds
          by_cases hop : 0 ≤ op ∧ op ≤ 5
          · rw [if_pos hop]
            have : op = 0 ∨ op = 1 ∨ op = 4 ∨ op = 5 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> simp
          · rw [if_neg hop]
            have : ¬ op = 0 ∧ ¬ op = 1 ∧ ¬ op = 2 ∧ ¬ op = 3 ∧ ¬ op = 4 ∧ ¬ op = 5 := by omega
            simp [this]

/-! ## `PyUnicode_Contains` -/

/-- `PyUnicode_Contains` reaches `unicode_askind`. -/
def containsWidens (s sub : Str) : Bool :=
  decide (kindWidth sub < kindWidth s) && decide (sub.length ≤ s.length) && decide (sub.length ≠ 1)

/-- `PyUnicode_Contains(str, substr)`, its whole body, for every pair of objects and both
outcomes of `PyMem_New`: a `substr` that is not a `str` raises
`TypeError("'in <string>' requires string as left operand, not T")` with `T` its type name cut
to 100 bytes, checked before `str`, which must then be a `str` (`TypeError("must be str, not
T")`, fully qualified name); for two strings the answer is whether `substr` occurs in `str`
(the empty string always does), whatever the kinds (the `kind1 < kind2` and `len1 < len2`
exits, `findchar` and the `ucs1lib`/`ucs2lib`/`ucs4lib_find` dispatch never change it), or
`MemoryError` exactly when a narrower needle of length other than 1 that is not longer than the
haystack fails to be widened. Type invariants: `CObj.Valid`.

Wrong functions this rejects on 3.15.2: checking `str` first (`PyUnicode_Contains(1, 2)` names
the left operand: "'in <string>' requires string as left operand, not int"), not cutting a long
type name, a wider needle matching through truncated units (`'\u0141' in 'A'` is False), the
empty needle missing from the empty string (`'' in ''` is True), `%T` for the operand (the
message prints `tp_name`). -/
def ContainsExact : Prop :=
  ∀ (a b : CObj) (alloc : Bool), a.Valid → b.Valid →
    pyUnicodeContains a b alloc =
      match b, a with
      | .other _ tp _, _ =>
        .error (.typeError s!"'in <string>' requires string as left operand, not {tp100 tp}")
      | .str _ _ _, .other _ _ fq => .error (.typeError s!"must be str, not {fq}")
      | .str _ _ sub, .str _ _ s =>
        if alloc = false ∧ containsWidens s sub = true then .error memErr
        else .ok (findL sub s).isSome

theorem containsExact_proven : ContainsExact := by
  intro a b alloc ha hb
  cases b with
  | other => rfl
  | str ib tb sub =>
    cases a with
    | other => rfl
    | str ia ta s =>
      simp only [CObj.Valid] at ha hb
      simp only [pyUnicodeContains, containsWidens]
      have hw : StrSearch.window s 0 (s.length : Int) = s := StrSearch.window_full' s
      by_cases hk : kindWidth s < kindWidth sub
      · rw [if_pos hk]
        have hnone : findL sub s = none := by
          rw [StrSearch.findL_eq_none]
          intro j hj
          have := no_occ_wider ha hb hk 0 s.length j
          rw [hw] at this
          exact this hj
        have hnw : ¬ kindWidth sub < kindWidth s := by omega
        simp [hnone, hnw]
      · rw [if_neg hk]
        have hk' : kindWidth sub ≤ kindWidth s := by omega
        by_cases hl : s.length < sub.length
        · rw [if_pos hl]
          have hnone : findL sub s = none := by
            cases hf : findL sub s with
            | none => rfl
            | some i => have := StrSearch.findL_le hf; omega
          have : ¬ sub.length ≤ s.length := by omega
          simp [hnone, this]
        · rw [if_neg hl]
          have hfit2 : ∀ x ∈ sub, x < 2 ^ (8 * kindWidth s) :=
            fun x hx => Nat.lt_of_lt_of_le (mem_lt_kindWidth hb hx) (pow_kind_mono hk')
          by_cases h1 : sub.length = 1
          · rw [if_pos h1]
            obtain ⟨c, rfl⟩ : ∃ c, sub = [c] := by
              match sub, h1 with
              | [c], _ => exact ⟨c, rfl⟩
            have hc : c < 2 ^ 32 := by
              have := hb c (by simp); unfold maxUnicode at this; omega
            have hfs : ∀ x ∈ s, x < 2 ^ (8 * kindWidth s) := fun x hx => mem_lt_kindWidth ha hx
            simp only [List.getD_cons_zero]
            rw [findchar_exact _ _ _ _ (kindWidth_cases s) hfs hc]
            simp only [show (1 : Int) > 0 by decide, ↓reduceIte, findUnit_eq]
            simp only [List.length_singleton, ne_eq, not_true_eq_false, decide_false,
              Bool.and_false, Bool.false_eq_true, and_false, ↓reduceIte]
            cases findL [c] s <;> simp [optIdx]
          · rw [if_neg h1]
            have hle : sub.length ≤ s.length := by omega
            have hcore : ∀ buf2, buf2 = sub → decide (libFind (countLib s) s buf2 0 ≠ -1) =
                (findL sub s).isSome := by
              intro buf2 hb2
              subst hb2
              unfold libFind
              rw [countLib_w, units_id (fun x hx => mem_lt_kindWidth ha hx), units_id hfit2,
                StrSearch.stringlibFind_eq hle]
              cases findL buf2 s <;> simp [optOff] <;> omega
            by_cases hkk : kindWidth sub ≠ kindWidth s
            · rw [if_pos hkk]
              have hlt2 : kindWidth sub < kindWidth s := by omega
              cases alloc
              · simp [askind, hlt2, hle, h1, bind, Except.bind]
              · simp only [askind, ↓reduceIte, bind, Except.bind, pure, Except.pure,
                  Bool.true_eq_false, false_and]
                rw [hcore sub rfl]
            · rw [if_neg hkk]
              have hnlt : ¬ kindWidth sub < kindWidth s := by omega
              simp only [pure, Except.pure, bind, Except.bind, hnlt, decide_false, Bool.false_and,
                Bool.false_eq_true, and_false, ↓reduceIte]
              rw [hcore sub rfl]

end PyLean.UnicodeObj.CmpApi
