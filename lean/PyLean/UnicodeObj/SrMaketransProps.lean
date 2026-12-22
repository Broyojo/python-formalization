import PyLean.UnicodeObj.SrMaketrans

/-!
Whole-body theorems for `unicode_maketrans_from_dict` and `unicode_maketrans_impl`
(`SrMaketrans.lean`) against the documented reading of `str.maketrans` (its docstring,
Objects/unicodeobject.c:13183-13194): the Python dict built by assigning, in the order of the
items, `ord(k)` (a one-character string key) or `k` (an `int` key) to the value; and the dict
built from `zip(x, y)` then `z`. Python's dict assignment is `insertEntry` after `hash(key)`.
After each theorem, wrong functions it rejects (each witness run on CPython 3.15.2 by the
difftest slice `srmt`).
-/

namespace PyLean.UnicodeObj.SubRepr

open PyLean PyLean.UnicodeObj

/-- What a key of `x` becomes: `ord(k)` for a one-character string (an exact `int` with the
`int` hash), the key itself for an `int`; `ValueError` for another string, `TypeError` for
anything else. -/
def mtConv : MtKey → Py (String × Int × Py Int)
  | .str s => match s with
    | [c] => .ok ("int", c, .ok (intHash c))
    | _ => .error (.valueError "string keys in translatetable must be of length 1")
  | .int tp v h => .ok (tp, v, h)
  | .other _ => .error (.typeError "keys in translate table mustbe strings or integers")

/-- `d` after `for k, v in items: d[conv(k)] = v`: the first refusal or `__hash__` exception ends it. -/
def fromDictSpec {α : Type} (items : List (MtKey × α)) (d : List (MtEntry α)) : Py (List (MtEntry α)) :=
  items.foldl (fun acc kv => acc.bind fun d => (mtConv kv.1).bind fun (tp, k, h) =>
    h.map fun hv => insertEntry d tp k hv (.obj kv.2)) (.ok d)

/-- For every value type, every list of items of an exact `dict` or `frozendict` and every dict
`d` built so far, `unicode_maketrans_from_dict` is the documented reading: keys in the order of
the items, a key equal to an earlier one (`1` and `True`, `'a'` and `97`) keeping the earlier key
object and its place and taking the later value, the first bad key or failing `__hash__` ending
the copy with its exception. -/
def FromDictExact : Prop :=
  ∀ (α : Type) (items : List (MtKey × α)) (d : List (MtEntry α)),
    maketransFromDict items d = fromDictSpec items d

theorem foldl_error {α : Type} (items : List (MtKey × α)) (e : PyExc) :
    items.foldl (fun acc kv => acc.bind fun d => (mtConv kv.1).bind fun (tp, k, h) =>
      h.map fun hv => insertEntry d tp k hv (.obj kv.2)) (.error e : Py (List (MtEntry α))) = .error e := by
  induction items with
  | nil => rfl
  | cons x xs ih => exact ih

theorem fromDictExact_proven : FromDictExact := by
  intro α items
  induction items with
  | nil => intro d; rfl
  | cons kv rest ih =>
    intro d
    obtain ⟨k, v⟩ := kv
    unfold fromDictSpec
    rw [List.foldl_cons]
    cases k with
    | str s =>
      match s with
      | [] => exact (foldl_error rest _).symm
      | [c] =>
        show maketransFromDict rest (insertEntry d "int" (c : Int) (intHash c) (.obj v)) = _
        rw [ih]
        rfl
      | _ :: _ :: _ => exact (foldl_error rest _).symm
    | int tp n h =>
      cases h with
      | error e => exact (foldl_error rest _).symm
      | ok hv =>
        show maketransFromDict rest (insertEntry d tp n hv (.obj v)) = _
        rw [ih]
        rfl
    | other tp => exact (foldl_error rest _).symm

def FromDictBy (spec : List (MtKey × Nat) → List (MtEntry Nat) → Py (List (MtEntry Nat))) : Prop :=
  ∀ items d, maketransFromDict items d = spec items d

/-- Python's dict assignment if it replaced the key object as well. -/
def insertReplaceKey {α : Type} : List (MtEntry α) → String → Int → Int → MtVal α → List (MtEntry α)
  | [], tp, k, h, v => [⟨tp, k, h, v⟩]
  | e :: es, tp, k, h, v =>
    if e.hash = h ∧ e.key = k then ⟨tp, k, h, v⟩ :: es else e :: insertReplaceKey es tp k h v

/-- Wrong: a later equal key replaces the key object. Witness `{1: 'a', True: 'b'}`: `{1: 'b'}`
on 3.15.2. -/
def fdReplaceKey (items : List (MtKey × Nat)) (d : List (MtEntry Nat)) : Py (List (MtEntry Nat)) :=
  items.foldl (fun acc kv => acc.bind fun d => (mtConv kv.1).bind fun (tp, k, h) =>
    h.map fun hv => insertReplaceKey d tp k hv (.obj kv.2)) (.ok d)
/-- Wrong: every key checked before any is inserted, so a bad key beats an earlier failing
`__hash__`. Witness `{H(3): 0, 'ab': 1}` with `H.__hash__` raising `KeyError`: `KeyError` on 3.15.2. -/
def fdValidateFirst (items : List (MtKey × Nat)) (d : List (MtEntry Nat)) : Py (List (MtEntry Nat)) :=
  match items.find? (fun kv => match mtConv kv.1 with | .error _ => true | .ok _ => false) with
  | some kv => match mtConv kv.1 with | .error e => .error e | .ok _ => fromDictSpec items d
  | none => fromDictSpec items d
/-- Wrong: a string key kept apart from the equal `int` (keyed by the character's `str` hash).
Witness `{'\x01': 0, 1: 1}`: one entry `{1: 1}` on 3.15.2. -/
def fdStrApart (items : List (MtKey × Nat)) (d : List (MtEntry Nat)) : Py (List (MtEntry Nat)) :=
  items.foldl (fun acc kv => acc.bind fun d => (mtConv kv.1).bind fun (tp, k, h) =>
    h.map fun hv => insertEntry d tp k (match kv.1 with | .str _ => hv + 1 | _ => hv) (.obj kv.2)) (.ok d)

theorem fromDict_rejects : ¬FromDictBy fdReplaceKey ∧ ¬FromDictBy fdValidateFirst ∧
    ¬FromDictBy fdStrApart := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h [(.int "int" 1 (.ok 1), 0), (.int "bool" 1 (.ok 1), 1)] []
    rw [fromDictExact_proven] at this
    revert this; decide
  · have := h [(.int "H" 3 (.error (.keyError "boom")), 0), (.str [97, 98], 1)] []
    rw [fromDictExact_proven] at this
    revert this; decide
  · have := h [(.str [1], 0), (.int "int" 1 (.ok 1), 1)] []
    rw [fromDictExact_proven] at this
    revert this; decide

/-! ## `unicode_maketrans_impl` -/

/-- `str.maketrans(x[, y[, z]])` as documented, `y` and `z` already `str`: with `y`, `x` must be a
`str` of the same length (`TypeError`, then `ValueError`), and the dict maps `ord(x[i])` to
`ord(y[i])` for each `i` in order, then `ord(c)` to `None` for each `c` of `z`; without `y`, `x`
must be an exact `dict` or `frozendict` (`TypeError`), copied as `fromDictSpec` says into a new
dict. -/
def implSpec {α : Type} (x : MtArg α) (y z : Option Str) : Py (List (MtEntry α)) :=
  match y, x with
  | none, .dict items => fromDictSpec items []
  | none, _ => .error (.typeError "if you give only one argument to maketrans it must be a dict")
  | some y, .str xs =>
    if xs.length ≠ y.length then
      .error (.valueError "the first two maketrans arguments must have equal length")
    else
      let d := (xs.zip y).foldl (fun d (p : Nat × Nat) => insertEntry d "int" p.1 (intHash p.1) (.int p.2)) []
      .ok ((z.getD []).foldl (fun d (c : Nat) => insertEntry d "int" c (intHash c) .none) d)
  | some _, _ =>
    .error (.typeError "first maketrans argument must be a string if there is a second argument")

/-- For every value type, every first argument and every `y`, `z`, `unicode_maketrans_impl` is
the documented reading. -/
def MaketransExact : Prop :=
  ∀ (α : Type) (x : MtArg α) (y z : Option Str), maketransImpl x y z = implSpec x y z

theorem mtPairs_eq {α : Type} (d : List (MtEntry α)) (xs ys : Str) :
    mtPairs d xs ys =
      (xs.zip ys).foldl (fun d (p : Nat × Nat) => insertEntry d "int" p.1 (intHash p.1) (.int p.2)) d := by
  induction xs generalizing d ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [mtPairs, List.zip_cons_cons, List.foldl_cons]; exact ih _ _

theorem mtDeletes_eq {α : Type} (d : List (MtEntry α)) (zs : Str) :
    mtDeletes d zs = zs.foldl (fun d (c : Nat) => insertEntry d "int" c (intHash c) .none) d := by
  induction zs generalizing d with
  | nil => rfl
  | cons z zs ih => simp only [mtDeletes, List.foldl_cons]; exact ih _

theorem maketransExact_proven : MaketransExact := by
  intro α x y z
  cases y with
  | none =>
    cases x with
    | dict items => exact fromDictExact_proven α items []
    | str _ => rfl
    | other => rfl
  | some y =>
    cases x with
    | str xs =>
      show (if xs.length ≠ y.length then _ else _) = (if xs.length ≠ y.length then _ else _)
      split
      · rfl
      · cases z with
        | none => simp only [mtPairs_eq]; rfl
        | some z => simp only [mtPairs_eq, mtDeletes_eq]; rfl
    | dict _ => rfl
    | other => rfl

def MaketransBy (spec : MtArg Nat → Option Str → Option Str → Py (List (MtEntry Nat))) : Prop :=
  ∀ x y z, maketransImpl x y z = spec x y z

/-- Wrong: `z` applied before the pairs, so a pair overrides a deletion. Witness
`maketrans('a', 'b', 'a')`: `{97: None}` on 3.15.2. -/
def mkDeleteFirst (x : MtArg Nat) (y z : Option Str) : Py (List (MtEntry Nat)) :=
  match y, x with
  | some y, .str xs =>
    if xs.length ≠ y.length then implSpec x (some y) z
    else
      let d := (z.getD []).foldl (fun d (c : Nat) => insertEntry d "int" c (intHash c) .none) []
      .ok ((xs.zip y).foldl (fun d (p : Nat × Nat) => insertEntry d "int" p.1 (intHash p.1) (.int p.2)) d)
  | _, _ => implSpec x y z
/-- Wrong: the lengths compared before the type of `x`. Witness `maketrans({}, 'a')`: `TypeError`
on 3.15.2. -/
def mkLenFirst (x : MtArg Nat) (y z : Option Str) : Py (List (MtEntry Nat)) :=
  match y, x with
  | some y, .dict items =>
    if items.length ≠ y.length then .error (.valueError "the first two maketrans arguments must have equal length")
    else implSpec x (some y) z
  | _, _ => implSpec x y z
/-- Wrong: `y` gives the keys and `x` the values. Witness `maketrans('a', 'b')`: `{97: 98}` on 3.15.2. -/
def mkSwapped (x : MtArg Nat) (y z : Option Str) : Py (List (MtEntry Nat)) :=
  match y, x with
  | some y, .str xs => implSpec (.str y) (some xs) z
  | _, _ => implSpec x y z

theorem maketrans_rejects : ¬MaketransBy mkDeleteFirst ∧ ¬MaketransBy mkLenFirst ∧ ¬MaketransBy mkSwapped := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h (.str [97]) (some [98]) (some [97])
    rw [maketransExact_proven] at this
    revert this; decide
  · have := h (.dict []) (some [97]) none
    rw [maketransExact_proven] at this
    revert this; decide
  · have := h (.str [97]) (some [98]) none
    rw [maketransExact_proven] at this
    revert this; decide

end PyLean.UnicodeObj.SubRepr
