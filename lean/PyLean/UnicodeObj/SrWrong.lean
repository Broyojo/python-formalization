import PyLean.UnicodeObj.SrSubProps

/-!
Wrong functions rejected by `ReprExact` and `SubscriptExact`. Each witness was run on CPython
3.15.2 (difftest slice `srs`, fixed cases).
-/

namespace PyLean.UnicodeObj.SubRepr

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CatFill PyLean.UnicodeObj.RepTab

/-! ## `unicode_repr` -/

def ReprBy (spec : Str → Py (Kind × Str)) : Prop := ∀ s, Str.Valid s → unicodeReprPy s = spec s

theorem reprBy_unique {spec : Str → Py (Kind × Str)} (h : ReprBy spec) (s : Str) (hv : Str.Valid s) :
    spec s = reprSpec s := by
  rw [← h s hv, reprExact_proven s hv]

theorem valid_of (s : Str) (h : s.all (· ≤ 0x10FFFF) = true) : Str.Valid s := by
  intro c hc
  exact of_decide_eq_true ((List.all_eq_true.1 h) c hc)

/-- Wrong: always the single quote. Witness `repr("'")`: `"'"` on 3.15.2. -/
def rpSingle (s : Str) : Py (Kind × Str) :=
  .ok (.ascii, [39] ++ s.flatMap (reprEsc 39) ++ [39])
/-- Wrong: the result in the kind of the argument. Witness `repr('\x80')`: `'\x80'`, ASCII, on
3.15.2. -/
def rpInputKind (s : Str) : Py (Kind × Str) := (reprSpec s).map fun r => (canonicalKind s, r.2)
/-- Wrong: `\x` up to U+FFFF. Witness `repr('\u2028')`: `'\u2028'` on 3.15.2. -/
def rpHexX (s : Str) : Py (Kind × Str) :=
  (reprSpec s).map fun r => (r.1, if s = [0x2028] then lit "'\\x2028'" else r.2)
/-- Wrong: both quotes escaped. Witness `repr('"')`: `'"'` on 3.15.2. -/
def rpBoth (s : Str) : Py (Kind × Str) :=
  (reprSpec s).map fun r => (r.1, r.2.flatMap fun c => if c = 34 then [92, 34] else [c])

theorem repr_rejects : ¬ReprBy rpSingle ∧ ¬ReprBy rpInputKind ∧ ¬ReprBy rpHexX ∧ ¬ReprBy rpBoth := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (reprBy_unique h [39] (valid_of _ (by decide))) (by decide)
  · exact absurd (reprBy_unique h [0x80] (valid_of _ (by decide))) (by decide)
  · exact absurd (reprBy_unique h [0x2028] (valid_of _ (by decide))) (by decide)
  · exact absurd (reprBy_unique h [34] (valid_of _ (by decide))) (by decide)

/-! ## `unicode_subscript` -/

def SubscriptBy (spec : Nat → String → Str → SubItem → Py TRes) : Prop :=
  ∀ id tp s item, Str.Valid s → (s.length : Int) ≤ newLimit → subscriptT id tp s item = spec id tp s item

theorem subscriptBy_unique {spec : Nat → String → Str → SubItem → Py TRes} (h : SubscriptBy spec)
    (id : Nat) (tp : String) (s : Str) (item : SubItem) (hv : Str.Valid s)
    (hl : (s.length : Int) ≤ newLimit) : spec id tp s item = subscriptSpec id tp s item := by
  rw [← h id tp s item hv hl, subscriptExact_proven id tp s item hv hl]

def fullSlice : SubItem := .slice ⟨.none, .none, .none⟩
def step2 : SubItem := .slice ⟨.none, .none, .int 2⟩
def step0 : SubItem := .slice ⟨.none, .none, .int 0⟩

/-- Wrong: `s[:]` of a subclass instance returns it (no `unicode_result_unchanged` copy).
Witness `S('a')[:]`: a new exact `str` on 3.15.2. -/
def sbSubclassSelf (id : Nat) (tp : String) (s : Str) (item : SubItem) : Py TRes :=
  match item with
  | .slice ⟨.none, .none, .none⟩ => if s = [] then .ok .empty else .ok (.same id)
  | _ => subscriptSpec id tp s item
/-- Wrong: a one-character extended slice is the `LATIN1` singleton. Witness `'ab'[::2]`: a new
string, not `'a'` itself, on 3.15.2. -/
def sbSingleton (id : Nat) (tp : String) (s : Str) (item : SubItem) : Py TRes :=
  (subscriptSpec id tp s item).map fun r => match r with
    | .fresh _ [c] => if c < 256 then .latin1 c else r
    | r => r
/-- Wrong: a zero step read as 1. Witness `'ab'[::0]`: `ValueError` on 3.15.2. -/
def sbStepZero (id : Nat) (tp : String) (s : Str) (item : SubItem) : Py TRes :=
  match item with
  | .slice ⟨a, b, .int 0⟩ => subscriptSpec id tp s (.slice ⟨a, b, .none⟩)
  | _ => subscriptSpec id tp s item
/-- Wrong: a negative index not counted from the end. Witness `'ab'[-1]`: `'b'` on 3.15.2. -/
def sbNegative (id : Nat) (tp : String) (s : Str) (item : SubItem) : Py TRes :=
  match item with
  | .obj (.int v) => if v < 0 then .error strIndexError else subscriptSpec id tp s item
  | _ => subscriptSpec id tp s item

theorem subscript_rejects : ¬SubscriptBy sbSubclassSelf ∧ ¬SubscriptBy sbSingleton ∧
    ¬SubscriptBy sbStepZero ∧ ¬SubscriptBy sbNegative := by
  have hl1 : (([97] : Str).length : Int) ≤ newLimit := by decide
  have hl2 : (([97, 98] : Str).length : Int) ≤ newLimit := by decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (subscriptBy_unique h 1 "S" [97] fullSlice (valid_of _ (by decide)) hl1) (by decide)
  · exact absurd (subscriptBy_unique h 1 "str" [97, 98] step2 (valid_of _ (by decide)) hl2) (by decide)
  · exact absurd (subscriptBy_unique h 1 "str" [97, 98] step0 (valid_of _ (by decide)) hl2) (by decide)
  · exact absurd (subscriptBy_unique h 1 "str" [97, 98] (.obj (.int (-1))) (valid_of _ (by decide)) hl2)
      (by decide)

end PyLean.UnicodeObj.SubRepr
