import PyLean.UnicodeObj.FormatStrTwinBase

/-!
`str.format_map` against `str.format` with no positional arguments, and the iterator of
`_string.formatter_parser` against the parser `str.format` runs (Objects/stringlib/unicode_format.h,
CPython 3.15.2).
-/

namespace PyLean.UnicodeObj

open PyLean
open PyLean.TextLibs.StringMod (parserRun)

/-! ## `format_map` -/

def posErr : PyExc := .valueError "Format string contains positional fields"

/-- `format_map` raises `posErr` where `format()` with an empty `args` raises the `IndexError` of
`get_field_object`; every other exception is the same. -/
def MapErr (e1 e2 : PyExc) : Prop :=
  e1 = e2 ∨ (e1 = posErr ∧ ∃ n : Nat, e2 = .indexError s!"Replacement index {n} out of range for positional args tuple")

def MapRel {α : Type} : Py α → Py α → Prop
  | .ok a, .ok b => a = b
  | .error e1, .error e2 => MapErr e1 e2
  | _, _ => False

theorem mapRel_refl {α : Type} (x : Py α) : MapRel x x := by
  cases x
  · exact Or.inl rfl
  · rfl

theorem mapRel_bind {α β : Type} {x y : Py α} {f : α → Py β} (h : MapRel x y) (g : α → Py β)
    (hfg : ∀ a, MapRel (f a) (g a)) : MapRel (x >>= f) (y >>= g) := by
  cases x with
  | error e => cases y with
    | error e' => exact h
    | ok b => exact absurd h id
  | ok a => cases y with
    | error e' => exact absurd h id
    | ok b =>
      have hab : a = b := h
      subst hab
      exact hfg a

theorem mapRel_bind_same {α β : Type} {x y : Py α} {f : α → Py β} (h : MapRel x y) :
    MapRel (x >>= f) (y >>= f) := mapRel_bind h f (fun _ => mapRel_refl _)

/-- `get_field_object` with `args` NULL (`format_map`) and with an empty tuple. -/
theorem getFieldObject_map (fn : Str) (kw : Option KwMap) (st : FSt) :
    MapRel (getFieldObject fn Option.none kw st) (getFieldObject fn (some []) kw st) := by
  simp only [getFieldObject, bind, Except.bind]
  rcases fieldNameSplit fn st with e | ⟨f1, i1, r1, s1⟩
  · exact Or.inl rfl
  · rcases i1 with _ | index
    · exact mapRel_refl _
    · exact Or.inr ⟨rfl, index, rfl⟩

theorem doMarkup_map (E1 E2 : Str → FSt → Py (Str × FSt)) (kw : Option KwMap)
    (hE : ∀ s st, MapRel (E1 s st) (E2 s st)) :
    ∀ fuel s st out, MapRel (doMarkup E1 Option.none kw fuel s st out) (doMarkup E2 (some []) kw fuel s st out) := by
  intro fuel
  induction fuel with
  | zero => intro s st out; exact Or.inl rfl
  | succ fuel ih =>
    intro s st out
    simp only [doMarkup]
    refine mapRel_bind (mapRel_refl (markupNext s)) _ ?_
    rintro (_ | ⟨lit, _ | g, rest⟩)
    · exact mapRel_refl _
    · exact ih _ _ _
    · simp only [outputMarkup_eq, bind_assoc]
      refine mapRel_bind (getFieldObject_map g.name kw st) _ ?_
      intro p
      refine mapRel_bind (mapRel_refl _) _ ?_
      intro o
      have hs : MapRel (specStep E1 g p.2) (specStep E2 g p.2) := by
        unfold specStep
        split
        · exact hE _ _
        · exact mapRel_refl _
      refine mapRel_bind hs _ ?_
      intro q
      refine mapRel_bind (mapRel_refl _) _ ?_
      intro t
      exact ih _ _ _

theorem buildString_map (kw : Option KwMap) :
    ∀ d s st, MapRel (buildString Option.none kw d s st) (buildString (some []) kw d s st) := by
  intro d
  induction d with
  | zero => intro s st; exact Or.inl rfl
  | succ d ih =>
    intro s st
    exact doMarkup_map _ _ kw ih _ _ _ _

/-- `'...'.format_map(m)` is `'...'.format(**m)` with the mapping used as it is (its
`__getitem__`, `__missing__` and exceptions included: `m` is any function of the keys asked so far),
except that a positional field (`{}`, `{0}`) raises `ValueError('Format string contains positional
fields')` where `format()` raises its `IndexError`. -/
def FormatMapSpec : Prop :=
  ∀ (s : Str) (m : KwMap), MapRel (doStringFormatMap s m) (doStringFormat s [] (some m))

theorem formatMapSpec_proven : FormatMapSpec := by
  intro s m
  exact mapRel_bind_same (buildString_map (some m) 2 s {})

/-! ## `formatter_parser` -/

theorem formatteriterNext_markup (s : List Nat) :
    (∀ e, markupNext s = .error e → (formatteriterNext s).1 = .error e) ∧
    (markupNext s = .ok Option.none → (formatteriterNext s).1 = .ok Option.none) ∧
    (∀ lit f rest, markupNext s = .ok (some (lit, f, rest)) →
      formatteriterNext s = (.ok (some (parserItem lit f)), rest)) := by
  unfold formatteriterNext markupNextSt markupNext
  by_cases he : s.isEmpty = true
  · simp [he, pure, Except.pure]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    rcases s.dropWhile (fun c => !isBrace c) with _ | ⟨c, _ | ⟨n, r⟩⟩
    · simp [pure, Except.pure]
      intro lit f rest h1 h2 h3
      subst h1 h2 h3
      exact ⟨rfl, rfl⟩
    · by_cases h : c == 125 <;> simp [h]
    · by_cases h1 : (c == 125 && c != n) = true
      · simp [h1]
      · by_cases h2 : (c == n) = true
        · simp [h1, h2, pure, Except.pure]
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          rcases parseField (n :: r) with e | ⟨f, rest⟩
          · simp
          · simp [pure, Except.pure]

/-- `_string.formatter_parser(s)` for a str is an iterator whose items, read by a `for` loop, are
the items of the parser `str.format` runs (`MarkupIterator_next` through `parserItem`), stopping at
the same exception; for anything else it raises `expected str, got <type>`. `string.Formatter`
reads its format strings through this iterator, so `FormatterTwin` is about it too. -/
def FormatterParserSpec : Prop :=
  (∀ o : GObj, (∀ s, o ≠ .str s) → formatterParserC o = .error (.typeError s!"expected str, got {o.tpName}")) ∧
  (∀ s : Str, formatterParserC (.str s) = .ok s) ∧
  ∀ (fuel : Nat) (s : List Nat),
    iterRun formatteriterNext fuel s = ((parserRun fuel s).items, (parserRun fuel s).stop)

theorem formatterParserSpec_proven : FormatterParserSpec := by
  refine ⟨?_, fun s => rfl, ?_⟩
  · intro o ho
    cases o with
    | str s => exact absurd rfl (ho s)
    | _ => rfl
  · intro fuel
    induction fuel with
    | zero => intro s; rfl
    | succ fuel ih =>
      intro s
      obtain ⟨h1, h2, h3⟩ := formatteriterNext_markup s
      rcases hm : markupNext s with e | (_ | ⟨lit, f, rest⟩)
      · have := h1 e hm
        simp only [iterRun, parserRun, hm]
        rcases hf : formatteriterNext s with ⟨r, s'⟩
        rw [hf] at this
        simp only at this
        subst this
        rfl
      · have := h2 hm
        simp only [iterRun, parserRun, hm]
        rcases hf : formatteriterNext s with ⟨r, s'⟩
        rw [hf] at this
        simp only at this
        subst this
        rfl
      · simp only [iterRun, parserRun, hm, h3 lit f rest hm, ih]

end PyLean.UnicodeObj
