import PyLean.TextLibs.StringModFmtThm

/-!
`Formatter.parse` as a lazy iterator, `Formatter.get_field` in primitive terms, and
`Formatter.format`'s binding, `Lib/string/__init__.py:209-210, 296-323`.
-/

namespace PyLean.TextLibs.StringMod

open PyLean
open PyLean.UnicodeObj (markupNext parserItem fieldNameNext isFieldStop formatterParser MField NameStep
  GKey fieldNameScan specScan parseField attrName fieldInteger isBrace)

/-! ## Lengths: each step of the C iterators consumes input -/

theorem fieldNameScan_len : ∀ (fuel : Nat) (l : List Nat) (acc : Str) (c : Nat)
    (r : Str × Nat × List Nat), fieldNameScan fuel l acc c = .ok r → r.2.2.length ≤ l.length
  | 0, _, _, _, _, h => by simp [fieldNameScan] at h
  | _ + 1, [], _, _, r, h => by
    simp only [fieldNameScan, Except.ok.injEq] at h; subst h; simp
  | fuel + 1, x :: t, acc, c, r, h => by
    simp only [fieldNameScan] at h
    split at h
    · simp at h
    · split at h
      · have h1 := fieldNameScan_len fuel _ _ _ r h
        have h2 := dropWhile_len_le (· != 93) t
        simp only [List.length_cons]; omega
      · split at h
        · simp only [Except.ok.injEq] at h; subst h; simp
        · have := fieldNameScan_len fuel t _ _ r h
          simp only [List.length_cons]; omega

theorem specScan_len : ∀ (l : List Nat) (count : Nat) (acc : Str) (e : Bool)
    (r : Str × Bool × List Nat), specScan l count acc e = .ok r → r.2.2.length ≤ l.length
  | [], _, _, _, _, h => by simp [specScan] at h
  | x :: t, count, acc, e, r, h => by
    simp only [specScan] at h
    split at h
    · have := specScan_len t _ _ _ r h; simp only [List.length_cons]; omega
    · split at h
      · split at h
        · simp only [Except.ok.injEq] at h; subst h; simp
        · have := specScan_len t _ _ _ r h; simp only [List.length_cons]; omega
      · have := specScan_len t _ _ _ r h; simp only [List.length_cons]; omega

/-- Closes the branches of `parse_field`: an error is no result; a result's rest is what
`fieldNameScan` left or what `specScan` left of it. -/
syntax "pf_fin" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| pf_fin) => `(tactic| first
      | (cases h; done)
      | (simp only [Except.ok.injEq] at h; subst h; dsimp only
         simp only [List.length_cons, List.length_nil] at hl ⊢; omega)
      | (split at h <;> pf_fin)
      | skip)

theorem parseField_len {t : List Nat} {out : MField × List Nat} (h : parseField t = .ok out) :
    out.2.length ≤ t.length := by
  unfold parseField at h
  revert h
  rcases hs : fieldNameScan (t.length + 1) t [] 0 with e | ⟨name, c, rest⟩
  · intro h; cases h
  · have hl := fieldNameScan_len _ _ _ _ _ hs
    simp only at hl
    rcases rest with _ | ⟨conv, _ | ⟨c2, r2⟩⟩ <;> intro h <;> simp only [bind, Except.bind] at h <;>
      pf_fin
    all_goals
      rename_i v hv
      rcases v with ⟨sp, ex, r'⟩
      simp only [Except.ok.injEq] at h; subst h; dsimp only
      have := specScan_len _ _ _ _ _ hv
      dsimp only at this
      simp only [List.length_cons, List.length_nil] at hl this ⊢; omega

theorem markupNext_len {s lit rest : Str} {f : Option MField}
    (h : markupNext s = .ok (some (lit, f, rest))) : rest.length < s.length := by
  unfold markupNext at h
  have hd := dropWhile_len_le (fun c => !isBrace c) s
  by_cases he : s.isEmpty = true
  · simp [he, pure, Except.pure] at h
  · have hpos : 0 < s.length := by
      cases s with
      | nil => simp at he
      | cons _ _ => simp
    simp only [he, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    revert h hd
    generalize s.dropWhile (fun c => !isBrace c) = d
    intro hd h
    rcases d with _ | ⟨c, _ | ⟨n, r⟩⟩
    · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h; simpa using hpos
    · simp only at h; split at h <;> cases h
    · simp only at h
      split at h
      · cases h
      · split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h; simp at hd ⊢; omega
        · revert h
          rcases hp : parseField (n :: r) with e | ⟨fld, rest'⟩
          · intro h; cases h
          · intro h
            simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, rfl⟩ := h
            have := parseField_len hp
            simp at this hd ⊢; omega

/-! ## `parse`: the lazy run -/

/-- How the iterator `_string.formatter_parser(s)` runs (`formatteriter_next`,
unicode_format.h:996-1060, one `MarkupIterator_next` per `next`): when `MarkupIterator_next` on
what is left raises, that exception ends the run with nothing more yielded; when it reports the
end, `StopIteration`; else the item it read (`parserItem`: literal, field name, format spec,
conversion) is yielded, and the run goes on from where it stopped. -/
inductive ParseIter : Str → PRun → Prop where
  | fail (s : Str) (e : PyExc) : markupNext s = .error e → ParseIter s ⟨[], some e⟩
  | stop (s : Str) : markupNext s = .ok none → ParseIter s ⟨[], none⟩
  | item (s lit : Str) (f : Option MField) (rest : Str) (r : PRun) :
      markupNext s = .ok (some (lit, f, rest)) → ParseIter rest r →
      ParseIter s ⟨parserItem lit f :: r.items, r.stop⟩

theorem parseIter_unique {s : Str} {r1 r2 : PRun} (h1 : ParseIter s r1) (h2 : ParseIter s r2) :
    r1 = r2 := by
  induction h1 generalizing r2 with
  | fail s e hm => cases h2 <;> simp_all
  | stop s hm => cases h2 <;> simp_all
  | item s lit f rest r hm _ ih =>
    cases h2 with
    | fail _ _ hm' => simp_all
    | stop _ hm' => simp_all
    | item _ lit' f' rest' r' hm' hi' =>
      rw [hm] at hm'
      simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hm'
      obtain ⟨rfl, rfl, rfl⟩ := hm'
      rw [ih hi']

theorem parserRun_iter : ∀ (fuel : Nat) (s : Str), s.length < fuel → ParseIter s (parserRun fuel s)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, s, h => by
    rcases hm : markupNext s with e | _ | ⟨lit, f, rest⟩
    · simp only [parserRun, hm]; exact .fail s e hm
    · simp only [parserRun, hm]; exact .stop s hm
    · simp only [parserRun, hm]
      exact .item s lit f rest _ hm (parserRun_iter fuel rest (by have := markupNext_len hm; omega))

/-- `Formatter.parse(format_string)`, `Lib/string/__init__.py:296-305`: `_string.formatter_parser`,
which refuses anything but a str (`TypeError('expected str, got NoneType')` and the like) before
iterating. For a str, an iterator consumed lazily: its run is exactly the `ParseIter` run (the
items, in order, that the successive `next` calls yield, then the exception of the first failing
`next` or the end), which is unique; so a parse error comes only after every item before it has
been yielded (`'{0.x}{'` yields `('', '0.x', '', None)` and then raises `ValueError("Single '{'
encountered in format string")`; `'ab{0}c{1!r:>3}}'` yields `('ab', '0', '', None)` and
`('c', '1', '>3', 'r')`, then `ValueError("Single '}' encountered in format string")`; both run
on 3.15.2). Every item has the documented shape `(literal, None, None, None)` or a field name and
spec (str) with a conversion that is None or one character; and `list()` of it is the whole
`formatterParser` run. -/
def ParseLazySpec : Prop :=
  fParse .none = .error (.typeError "expected str, got NoneType") ∧
  (∀ tp : String, fParse (.other tp) = .error (.typeError s!"expected str, got {tp}")) ∧
  (∀ s : Str, ∃ run : PRun, fParse (.str s) = .ok run ∧ ParseIter s run ∧
    formatterParser (s.length + 1) s [] =
      (match run.stop with | none => .ok run.items | some e => .error e) ∧
    ∀ it ∈ run.items, (it.2.1 = none ∧ it.2.2.1 = none ∧ it.2.2.2 = none) ∨
      (it.2.1.isSome ∧ it.2.2.1.isSome ∧ ∀ c ∈ it.2.2.2, c.length = 1)) ∧
  (∀ (s : Str) (r1 r2 : PRun), ParseIter s r1 → ParseIter s r2 → r1 = r2) ∧
  fParse (.str (L "{0.x}{")) =
    .ok ⟨[([], some (L "0.x"), some [], none)],
      some (.valueError "Single '{' encountered in format string")⟩ ∧
  fParse (.str (L "ab{0}c{1!r:>3}}")) =
    .ok ⟨[(L "ab", some (L "0"), some [], none), (L "c", some (L "1"), some (L ">3"), some (L "r"))],
      some (.valueError "Single '}' encountered in format string")⟩

theorem parseLazySpec_proven : ParseLazySpec := by
  refine ⟨rfl, fun _ => rfl, fun s => ⟨_, rfl, parserRun_iter _ s (Nat.lt_succ_self _), ?_,
    parserRun_shape _ s⟩, fun _ _ _ h1 h2 => parseIter_unique h1 h2, by decide +kernel,
    by decide +kernel⟩
  rw [parserRun_eager]
  rcases (parserRun (s.length + 1) s).stop with _ | e <;> simp

/-! ## `get_field`: the walk in primitive terms -/

/-- The text of a key as an attribute name (the field-name iterator gives a str for every
attribute step). -/
def FKey.attrName : FKey → Str
  | .str s => s
  | .int i => decStr i.toNat

/-- How the iterator of `_string.formatter_field_name_split(name)[1]` runs over the rest of the
name (`fieldnameiter_next`, unicode_format.h:1132-1172, one `FieldNameIterator_next`, :274-311,
per `next`): its exception ends the run; at the end of the text, `StopIteration`; else it yields
`(True, name)` for `.name`, `(False, n)` for `[n]` with decimal digits, `(False, key)` for any
other `[key]`, and goes on. -/
inductive NameIter : Str → List (Bool × FKey) → Option PyExc → Prop where
  | fail (r : Str) (e : PyExc) : fieldNameNext r = .error e → NameIter r [] (some e)
  | done (r : Str) : fieldNameNext r = .ok .done → NameIter r [] none
  | attr (r name r' : Str) (st : List (Bool × FKey)) (e : Option PyExc) :
      fieldNameNext r = .ok (.attr name r') → NameIter r' st e → NameIter r ((true, .str name) :: st) e
  | idx (r : Str) (n : Nat) (r' : Str) (st : List (Bool × FKey)) (e : Option PyExc) :
      fieldNameNext r = .ok (.item (.idx n) r') → NameIter r' st e → NameIter r ((false, .int n) :: st) e
  | key (r k r' : Str) (st : List (Bool × FKey)) (e : Option PyExc) :
      fieldNameNext r = .ok (.item (.name k) r') → NameIter r' st e → NameIter r ((false, .str k) :: st) e

theorem nameIter_unique {r : Str} {s1 s2 : List (Bool × FKey)} {e1 e2 : Option PyExc}
    (h1 : NameIter r s1 e1) (h2 : NameIter r s2 e2) : s1 = s2 ∧ e1 = e2 := by
  induction h1 generalizing s2 e2 with
  | fail r e hm => cases h2 <;> simp_all
  | done r hm => cases h2 <;> simp_all
  | attr r name r' st e hm _ ih =>
    cases h2 with
    | attr _ name' r'' st' e' hm' hi' =>
      rw [hm] at hm'; simp only [Except.ok.injEq, NameStep.attr.injEq] at hm'
      obtain ⟨rfl, rfl⟩ := hm'
      obtain ⟨rfl, rfl⟩ := ih hi'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | idx r n r' st e hm _ ih =>
    cases h2 with
    | idx _ n' r'' st' e' hm' hi' =>
      rw [hm] at hm'; simp only [Except.ok.injEq, NameStep.item.injEq, GKey.idx.injEq] at hm'
      obtain ⟨rfl, rfl⟩ := hm'
      obtain ⟨rfl, rfl⟩ := ih hi'; exact ⟨rfl, rfl⟩
    | _ => simp_all
  | key r k r' st e hm _ ih =>
    cases h2 with
    | key _ k' r'' st' e' hm' hi' =>
      rw [hm] at hm'; simp only [Except.ok.injEq, NameStep.item.injEq, GKey.name.injEq] at hm'
      obtain ⟨rfl, rfl⟩ := hm'
      obtain ⟨rfl, rfl⟩ := ih hi'; exact ⟨rfl, rfl⟩
    | _ => simp_all

theorem fieldNameNext_len {r : Str} {st : NameStep} (h : fieldNameNext r = .ok st) :
    match st with
    | .done => True
    | .attr _ r' => r'.length < r.length
    | .item _ r' => r'.length < r.length := by
  cases r with
  | nil => simp only [fieldNameNext, Except.ok.injEq] at h; subst h; trivial
  | cons c t =>
    simp only [fieldNameNext] at h
    split at h
    · split at h
      · cases h
      · simp only [Except.ok.injEq] at h; subst h
        have := dropWhile_len_le (fun c => !isFieldStop c) t
        simp only [attrName, List.length_cons]; omega
    · split at h
      · revert h
        rcases hi : fieldInteger (t.takeWhile (· != 93)) with e | idx
        · simp only [bind, Except.bind]; split <;> intro h <;> cases h
        · have h1 := dropWhile_len_le (· != 93) t
          have h2 := List.length_tail (l := t.dropWhile (· != 93))
          simp only [bind, Except.bind]
          split
          · intro h; cases h
          · split
            · intro h; cases h
            · split <;> intro h <;> simp only [Except.ok.injEq] at h <;> subst h <;>
                simp only [List.length_cons] <;> omega
      · cases h

/-- One step of the loop at `Lib/string/__init__.py:318-322`: `getattr(obj, i)` when `is_attr`,
else `obj[i]`. -/
def walkStep {O : Type} (B : FB O) (o : O) (st : Bool × FKey) : Py O :=
  if st.1 then B.getattr o st.2.attrName else B.getitem o st.2

theorem walkRest_iter {O : Type} (B : FB O) : ∀ (fuel : Nat) (r : Str), r.length < fuel →
    ∃ (steps : List (Bool × FKey)) (stop : Option PyExc), NameIter r steps stop ∧
      ∀ o : O, walkRest B fuel o r =
        match steps.foldlM (walkStep B) o with
        | .error e => .error e
        | .ok o' =>
          match stop with
          | some e => .error e
          | none => .ok o'
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, r, h => by
    have hlen := @fieldNameNext_len r
    rcases hm : fieldNameNext r with e | (_ | ⟨name, r'⟩ | ⟨(n | k), r'⟩)
    · exact ⟨[], some e, .fail r e hm, fun o => by simp only [walkRest, hm, bind, Except.bind]; rfl⟩
    · exact ⟨[], none, .done r hm, fun o => by simp only [walkRest, hm, bind, Except.bind]; rfl⟩
    · have hl : r'.length < fuel := by have := hlen hm; simp only at this; omega
      obtain ⟨st, stop, hI, hW⟩ := walkRest_iter B fuel r' hl
      refine ⟨(true, .str name) :: st, stop, .attr r name r' st stop hm hI, fun o => ?_⟩
      simp only [walkRest, hm, bind, Except.bind, List.foldlM_cons, walkStep, FKey.attrName,
        ↓reduceIte]
      rcases B.getattr o name with e | o'
      · rfl
      · exact hW o'
    · have hl : r'.length < fuel := by have := hlen hm; simp only at this; omega
      obtain ⟨st, stop, hI, hW⟩ := walkRest_iter B fuel r' hl
      refine ⟨(false, .int n) :: st, stop, .idx r n r' st stop hm hI, fun o => ?_⟩
      simp only [walkRest, hm, bind, Except.bind, List.foldlM_cons, walkStep, Bool.false_eq_true,
        ↓reduceIte]
      rcases B.getitem o (.int n) with e | o'
      · rfl
      · exact hW o'
    · have hl : r'.length < fuel := by have := hlen hm; simp only at this; omega
      obtain ⟨st, stop, hI, hW⟩ := walkRest_iter B fuel r' hl
      refine ⟨(false, .str k) :: st, stop, .key r k r' st stop hm hI, fun o => ?_⟩
      simp only [walkRest, hm, bind, Except.bind, List.foldlM_cons, walkStep, Bool.false_eq_true,
        ↓reduceIte]
      rcases B.getitem o (.str k) with e | o'
      · rfl
      · exact hW o'

/-- `Formatter.get_field(field_name, args, kwargs)`, `Lib/string/__init__.py:307-323`, for every
`self`, builtins and input: `first, rest = _string.formatter_field_name_split(field_name)` gives
`firstKey` (its `ValueError` before any call) and an iterator over the text from the first `.` or
`[`, whose run (`NameIter`, unique) is the steps `(is_attr, i)` it yields and how it ends; then
`obj = self.get_value(first, args, kwargs)` (its exception propagates); then for each
`(is_attr, i)` in order, `obj = getattr(obj, i)` if `is_attr` else `obj = obj[i]`, the first
exception ending the call; then the iterator's own exception, if it ended with one (so
`'0.a.'` raises the `AttributeError` of `getattr(0, 'a')` and `'0.real.'` the
`ValueError('Empty attribute in format string')` after `getattr(0, 'real')`, both run on
3.15.2); else `(obj, first)`. `'0[0].real'` walks `[(False, 0), (True, 'real')]`. -/
def GetFieldWalkSpec : Prop :=
  (∀ {O : Type} (B : FB O) (self : FSelf O) (fn : Str) (args kwargs : O),
    ∃ (steps : List (Bool × FKey)) (stop : Option PyExc),
      NameIter (fn.dropWhile (fun c => !(c == 91 || c == 46))) steps stop ∧
      fGetField B self fn args kwargs =
        match firstKey fn with
        | .error e => .error e
        | .ok first =>
          match self.getValue first args kwargs with
          | .error e => .error e
          | .ok obj =>
            match steps.foldlM (fun o (st : Bool × FKey) =>
                if st.1 then B.getattr o st.2.attrName else B.getitem o st.2) obj with
            | .error e => .error e
            | .ok o =>
              match stop with
              | some e => .error e
              | none => .ok (o, first)) ∧
  (∀ (r : Str) (s1 s2 : List (Bool × FKey)) (e1 e2 : Option PyExc),
    NameIter r s1 e1 → NameIter r s2 e2 → s1 = s2 ∧ e1 = e2) ∧
  NameIter (L ".a.") [(true, .str (L "a"))] (some (.valueError "Empty attribute in format string")) ∧
  NameIter (L "[0].real") [(false, .int 0), (true, .str (L "real"))] none

theorem getFieldWalkSpec_proven : GetFieldWalkSpec := by
  refine ⟨fun {O} B self fn args kwargs => ?_, fun _ _ _ _ _ h1 h2 => nameIter_unique h1 h2,
    .attr (L ".a.") (L "a") (L ".") _ _ (by decide +kernel) (.fail (L ".") _ (by decide +kernel)),
    .idx (L "[0].real") 0 (L ".real") _ _ (by decide +kernel)
      (.attr (L ".real") (L "real") [] _ _ (by decide +kernel) (.done [] (by decide +kernel)))⟩
  obtain ⟨steps, stop, hI, hW⟩ := walkRest_iter B ((fnsRest fn).length + 1) (fnsRest fn)
    (Nat.lt_succ_self _)
  refine ⟨steps, stop, hI, ?_⟩
  unfold fGetField
  rw [fnsFirst_spec]
  rcases firstKey fn with e | first
  · rfl
  · dsimp only
    show (self.getValue first args kwargs >>= _) = _
    rcases self.getValue first args kwargs with e | obj
    · rfl
    · dsimp only
      show (walkRest B _ obj _ >>= _) = _
      rw [hW obj]
      have : (fun o (st : Bool × FKey) => if st.1 then B.getattr o st.2.attrName else B.getitem o st.2) =
        walkStep B := rfl
      rw [this]
      rcases steps.foldlM (walkStep B) obj with e | o
      · rfl
      · rcases stop with _ | e <;> rfl

/-! ## `format` -/

/-- `Formatter.format(format_string, /, *args, **kwargs)`, `Lib/string/__init__.py:209-210`, for
every `self`, builtins and call: with no positional argument,
`TypeError("Formatter.format() missing 1 required positional argument: 'format_string'")` (also
when `format_string` is passed by keyword, run on 3.15.2), with nothing called; else one call of
`self.vformat` with the first positional argument as `format_string`, the tuple of the other
positional arguments as `args` and the dict of every keyword argument (a `format_string` keyword
included: `format('{format_string}', format_string='y')` is `'y'` on 3.15.2) as `kwargs`, whose
result or exception is the call's. When `self.vformat` is `Formatter`'s own (`fVformat` of some
`self'`), that is `VformatExact`'s: one `_vformat` with an empty set and depth 2, then
`check_unused_args`. -/
def FormatSpec : Prop :=
  ∀ {O : Type} (B : FB O) (self : FSelf O) (fsOf : O → FS) (kw : List (Str × O)),
    fFormatCall B self fsOf [] kw =
      .error (.typeError "Formatter.format() missing 1 required positional argument: 'format_string'") ∧
    ∀ (f : O) (rest : List O),
      fFormatCall B self fsOf (f :: rest) kw = self.vformat (fsOf f) (B.tuple rest) (B.dict kw) ∧
      ∀ self' : FSelf O, self.vformat = fVformat self' →
        fFormatCall B self fsOf (f :: rest) kw =
          match self'.vformatI (fsOf f) (B.tuple rest) (B.dict kw) [] 2 (.idx 0) with
          | .error e => .error e
          | .ok (result, _, used) =>
            match self'.checkUnused used (B.tuple rest) (B.dict kw) with
            | .error e => .error e
            | .ok () => .ok result

theorem formatSpec_proven : FormatSpec := by
  intro O B self fsOf kw
  refine ⟨rfl, fun f rest => ⟨rfl, fun self' h => ?_⟩⟩
  show self.vformat (fsOf f) (B.tuple rest) (B.dict kw) = _
  rw [h]
  exact vformatExact_proven self' (fsOf f) (B.tuple rest) (B.dict kw)

end PyLean.TextLibs.StringMod
