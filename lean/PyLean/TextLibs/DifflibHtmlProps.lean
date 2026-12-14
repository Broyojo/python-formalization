import PyLean.TextLibs.DifflibHtml
import PyLean.Binary64.Props2

/-!
Whole-body theorems for the small functions of `DifflibHtml.lean`.
-/

namespace PyLean.TextLibs.Difflib

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-! ### `_calculate_ratio` -/

/-- `_calculate_ratio(matches, length)` (`Lib/difflib.py:40-43`) for every pair of ints: `1.0` for a zero
`length`; otherwise `OverflowError` when `matches`, then `length`, is past `DBL_MAX`, else
`2.0 * float(matches) / float(length)` in binary64. When both are below `2**52` and `2**53` that is the
exact quotient `2 * matches / length` rounded once (a signed zero for `matches == 0`), and on the
naturals the reviewed models use (`calcRatio`) it is what the 3.15.2 body returns. -/
def CalcRatioBody : Prop :=
  ∀ m l : Int,
    calcRatioPy m l =
      (if l = 0 then .ok F64.one
       else if (F64.ofInt m).isInf then .error (.overflowError "int too large to convert to float")
       else if (F64.ofInt l).isInf then .error (.overflowError "int too large to convert to float")
       else .ok (F64.div (F64.mul two (F64.ofInt m)) (F64.ofInt l))) ∧
    (l ≠ 0 → m.natAbs < 2 ^ 52 → l.natAbs < 2 ^ 53 →
      calcRatioPy m l = .ok (if m = 0 then F64.zero (decide (l < 0)) else F64.ofRat (2 * m / l))) ∧
    (∀ a b : Nat, (a : Int) = m → (b : Int) = l → (F64.ofInt m).isInf = false → (F64.ofInt l).isInf = false →
      calcRatioPy m l = .ok (calcRatio a b))

theorem two_facts : two.isFinite = true ∧ two.toRat = 2 ∧ two.sign = false ∧ two.isZero = false := by
  decide +kernel

theorem sign_of_toRat {x : F64} (hx : x.isFinite = true) (hz : x.isZero = false) :
    x.sign = decide (x.toRat < 0) := by
  have hv : 0 < (x.mant : Rat) * pw x.lsbExp := Rat.mul_pos (natCast_pos' (mant_pos_of_not_zero hz)) (pw_pos _)
  rw [toRat_of_finite hx]
  cases x.sign <;> simp <;> grind

theorem calcRatioBody_proven : CalcRatioBody := by
  intro m l
  have hgen : calcRatioPy m l =
      (if l = 0 then .ok F64.one
       else if (F64.ofInt m).isInf then .error (.overflowError "int too large to convert to float")
       else if (F64.ofInt l).isInf then .error (.overflowError "int too large to convert to float")
       else .ok (F64.div (F64.mul two (F64.ofInt m)) (F64.ofInt l))) := by
    unfold calcRatioPy PyLong_AsDouble
    by_cases hl : l = 0
    · simp [hl]
    · simp only [hl, if_false, ne_eq, not_false_eq_true, if_true]
      cases (F64.ofInt m).isInf <;> cases (F64.ofInt l).isInf <;> rfl
  refine ⟨hgen, ?_, ?_⟩
  · intro hl hm hl2
    rw [hgen, if_neg hl]
    have hm' : m.natAbs < 2 ^ 53 := by omega
    obtain ⟨fm, rm⟩ := ofInt_small hm'
    obtain ⟨fl, rl⟩ := ofInt_small hl2
    obtain ⟨f2, r2, s2, _⟩ := two_facts
    rw [isInf_false_of_finite fm, isInf_false_of_finite fl]
    simp only [Bool.false_eq_true, if_false]
    rw [mul_of_finite f2 fm, r2, rm]
    have hlz : (F64.ofInt l).isZero = false := by
      cases h : (F64.ofInt l).isZero
      · rfl
      · exfalso; rw [isZero_iff_toRat fl, rl] at h; exact hl (by exact_mod_cast h)
    by_cases h0 : m = 0
    · subst h0
      have hz : F64.ofInt 0 = F64.zero false := by decide +kernel
      rw [hz, zero_sign, s2, if_pos (by simp)]
      simp only [bne_self_eq_false]
      rw [div_of_finite (zero_isFinite _) fl hlz, zero_toRat]
      have h00 : (0 : Rat) / (F64.ofInt l).toRat = 0 := by rw [Rat.div_def, Rat.zero_mul]
      rw [if_pos h00, zero_sign]
      have hs : (F64.ofInt l).sign = decide (l < 0) := by
        rw [sign_of_toRat fl hlz, rl]
        simp only [decide_eq_decide]
        exact_mod_cast Iff.rfl
      rw [hs]
      cases decide (l < 0) <;> rfl
    · have hq : (2 : Rat) * (m : Rat) ≠ 0 := by
        have : (m : Rat) ≠ 0 := by exact_mod_cast h0
        grind
      rw [if_neg hq, if_neg h0]
      have h2m : (2 * m).natAbs < 2 ^ 53 := by omega
      obtain ⟨f2m, r2m⟩ := ofInt_small h2m
      have hc : (2 * (m : Rat)) = ((2 * m : Int) : Rat) := by simp [Rat.intCast_mul]
      have e2 : F64.ofRat (2 * (m : Rat)) = F64.ofInt (2 * m) := by
        rw [hc]; rfl
      rw [e2, div_of_finite f2m fl hlz, r2m, rl]
      have hq2 : ((2 * m : Int) : Rat) / (l : Rat) ≠ 0 := by
        have : (l : Rat) ≠ 0 := by exact_mod_cast hl
        have hq' : ((2 * m : Int) : Rat) ≠ 0 := by push_cast; exact hq
        intro h
        have := congrArg (· * (l : Rat)) h
        simp only [Rat.zero_mul] at this
        rw [Rat.div_mul_cancel ‹(l : Rat) ≠ 0›] at this
        exact hq' this
      rw [if_neg hq2, hc]
  · intro a b ha hb hmi hli
    rw [hgen]
    unfold calcRatio
    subst ha; subst hb
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have : ((b : Nat) : Int) ≠ 0 := by exact_mod_cast hb0
      simp [this, hb0, hmi, hli]

/-! ### `IS_CHARACTER_JUNK` -/

/-- `IS_CHARACTER_JUNK(ch, ws)` (`Lib/difflib.py:1067-1083`): on a `str` `ws`, whether `ch` occurs in it as
a substring (`c <:+: w`: some `s ++ c ++ t` is `w`; so `''` and `' \t'` are junk too); `TypeError` naming the type of a non-`str` `ch`; for any
other container, its own `in` test, failure included. With the default `ws`, exactly `''`, `' '`, `'\t'`
and `' \t'` are junk. -/
def IsCharJunkBody : Prop :=
  (∀ c w : Str, isCharJunkPy (.str c) (.str w) = .ok (decide (c <:+: w))) ∧
  (∀ (ty : String) (w : Str), isCharJunkPy (.other ty) (.str w) =
    .error (.typeError s!"'in <string>' requires string as left operand, not {ty.take 100}")) ∧
  (∀ (ch : ChArg) (f : ChArg → Py Bool), isCharJunkPy ch (.other f) = f ch) ∧
  (∀ c : Str, isCharJunkPy (.str c) wsDefault = .ok (decide (c = [] ∨ c = [32] ∨ c = [9] ∨ c = [32, 9])))

theorem infix_two (c : Str) : c <:+: [32, 9] ↔ (c = [] ∨ c = [32] ∨ c = [9] ∨ c = [32, 9]) := by
  constructor
  · intro ⟨s, t, h⟩
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    match s, c, t, h with
    | [], [], _, _ => exact Or.inl rfl
    | [], [a], t, h => simp at h; exact Or.inr (Or.inl (by rw [h.1]))
    | [], [a, b], t, h => simp at h; exact Or.inr (Or.inr (Or.inr (by rw [h.1, h.2.1])))
    | [_], [], _, _ => exact Or.inl rfl
    | [x], [a], t, h => simp at h; exact Or.inr (Or.inr (Or.inl (by rw [h.2.1])))
    | [_, _], [], _, _ => exact Or.inl rfl
    | [], _ :: _ :: _ :: _, _, h => simp at h
    | [_], _ :: _ :: _, _, h => simp at h
    | [_, _], _ :: _, _, h => simp at h
    | _ :: _ :: _ :: _, _, _, h => simp at h
  · rintro (h | h | h | h) <;> subst h
    · exact ⟨[], [32, 9], rfl⟩
    · exact ⟨[], [9], rfl⟩
    · exact ⟨[32], [], rfl⟩
    · exact ⟨[], [], rfl⟩

theorem isCharJunkBody_proven : IsCharJunkBody := by
  refine ⟨fun c w => rfl, fun ty w => rfl, fun ch f => rfl, fun c => ?_⟩
  show Except.ok (decide (c <:+: [32, 9])) = _
  simp only [decide_eq_decide.2 (infix_two c)]

/-! ### `_keep_original_ws` -/

/-- `_keep_original_ws(s, tag_s)` (`Lib/difflib.py:718-723`): as long as the shorter string, and at each
position the character of `s` where the tag is a space and that character is white space
(`str.isspace`), else the tag. -/
def KeepWsBody : Prop :=
  ∀ s tags : Str, ∀ i : Nat, (keepWs s tags)[i]? =
    match s[i]?, tags[i]? with
    | some c, some t => some (if t = 32 ∧ UnicodeObj.isSpace c = true then c else t)
    | _, _ => none

theorem keepWsBody_proven : KeepWsBody := by
  intro s tags i
  simp only [keepWs, List.getElem?_map, List.zip, List.getElem?_zipWith]
  cases s[i]? <;> cases tags[i]? <;> simp [Bool.and_eq_true, beq_iff_eq]

/-! ### The range formatters -/

/-- `_format_range_unified(start, stop)` (`Lib/difflib.py:1090-1099`) for every pair of ints: `str(start+1)`
for a range of one line, `'start,0'` for an empty one, else `'start+1,length'`, each `str` refusing more
than 4300 digits (`44` is the comma). On naturals with `start <= stop` it returns what `hunkU` prints. -/
def FmtRangeUBody : Prop :=
  (∀ start stop : Int, fmtRangeUPy start stop =
      if stop - start = 1 then intStr (start + 1)
      else if stop = start then
        match intStr start with
        | .error e => .error e
        | .ok b =>
          match intStr 0 with
          | .error e => .error e
          | .ok l => .ok (b ++ [44] ++ l)
      else
        match intStr (start + 1) with
        | .error e => .error e
        | .ok b =>
          match intStr (stop - start) with
          | .error e => .error e
          | .ok l => .ok (b ++ [44] ++ l)) ∧
  (∀ start stop : Nat, start ≤ stop → ∀ r, fmtRangeUPy start stop = .ok r → r = fmtRangeU start stop)

/-- `_format_range_context(start, stop)` (`Lib/difflib.py:1183-1192`) for every pair of ints: `str(start)` for
an empty range, `str(start+1)` for one line or a negative length, else `'start+1,stop'`. On naturals with
`start <= stop` it returns what `hunkC` prints. -/
def FmtRangeCBody : Prop :=
  (∀ start stop : Int, fmtRangeCPy start stop =
      if stop = start then intStr start
      else if stop - start ≤ 1 then intStr (start + 1)
      else
        match intStr (start + 1) with
        | .error e => .error e
        | .ok b =>
          match intStr stop with
          | .error e => .error e
          | .ok l => .ok (b ++ [44] ++ l)) ∧
  (∀ start stop : Nat, start ≤ stop → ∀ r, fmtRangeCPy start stop = .ok r → r = fmtRangeC start stop)

theorem num_eq_decS (n : Nat) : num n = decS n := by
  show (Nat.repr n).toList.map Char.toNat = _
  simp [decS, Nat.repr]

theorem intStr_nat {n : Nat} {r : Str} (h : intStr n = .ok r) : r = num n := by
  unfold intStr at h
  split at h
  · cases h
  · cases h; rw [num_eq_decS]

theorem fmtRangeUBody_proven : FmtRangeUBody := by
  refine ⟨fun start stop => ?_, fun start stop hle r h => ?_⟩
  · unfold fmtRangeUPy
    by_cases h1 : stop - start = 1
    · simp only [h1, if_true]
    · by_cases h2 : stop = start
      · subst h2
        have e : stop - stop = 0 := by omega
        have e2 : stop + 1 - 1 = stop := by omega
        simp only [h1, e, e2, if_true, if_false]
        rfl
      · have h3 : stop - start ≠ 0 := by omega
        simp only [h1, h3, h2, if_false]
        rfl
  · unfold fmtRangeU
    unfold fmtRangeUPy at h
    by_cases h1 : stop - start = 1
    · have : ((stop : Int) - start) = 1 := by omega
      rw [if_pos this] at h
      rw [if_pos h1]
      have := intStr_nat (n := start + 1) (by exact_mod_cast h)
      exact this
    · have : ((stop : Int) - start) ≠ 1 := by omega
      rw [if_neg this] at h
      rw [if_neg h1]
      by_cases h2 : stop - start = 0
      · have h2' : ((stop : Int) - start) = 0 := by omega
        simp only [h2', if_true] at h
        simp only [h2, if_true]
        have e1 : ((start : Int) + 1 - 1) = ((start + 1 - 1 : Nat) : Int) := by omega
        rw [e1] at h
        split at h
        · cases h
        · rename_i b hb
          split at h
          · cases h
          · rename_i l hl
            cases h
            rw [intStr_nat hb, intStr_nat (n := 0) hl]
      · have h2' : ((stop : Int) - start) ≠ 0 := by omega
        simp only [h2', if_false] at h
        simp only [h2, if_false]
        have e1 : ((start : Int) + 1) = ((start + 1 : Nat) : Int) := by omega
        have e2 : ((stop : Int) - start) = ((stop - start : Nat) : Int) := by omega
        rw [e1, e2] at h
        split at h
        · cases h
        · rename_i b hb
          split at h
          · cases h
          · rename_i l hl
            cases h
            rw [intStr_nat hb, intStr_nat hl]

theorem fmtRangeCBody_proven : FmtRangeCBody := by
  refine ⟨fun start stop => ?_, fun start stop hle r h => ?_⟩
  · unfold fmtRangeCPy
    by_cases h2 : stop = start
    · subst h2
      have e : stop - stop = 0 := by omega
      have e2 : stop + 1 - 1 = stop := by omega
      have e3 : (0 : Int) ≤ 1 := by omega
      simp only [e, e2, e3, if_true]
    · have h3 : stop - start ≠ 0 := by omega
      simp only [h3, if_false, h2]
      by_cases h4 : stop - start ≤ 1
      · simp only [h4, if_true]
      · have : start + 1 + (stop - start) - 1 = stop := by omega
        simp only [h4, if_false, this]
        rfl
  · unfold fmtRangeC
    unfold fmtRangeCPy at h
    by_cases h2 : stop - start = 0
    · have h2' : ((stop : Int) - start) = 0 := by omega
      simp only [h2', if_true] at h
      simp only [h2, if_true]
      rw [if_pos (by omega)] at h
      rw [if_pos (by omega)]
      have e1 : ((start : Int) + 1 - 1) = ((start + 1 - 1 : Nat) : Int) := by omega
      rw [e1] at h
      exact intStr_nat h
    · have h2' : ((stop : Int) - start) ≠ 0 := by omega
      simp only [h2', if_false] at h
      simp only [h2, if_false]
      by_cases h4 : stop - start ≤ 1
      · rw [if_pos (by omega)] at h
        rw [if_pos h4]
        have e1 : ((start : Int) + 1) = ((start + 1 : Nat) : Int) := by omega
        rw [e1] at h
        exact intStr_nat h
      · rw [if_neg (by omega)] at h
        rw [if_neg h4]
        have e1 : ((start : Int) + 1) = ((start + 1 : Nat) : Int) := by omega
        have e2 : ((start : Int) + 1 + (stop - start) - 1) = ((start + 1 + (stop - start) - 1 : Nat) : Int) := by omega
        rw [e2, e1] at h
        split at h
        · cases h
        · rename_i b hb
          split at h
          · cases h
          · rename_i l hl
            cases h
            rw [intStr_nat hb, intStr_nat hl]

/-! ### `HtmlDiff`: `_make_prefix`, `_format_line`, `_tab_newline_replace`, `__init__` -/

/-- `_make_prefix()` (`Lib/difflib.py:1937-1946`): `self._prefix` becomes `['from<n>_', 'to<n>_']` for the class
attribute `HtmlDiff._default_prefix == n`, which goes up by one; for an `n` past the `str` limit, the
`ValueError` of `'%d'`, with nothing changed. -/
def MakePrefixBody : Prop :=
  ∀ (h : HD) (dp : Int), makePrefix h dp =
    if (Nat.toDigits 10 dp.natAbs).length > 4300 then .error (.valueError strLimitMsg)
    else .ok ({ h with pfx := some (toStr "from" ++ decS dp ++ [95], toStr "to" ++ decS dp ++ [95]) }, dp + 1)

theorem makePrefixBody_proven : MakePrefixBody := by
  intro h dp
  unfold makePrefix intStr
  by_cases hd : (Nat.toDigits 10 dp.natAbs).length > 4300
  · simp only [hd, if_true]
  · simp only [hd, if_false]

/-- One character of a cell, `Lib/difflib.py:1926-1929`. -/
def escOne (c : Nat) : Str :=
  if c = 38 then toStr "&amp;" else if c = 62 then toStr "&gt;" else if c = 60 then toStr "&lt;"
  else if c = 32 then toStr "&nbsp;" else [c]

/-- The text cell of `_format_line`. -/
def cellOf (flag : Option Bool) (text : Str) : Str :=
  toStr "<td" ++ (if flag = some true then toStr " class=\"diff_changed\" " else toStr " ") ++
    toStr "nowrap=\"nowrap\">" ++ rstripS (text.flatMap escOne) ++ toStr "</td>"

/-- `_format_line(side, flag, linenum, text)` (`Lib/difflib.py:1911-1935`) on every line number, side, flag and
text. The text has `&`, `>`, `<` and spaces escaped in one pass (`&` first, so no escape is escaped again),
then trailing white space stripped; the flag adds `class="diff_changed"` when true. An int line number
gives the anchor `id="<prefix[side]><n>"`, where `side` indexes a list of two (so `-1` and `-2` work and
anything else is an `IndexError`), after the `str` limit and before `self._prefix` exists, an
`AttributeError`; a `str` line number (`''`, `'>'`) is printed as it is and `None` as `None`, with no
anchor. -/
def FormatLineBody : Prop :=
  ∀ (h : HD) (side : Int) (flag : Option Bool) (text : Str),
    (∀ n : Int, formatLine h side flag (.int n) text =
      if (Nat.toDigits 10 n.natAbs).length > 4300 then .error (.valueError strLimitMsg)
      else match h.pfx with
        | none => .error noPrefix
        | some (f, t) =>
          if side = 0 ∨ side = -2 then
            .ok (toStr "<td class=\"diff_header\"" ++ (toStr " id=\"" ++ f ++ decS n ++ toStr "\"") ++ toStr ">" ++
              decS n ++ toStr "</td>" ++ cellOf flag text)
          else if side = 1 ∨ side = -1 then
            .ok (toStr "<td class=\"diff_header\"" ++ (toStr " id=\"" ++ t ++ decS n ++ toStr "\"") ++ toStr ">" ++
              decS n ++ toStr "</td>" ++ cellOf flag text)
          else .error (.indexError "list index out of range")) ∧
    (∀ s : Str, formatLine h side flag (.str s) text =
      .ok (toStr "<td class=\"diff_header\"" ++ [] ++ toStr ">" ++ s ++ toStr "</td>" ++ cellOf flag text)) ∧
    formatLine h side flag .none text =
      .ok (toStr "<td class=\"diff_header\"" ++ [] ++ toStr ">" ++ toStr "None" ++ toStr "</td>" ++ cellOf flag text)

theorem rep1_append (c : Nat) (n a b : Str) : replace1 c n (a ++ b) = replace1 c n a ++ replace1 c n b := by
  simp [replace1, List.flatMap_append]

theorem esc_cons (c : Nat) (r : Str) :
    replace1 32 (toStr "&nbsp;") (escapeHtml (c :: r)) =
      replace1 32 (toStr "&nbsp;") (escapeHtml [c]) ++ replace1 32 (toStr "&nbsp;") (escapeHtml r) := by
  unfold escapeHtml
  rw [show c :: r = [c] ++ r from rfl, rep1_append, rep1_append, rep1_append, rep1_append]

theorem esc_one (c : Nat) : replace1 32 (toStr "&nbsp;") (escapeHtml [c]) = escOne c := by
  unfold escOne
  by_cases h1 : c = 38
  · subst h1; decide +kernel
  by_cases h2 : c = 62
  · subst h2; decide +kernel
  by_cases h3 : c = 60
  · subst h3; decide +kernel
  by_cases h4 : c = 32
  · subst h4; decide +kernel
  simp [escapeHtml, replace1, h1, h2, h3, h4]

theorem esc_flat (t : Str) : replace1 32 (toStr "&nbsp;") (escapeHtml t) = t.flatMap escOne := by
  induction t with
  | nil => rfl
  | cons c r ih => rw [esc_cons, esc_one, ih, List.flatMap_cons]

theorem formatLineBody_proven : FormatLineBody := by
  intro h side flag text
  have hc : rstripS (replace1 32 (toStr "&nbsp;") (escapeHtml text)) = rstripS (text.flatMap escOne) := by
    rw [esc_flat]
  refine ⟨fun n => ?_, fun s => ?_, ?_⟩
  · unfold formatLine intStr
    by_cases hd : (Nat.toDigits 10 n.natAbs).length > 4300
    · simp only [hd, if_true]
    · simp only [hd, if_false]
      cases hp : h.pfx with
      | none => rfl
      | some p =>
        obtain ⟨f, t⟩ := p
        unfold prefixAt
        by_cases s0 : side = 0 ∨ side = -2
        · simp only [s0, if_true, cellOf, hc]
        · by_cases s1 : side = 1 ∨ side = -1
          · simp only [s0, s1, if_true, if_false, cellOf, hc]
          · simp only [s0, s1, if_false]
  · unfold formatLine; simp only [cellOf, hc]
  · unfold formatLine; simp only [cellOf, hc]

/-- One pass over a line: a tab becomes tab characters up to the next multiple of `ts` (none when
`ts <= 0`), a space or a NUL becomes a space, `\n` and `\r` go back to column 0. -/
def tabFill (ts : Int) : Nat → Str → Str
  | _, [] => []
  | col, c :: r =>
    if c = 9 then
      if ts > 0 then
        let incr := ts.toNat - col % ts.toNat
        List.replicate incr 9 ++ tabFill ts (col + incr) r
      else tabFill ts col r
    else if c = 10 ∨ c = 13 then c :: tabFill ts 0 r
    else (if c = 0 then 32 else c) :: tabFill ts (col + 1) r

/-- `_tab_newline_replace(fromlines, tolines)` (`Lib/difflib.py:1784-1805`): every line in one pass of
`tabFill` (tabs filled with tab characters to the tab stops of `self._tabsize`, which is what the docstring
promises, and a NUL of the input turned into a space along with the hidden spaces), then its trailing
newlines dropped. A `tabsize` that is not an int, or not a C int, raises at the first line, and only when
there is one. -/
def TabReplaceBody : Prop :=
  ∀ (h : HD) (fl tl : List Str),
    tabNewlineReplace h fl tl =
      match h.tabsize with
      | .other ty =>
        if fl = [] ∧ tl = [] then .ok ([], [])
        else .error (.typeError s!"'{ty}' object cannot be interpreted as an integer")
      | .int n =>
        if n < -2147483648 ∨ n > 2147483647 then
          (if fl = [] ∧ tl = [] then .ok ([], []) else .error (.overflowError "Python int too large to convert to C int"))
        else .ok (fl.map (fun l => rstripNL (tabFill n 0 l)), tl.map (fun l => rstripNL (tabFill n 0 l)))

theorem rep1_rep (c d : Nat) (n : Str) (k : Nat) (h : d ≠ c) : replace1 c n (List.replicate k d) = List.replicate k d := by
  induction k with
  | zero => rfl
  | succ k ih => simp [replace1, List.replicate_succ, h] at ih ⊢; exact ih

theorem rep1_rep_self (c : Nat) (n : Nat) (k : Nat) : replace1 c [n] (List.replicate k c) = List.replicate k n := by
  induction k with
  | zero => rfl
  | succ k ih => simp [replace1, List.replicate_succ] at ih ⊢; exact ih

theorem tab_pass (ts : Int) (l : Str) : ∀ col,
    replace1 0 [32] (replace1 32 [9] (expandGo ts col (replace1 32 [0] l))) = tabFill ts col l := by
  induction l with
  | nil => intro col; rfl
  | cons c r ih =>
    intro col
    by_cases h32 : c = 32
    · subst h32
      have hr : replace1 32 [0] (32 :: r) = 0 :: replace1 32 [0] r := by simp [replace1]
      rw [hr]
      simp only [expandGo, tabFill]
      simp only [show ¬ ((0 : Nat) = 9) by decide, show ¬ ((0 : Nat) = 10 ∨ (0 : Nat) = 13) by decide,
        show ¬ ((32 : Nat) = 9) by decide, show ¬ ((32 : Nat) = 10 ∨ (32 : Nat) = 13) by decide, if_false]
      rw [show (0 : Nat) :: expandGo ts (col + 1) (replace1 32 [0] r) = [0] ++ expandGo ts (col + 1) (replace1 32 [0] r) from rfl,
        rep1_append, rep1_append, ih]
      rfl
    · have hr : replace1 32 [0] (c :: r) = c :: replace1 32 [0] r := by simp [replace1, h32]
      rw [hr]
      by_cases h9 : c = 9
      · subst h9
        by_cases hp : ts > 0
        · simp only [expandGo, tabFill, if_true, hp]
          rw [rep1_append, rep1_append, rep1_rep_self, rep1_rep 0 9 _ _ (by decide), ih]
        · simp only [expandGo, tabFill, if_true, hp, if_false]
          exact ih col
      · by_cases hn : c = 10 ∨ c = 13
        · simp only [expandGo, tabFill, h9, hn, if_true, if_false]
          rw [show c :: expandGo ts 0 (replace1 32 [0] r) = [c] ++ expandGo ts 0 (replace1 32 [0] r) from rfl,
            rep1_append, rep1_append, ih]
          rcases hn with hn | hn <;> subst hn <;> rfl
        · simp only [expandGo, tabFill, h9, hn, if_false]
          rw [show c :: expandGo ts (col + 1) (replace1 32 [0] r) = [c] ++ expandGo ts (col + 1) (replace1 32 [0] r) from rfl,
            rep1_append, rep1_append, ih]
          by_cases h0 : c = 0
          · subst h0; rfl
          · simp [replace1, h0, h32]

theorem mapM_ok {β γ : Type} (f : β → Py γ) (g : β → γ) (hf : ∀ x, f x = .ok (g x)) :
    ∀ l : List β, l.mapM f = .ok (l.map g) := by
  intro l
  induction l with
  | nil => rfl
  | cons x r ih => simp [List.mapM_cons, hf, ih]; rfl

theorem mapM_err {β γ : Type} (f : β → Py γ) (e : PyExc) (hf : ∀ x, f x = .error e) :
    ∀ l : List β, l.mapM f = if l = [] then .ok [] else .error e := by
  intro l
  cases l with
  | nil => rfl
  | cons x r => simp [List.mapM_cons, hf]; rfl

theorem tabReplaceBody_proven : TabReplaceBody := by
  intro h fl tl
  unfold tabNewlineReplace
  cases hts : h.tabsize with
  | other ty =>
    have hf : ∀ x, expandTabsLine (.other ty) x = .error (.typeError s!"'{ty}' object cannot be interpreted as an integer") :=
      fun x => rfl
    rw [mapM_err _ _ hf, mapM_err _ _ hf]
    by_cases h1 : fl = [] <;> by_cases h2 : tl = [] <;> simp [h1, h2]
  | int n =>
    by_cases hr : n < -2147483648 ∨ n > 2147483647
    · have hf : ∀ x, expandTabsLine (.int n) x = .error (.overflowError "Python int too large to convert to C int") := by
        intro x; simp [expandTabsLine, expandtabsPy, hr]
      rw [mapM_err _ _ hf, mapM_err _ _ hf]
      simp only [hr, if_true]
      by_cases h1 : fl = [] <;> by_cases h2 : tl = [] <;> simp [h1, h2]
    · have hf : ∀ x, expandTabsLine (.int n) x = .ok (rstripNL (tabFill n 0 x)) := by
        intro x; simp only [expandTabsLine, expandtabsPy, hr, if_false]; rw [tab_pass]
      rw [mapM_ok _ _ hf, mapM_ok _ _ hf]
      simp only [hr, if_false]

/-- `HtmlDiff.__init__(tabsize, wrapcolumn, linejunk, charjunk)` (`Lib/difflib.py:1740-1755`) stores its four
arguments as they are, checks none of them, and makes no `_prefix`: so a bad `tabsize` is accepted and
fails at the first line `make_table` expands, and before `make_table`/`_make_prefix` `_format_line` on a
numbered line and `_convert_flags` raise `AttributeError`. -/
def HtmlInitBody : Prop :=
  ∀ (ts : TabArg) (wc : Option Int) (lj : Option (Str → Py Bool)) (cj : Option (Nat → Py Bool)),
    (hdInit ts wc lj cj).tabsize = ts ∧ (hdInit ts wc lj cj).wrapcolumn = wc ∧
    (hdInit ts wc lj cj).linejunk = lj ∧ (hdInit ts wc lj cj).charjunk = cj ∧ (hdInit ts wc lj cj).pfx = none ∧
    (∀ side flag (n : Int) text, (Nat.toDigits 10 n.natAbs).length ≤ 4300 →
      formatLine (hdInit ts wc lj cj) side flag (.int n) text = .error noPrefix) ∧
    (∀ fl tl gl ctx nl, convertFlags (hdInit ts wc lj cj) fl tl gl ctx nl = .error noPrefix) ∧
    (∀ (ty : String), ts = .other ty → ∀ (l : Str) ls tl,
      tabNewlineReplace (hdInit ts wc lj cj) (l :: ls) tl =
        .error (.typeError s!"'{ty}' object cannot be interpreted as an integer"))

theorem htmlInitBody_proven : HtmlInitBody := by
  intro ts wc lj cj
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun side flag n text hd => ?_, fun _ _ _ _ _ => rfl, fun ty hty l ls tl => ?_⟩
  · unfold formatLine intStr
    simp only [show ¬ ((Nat.toDigits 10 n.natAbs).length > 4300) by omega, if_false]
    rfl
  · subst hty
    rw [tabReplaceBody_proven]
    simp [hdInit]

end PyLean.TextLibs.Difflib
