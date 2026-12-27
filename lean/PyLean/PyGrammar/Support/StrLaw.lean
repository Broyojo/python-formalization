import PyLean.PyGrammar.Support.PegLaw

/-! What `_PyPegen_new_identifier` and the functions of `Parser/string_parser.c` do. -/

namespace PyLean.PyGrammar.Support

/-! ### `_PyPegen_new_identifier` -/

/-- An exception, and the parser stops. -/
def halted {α : Type} (p : Parser) (e : Exn) : Option α × Parser := (none, { p.setErr (some e) with errorIndicator := 1 })

/-- The end: `None`, `True` and `False` are no identifiers. -/
def NameEnd (q : Parser) (id : List Nat) (r : Option (List Nat) × Parser) : Prop :=
  (∀ w ∈ ["None", "True", "False"], id = ofS w →
    r = halted q ⟨["ValueError", "Exception", "BaseException", "object"], "identifier field can't represent '" ++ w ++ "' constant", none⟩) ∧
  ((∀ w ∈ ["None", "True", "False"], id ≠ ofS w) → r = (some id, q))

abbrev IdFn := Option Exn → (List Nat → Except Exn NormOut) → Parser → List Nat → Option (List Nat) × Parser

/-- `_PyPegen_new_identifier(p, n)`. The bytes of `n` up to its NUL are decoded, strictly. ASCII is taken as it is. Any other text goes
through `unicodedata.normalize("NFKC", text)`, which is imported the first time; the import and the call may raise, and what is not a
`str` is a `TypeError`. The constants are looked for in what comes out of that. Every exception stops the parser. -/
def IdIs (f : IdFn) : Prop := ∀ imp norm p n,
  (∀ e, decodeStrict (cstr n) = .error e → f imp norm p n = halted p e) ∧
  ∀ cs, decodeStrict (cstr n) = .ok cs →
    ((∀ c ∈ cs, c < 128) → NameEnd p cs (f imp norm p n)) ∧
    ((∃ c ∈ cs, 128 ≤ c) →
      (∀ e, p.normalize = false → imp = some e → f imp norm p n = halted p e) ∧
      (p.normalize = true ∨ imp = none →
        let q := { p with normalize := true }
        (∀ e, norm cs = .error e → f imp norm p n = halted q e) ∧
        (∀ t, norm cs = .ok (.other t) → f imp norm p n = halted q ⟨["TypeError", "Exception", "BaseException", "object"],
          "unicodedata.normalize() must return a string, not " ++ String.ofList (t.toList.take 200), none⟩) ∧
        ∀ id, norm cs = .ok (.str id) → NameEnd q id (f imp norm p n)))

def finishName (p : Parser) (id : List Nat) : Option (List Nat) × Parser :=
  match FORBIDDEN.find? fun w => id = w.toList.map Char.toNat with
  | some w => halted p (mkExn "ValueError" ("identifier field can't represent '" ++ w ++ "' constant"))
  | none => (some id, p)

theorem finish_is (p : Parser) (id : List Nat) : NameEnd p id (finishName p id) := by
  refine ⟨fun w hw hid => ?_, fun h => ?_⟩
  · subst hid
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> rfl
  · have : (FORBIDDEN.find? fun w => decide (id = w.toList.map Char.toNat)) = none := by
      rw [List.find?_eq_none]; intro w hw; simpa [ofS] using h w hw
    simp only [finishName, this]

theorem end_unique {q : Parser} {id : List Nat} {a b : Option (List Nat) × Parser} (ha : NameEnd q id a) (hb : NameEnd q id b) : a = b := by
  by_cases h : ∃ w ∈ ["None", "True", "False"], id = ofS w
  · obtain ⟨w, h1, h2⟩ := h; rw [ha.1 w h1 h2, hb.1 w h1 h2]
  · have h : ∀ w ∈ ["None", "True", "False"], id ≠ ofS w := fun w h1 h2 => h ⟨w, h1, h2⟩
    rw [ha.2 h, hb.2 h]

theorem id_is : IdIs newIdentifier := by
  intro imp norm p n
  refine ⟨fun e h => by simp only [newIdentifier, h]; rfl, fun cs h => ⟨fun ha => ?_, fun ⟨c, hc, h8⟩ => ⟨fun e hn hi => ?_, fun hn => ?_⟩⟩⟩
  · have h1 : cs.all (· < 128) = true := by simpa using ha
    have : newIdentifier imp norm p n = finishName p cs := by simp only [newIdentifier, h, h1, ite_true]; rfl
    rw [this]; exact finish_is p cs
  all_goals
    have h1 : ¬ cs.all (· < 128) = true := by simpa using ⟨c, hc, h8⟩
  · simp only [newIdentifier, h, h1, hn, hi, ite_false, Bool.false_eq_true]; rfl
  · have hi : (if p.normalize = true then none else imp) = none := by
      rcases hn with hn | hn
      · rw [ite_eq_left hn]
      · rw [hn]; split <;> rfl
    intro q
    refine ⟨fun e he => ?_, fun t ht => ?_, fun id hid => ?_⟩
    · simp only [newIdentifier, h, h1, hi, he, ite_false]; rfl
    · simp only [newIdentifier, h, h1, hi, ht, ite_false]; rfl
    · have : newIdentifier imp norm p n = finishName q id := by simp only [newIdentifier, h, h1, hi, hid, ite_false]; rfl
      rw [this]; exact finish_is q id

/-- Wrong: ASCII is normalized too. -/
def idAll : IdFn := fun imp norm p n => match norm (cstr n) with
  | .ok (.str s) => if (cstr n).all (· < 128) then (some s, p) else newIdentifier imp norm p n
  | _ => newIdentifier imp norm p n
/-- Wrong: no text is normalized. -/
def idNone : IdFn := fun _ _ p n => newIdentifier none (fun s => .ok (.str s)) p n
/-- Wrong: the constants are looked for before the normalization only. -/
def idBefore : IdFn := fun imp norm p n => match newIdentifier imp norm p n, norm [0xFF2E] with
  | (none, _), .ok (.str s) => (some s, p)
  | r, _ => r
/-- Wrong: an object of another type is let through. -/
def idOther : IdFn := fun imp norm p n =>
  newIdentifier imp (fun s => match norm s with | .ok (.other t) => .ok (.str (ofS t)) | r => r) p n

/-- U+FF2E, a wide N, in UTF-8. -/
def wide : List Nat := [0xEF, 0xBC, 0xAE]

def IdLaw : Prop :=
  IdIs newIdentifier ∧ (∀ g, IdIs g → g = newIdentifier) ∧ ¬ IdIs idAll ∧ ¬ IdIs idNone ∧ ¬ IdIs idBefore ∧ ¬ IdIs idOther

theorem idLaw_proven : IdLaw := by
  refine ⟨id_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext imp norm p n
    have a := h imp norm p n
    have b := id_is imp norm p n
    cases hd : decodeStrict (cstr n) with
    | error e => rw [a.1 e hd, b.1 e hd]
    | ok cs =>
      have a := a.2 cs hd
      have b := b.2 cs hd
      by_cases h8 : ∃ c ∈ cs, 128 ≤ c
      · have a := a.2 h8
        have b := b.2 h8
        by_cases hi : p.normalize = true ∨ imp = none
        · have a := a.2 hi
          have b := b.2 hi
          cases hn : norm cs with
          | error e => rw [a.1 e hn, b.1 e hn]
          | ok o => cases o with
            | other t => rw [a.2.1 t hn, b.2.1 t hn]
            | str id => exact end_unique (a.2.2 id hn) (b.2.2 id hn)
        · have h1 : p.normalize = false := by simpa using fun k : p.normalize = true => hi (.inl k)
          cases himp : imp with
          | none => exact absurd (.inr himp) hi
          | some e => rw [← himp, a.1 e h1 himp, b.1 e h1 himp]
      · have h8 : ∀ c ∈ cs, c < 128 := fun c hc => Nat.lt_of_not_le fun k => h8 ⟨c, hc, k⟩
        exact end_unique (a.1 h8) (b.1 h8)
  · have h := ((h none (fun _ => .ok (.str [98])) {} [97]).2 [97] rfl).1 (by decide)
    exact absurd (congrArg (fun r => r.1) (h.2 (by decide))) (by decide)
  · have h := (((h none (fun _ => .ok (.str [98])) {} wide).2 [0xFF2E] rfl).2 ⟨0xFF2E, by decide, by decide⟩).2 (.inr rfl)
    exact absurd (congrArg (fun r => r.1) ((h.2.2 [98] rfl).2 (by decide))) (by decide)
  · have h := (((h none (fun _ => .ok (.str (ofS "None"))) {} wide).2 [0xFF2E] rfl).2 ⟨0xFF2E, by decide, by decide⟩).2 (.inr rfl)
    exact absurd (congrArg (fun r => r.1) ((h.2.2 _ rfl).1 "None" (by decide) rfl)) (by decide)
  · have h := (((h none (fun _ => .ok (.other "int")) {} wide).2 [0xFF2E] rfl).2 ⟨0xFF2E, by decide, by decide⟩).2 (.inr rfl)
    exact absurd (congrArg (fun r => r.1) (h.2.1 "int" rfl)) (by decide)

/-! ### `warn_invalid_escape_sequence` -/

/-- The bytes after the last newline. -/
def lastLine (s : List Nat) : Nat := (s.reverse.takeWhile (· ≠ 10)).length

/-- The quotes with which a token starts: in its longest beginning of `'` and `"` those that are like the first. -/
def openQuotes (bs : List Nat) : Nat :=
  let q := bs.takeWhile fun b => b = 39 || b = 34
  q.count (q.headD 0)

abbrev WarnFn := Filter → RaiseAt → Parser → List Nat → List Nat → PToken → Int × Parser

/-- `warn_invalid_escape_sequence(p, buffer, first_invalid_escape, t)`; `before` are the bytes between the two pointers and `after` those
from the second, which is after the backslash. In the second pass of the parser, and for a brace in the middle or at the end of an f- or
t-string, for which the tokenizer has warned, it gives 0 and does nothing. Else it warns once: `SyntaxWarning` for a grammar from 3.12 on,
else `DeprecationWarning`; for a digit from 4 to 7 the text shows three characters and says octal. The line is that of the token and the
newlines before the escape. The column counts bytes: from the last newline, or, on the line of the token, from the token, with its
quotes, but without a prefix. If the warning raises its own category, that becomes a `SyntaxError` with the shorter text, from one column
before to one after, with `known_err_token` set to the token, and the result is -1; another exception stays, with -1. -/
def WarnEscIs (f : WarnFn) : Prop := ∀ (W : Filter) (raiseAt : RaiseAt) (p : Parser) (before after : List Nat) (t : PToken),
  let c := after.headD 0
  let brace := t.type ∈ [60, 61, 63, 64] ∧ c ∈ [123, 125]
  let nl := before.count 10
  let line : Int := t.lineno + (nl : Int)
  let col : Int := if nl = 0 then t.col + before.length + openQuotes (t.bytes.getD []) else lastLine before
  let category := if p.featureVersion < 12 then "DeprecationWarning" else "SyntaxWarning"
  let shown := strOf (PyLean.PyGrammar.Lexer.utf8Decode ((cstr after).take 3))
  let octal := 52 ≤ c ∧ c ≤ 55
  let w : Warn := ⟨category, if octal then octalLong shown else escLong c, p.tok.filename, line, p.tok.module⟩
  let q := { p with tok := { p.tok with warns := w :: p.tok.warns } }
  (p.callInvalid ≠ 0 ∨ brace → f W raiseAt p before after t = (0, p)) ∧
  (p.callInvalid = 0 → ¬ brace →
    (W p.tok.warns w = none → f W raiseAt p before after t = (0, q)) ∧
    ∀ e, W p.tok.warns w = some e →
      (e.isA category = true → f W raiseAt p before after t = (-1, raiseAt { q.setErr none with knownErr := some t } line (col - 1) line (col + 1)
        (if octal then octalShort shown else escShort c))) ∧
      (e.isA category = false → f W raiseAt p before after t = (-1, q.setErr (some e))))

theorem lastLine_nl (a b : List Nat) (h : 10 ∉ b) : lastLine (a ++ 10 :: b) = b.length := by
  have h' : ∀ x ∈ b.reverse, (decide (x ≠ 10)) = true := fun x hx => by simpa using fun e : x = 10 => h (e ▸ List.mem_reverse.1 hx)
  rw [lastLine, List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append_of_pos h']; simp

theorem escPos_spec : ∀ (s : List Nat) (l c : Int), escPos s l c = (l + s.count 10, if s.count 10 = 0 then c + s.length else lastLine s)
  | [], l, c => by simp [escPos]
  | b :: s, l, c => by
    by_cases hb : b = 10
    · subst hb
      rw [escPos, ite_eq_left rfl, escPos_spec s (l + 1) 0, List.count_cons_self]
      by_cases hs : s.count 10 = 0
      · have hn := List.count_eq_zero.1 hs
        have : lastLine (10 :: s) = s.length := lastLine_nl [] s hn
        simp [hs, this]
      · have hl : lastLine (10 :: s) = lastLine s := by
          have hm : 10 ∈ s := Decidable.byContradiction fun k => hs (List.count_eq_zero.2 k)
          have : ¬ ∀ x ∈ s.reverse, (decide (x ≠ 10)) = true := fun k => by simpa using k 10 (List.mem_reverse.2 hm)
          rw [lastLine, List.reverse_cons, List.takeWhile_append]
          have h2 : ¬ (s.reverse.takeWhile (· ≠ 10)).length = s.reverse.length := fun k => this fun x hx => by
            have e : s.reverse.takeWhile (· ≠ 10) = s.reverse := (List.takeWhile_prefix _).eq_of_length k
            rw [← e] at hx; exact mem_takeWhile' hx
          rw [ite_eq_right h2]; rfl
        simp only [hs, ite_false, hl]
        rw [ite_eq_right (by omega)]
        congr 1; push_cast; omega
    · have hc : (b :: s).count 10 = s.count 10 := List.count_cons_of_ne (by simpa using hb)
      rw [escPos, ite_eq_right hb, escPos_spec s l (c + 1), hc]
      by_cases hs : s.count 10 = 0
      · simp only [hs, ite_true, List.length_cons]; congr 1; push_cast; omega
      · have hl : lastLine (b :: s) = lastLine s := by
          have hm : 10 ∈ s := Decidable.byContradiction fun k => hs (List.count_eq_zero.2 k)
          have : ¬ ∀ x ∈ s.reverse, (decide (x ≠ 10)) = true := fun k => by simpa using k 10 (List.mem_reverse.2 hm)
          rw [lastLine, List.reverse_cons, List.takeWhile_append]
          have h2 : ¬ (s.reverse.takeWhile (· ≠ 10)).length = s.reverse.length := fun k => this fun x hx => by
            have e : s.reverse.takeWhile (· ≠ 10) = s.reverse := (List.takeWhile_prefix _).eq_of_length k
            rw [← e] at hx; exact mem_takeWhile' hx
          rw [ite_eq_right h2]; rfl
        simp only [hs, ite_false, hl]
where
  mem_takeWhile' {p : Nat → Bool} {x : Nat} : ∀ {l : List Nat}, x ∈ l.takeWhile p → p x = true
    | [], h => by simp at h
    | a :: l, h => by
      by_cases ha : p a = true
      · rw [List.takeWhile_cons, ha] at h
        rcases List.mem_cons.1 h with rfl | h
        · exact ha
        · exact mem_takeWhile' h
      · rw [List.takeWhile_cons, ite_eq_right ha] at h; simp at h

theorem quoteLoop_run : ∀ (bs : List Nat) (q n : Nat), 0 < n →
    quoteLoop bs q n = n + (bs.takeWhile fun b => b = 39 || b = 34).count q
  | [], _, _, _ => by simp [quoteLoop]
  | b :: bs, q, n, hn => by
    by_cases hb : (b = 39 || b = 34) = true
    · rw [quoteLoop, ite_eq_left hb, List.takeWhile_cons, ite_eq_left hb]
      have h0 : ¬ n = 0 := by omega
      simp only [h0, ite_false]
      by_cases hq : b = q
      · subst hq; rw [ite_eq_left rfl, quoteLoop_run bs b (n + 1) (by omega), List.count_cons_self]; omega
      · rw [ite_eq_right hq, quoteLoop_run bs q n hn, List.count_cons_of_ne (by simpa using hq)]
    · rw [quoteLoop, ite_eq_right hb, List.takeWhile_cons, ite_eq_right hb]; simp

theorem quoteLoop_spec (bs : List Nat) : quoteLoop bs 0 0 = openQuotes bs := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    by_cases hb : (b = 39 || b = 34) = true
    · rw [quoteLoop, ite_eq_left hb]
      simp only [ite_true]
      rw [quoteLoop_run bs b 1 (by omega), openQuotes, List.takeWhile_cons, ite_eq_left hb]
      simp only [List.headD_cons, List.count_cons_self]; omega
    · rw [quoteLoop, ite_eq_right hb, openQuotes, List.takeWhile_cons, ite_eq_right hb]; rfl

theorem warnEsc_is : WarnEscIs warnEscape := by
  intro W raiseAt p before after t c brace nl line col category shown octal w q
  have hb : ((decide (t.type = 60) || decide (t.type = 61) || decide (t.type = 63) || decide (t.type = 64)) &&
      (decide (after.headD 0 = 123) || decide (after.headD 0 = 125))) = true ↔ brace := by
    simp [brace, c, or_assoc]
  have ho : (decide (52 ≤ after.headD 0) && decide (after.headD 0 ≤ 55)) = true ↔ octal := by simp [octal, c]
  have hcat : (if p.featureVersion ≥ 12 then "SyntaxWarning" else "DeprecationWarning") = category := by
    simp only [category]
    by_cases h : p.featureVersion < 12
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]
  have hpos := escPos_spec before t.lineno t.col
  have hcol : (if (escPos before t.lineno t.col).1 = t.lineno then (escPos before t.lineno t.col).2 + (quoteLoop (t.bytes.getD []) 0 0 : Int)
      else (escPos before t.lineno t.col).2) = col := by
    rw [hpos, quoteLoop_spec]
    simp only [col, nl]
    by_cases h : before.count 10 = 0
    · simp [h]
    · have : ¬ t.lineno + (before.count 10 : Int) = t.lineno := by omega
      simp only [h, this, ite_false]
  refine ⟨fun h => ?_, fun h0 hn => ?_⟩
  · by_cases h0 : p.callInvalid = 0
    · have := hb.2 (h.resolve_left fun k => k h0)
      simp only [warnEscape, h0, this, ite_true, ne_eq, not_true_eq_false, ite_false]
    · simp only [warnEscape, h0, ne_eq, not_false_eq_true, ite_true]
  · have hn := fun k => hn (hb.1 k)
    have key : warnEscape W raiseAt p before after t = match W p.tok.warns w with
        | none => (0, q)
        | some e => if e.isA category = true then (-1, raiseAt { q.setErr none with knownErr := some t } line (col - 1) line (col + 1)
            (if octal then octalShort shown else escShort c)) else (-1, q.setErr (some e)) := by
      simp only [warnEscape]
      rw [ite_eq_right (fun k => k h0), ite_eq_right hn]
      simp only [hcat, hcol]
      have hm : ∀ a b : String, (if (decide (52 ≤ after.headD 0) && decide (after.headD 0 ≤ 55)) = true then a else b) = if octal then a else b := by
        intro a b
        by_cases h : octal
        · rw [ite_eq_left (ho.2 h), ite_eq_left h]
        · rw [ite_eq_right (fun k => h (ho.1 k)), ite_eq_right h]
      simp only [hm]
      rw [show (escPos before t.lineno t.col).1 = line by rw [hpos]]
      rfl
    refine ⟨fun h => by rw [key, h], fun e h => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · rw [key, h]; simp only [h', ite_true]
    · rw [key, h]; simp only [h', Bool.false_eq_true, ite_false]

/-- Wrong: the second pass warns again. -/
def warnTwice : WarnFn := fun W raiseAt p before after t => warnEscape W raiseAt { p with callInvalid := 0 } before after t
/-- Wrong: the column on a later line counts from the token. -/
def warnColumn : WarnFn := fun W raiseAt p before after t => warnEscape W (fun q l _ el _ m => raiseAt q l (before.length - 1) el (before.length + 1) m) p before after t
/-- Wrong: always `SyntaxWarning`. -/
def warnNew : WarnFn := fun W raiseAt p before after t =>
  let r := warnEscape W raiseAt { p with featureVersion := 12 } before after t
  (r.1, { r.2 with featureVersion := p.featureVersion })
/-- Wrong: every exception becomes a `SyntaxError`. -/
def warnAll : WarnFn := fun W raiseAt p before after t => warnEscape (fun ws w => (W ws w).map fun e => { e with mro := w.cat :: e.mro }) raiseAt p before after t

def WarnEscLaw : Prop :=
  WarnEscIs warnEscape ∧ (∀ g, WarnEscIs g → g = warnEscape) ∧ ¬ WarnEscIs warnTwice ∧ ¬ WarnEscIs warnColumn ∧ ¬ WarnEscIs warnNew ∧
  ¬ WarnEscIs warnAll

theorem warnEscLaw_proven : WarnEscLaw := by
  let ra : RaiseAt := fun q _ c _ _ _ => { q with level := c }
  refine ⟨warnEsc_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext W raiseAt p before after t
    have a := h W raiseAt p before after t
    have b := warnEsc_is W raiseAt p before after t
    by_cases h1 : p.callInvalid ≠ 0 ∨ (t.type ∈ [60, 61, 63, 64] ∧ after.headD 0 ∈ [123, 125])
    · rw [a.1 h1, b.1 h1]
    · have h2 : p.callInvalid = 0 := Decidable.byContradiction fun k => h1 (.inl k)
      have a := a.2 h2 fun k => h1 (.inr k)
      have b := b.2 h2 fun k => h1 (.inr k)
      generalize hw : W p.tok.warns _ = o at a b
      cases o with
      | none => rw [a.1 rfl, b.1 rfl]
      | some e =>
        have a := a.2 e rfl
        have b := b.2 e rfl
        generalize hc : (if p.featureVersion < 12 then "DeprecationWarning" else "SyntaxWarning") = cat at a b
        cases he : e.isA cat with
        | true => rw [a.1 he, b.1 he]
        | false => rw [a.2 he, b.2 he]
  · have h := (h (fun _ _ => none) ra { callInvalid := 1 } [] [100] {}).1 (.inl (by decide))
    exact absurd (congrArg (fun r => r.2.tok.warns.length) h) (by decide)
  · have h := (((h (fun _ w => some ⟨[w.cat], "", none⟩) ra { featureVersion := 15 } [97, 10] [100] {}).2 rfl (by decide)).2 _ rfl).1 (by decide)
    exact absurd (congrArg (fun r => r.2.level) h) (by decide)
  · have h := ((h (fun _ _ => none) ra { featureVersion := 11 } [] [100] {}).2 rfl (by decide)).1 rfl
    exact absurd (congrArg (fun r => r.2.tok.warns.map Warn.cat) h) (by decide)
  · have h := (((h (fun _ _ => some ⟨["KeyError"], "", none⟩) ra { featureVersion := 15 } [] [100] {}).2 rfl (by decide)).2 _ rfl).2 (by decide)
    exact absurd (congrArg (fun r => r.2.err.isSome) h) (by decide)

/-! ### `decode_utf8` -/

abbrev DecFn := List Nat → Except Exn (List Nat) × List Nat

/-- `decode_utf8(&s, end)`: the longest beginning of bytes from 0x80 on is decoded, strictly, and the pointer is after it, also if that
fails. -/
def DecIs (f : DecFn) : Prop := ∀ hi rest, (∀ b ∈ hi, 128 ≤ b) → (∀ b ∈ rest.head?, b < 128) → f (hi ++ rest) = (decodeStrict hi, rest)

theorem go_spec : ∀ (hi rest acc : List Nat), (∀ b ∈ hi, 128 ≤ b) → (∀ b ∈ rest.head?, b < 128) →
    decodeUtf8.go acc (hi ++ rest) = (acc.reverse ++ hi, rest)
  | [], [], acc, _, _ => by simp [decodeUtf8.go]
  | [], b :: rest, acc, _, h => by
    have : ¬ b ≥ 128 := by have := h b rfl; omega
    simp [decodeUtf8.go, this]
  | b :: hi, rest, acc, h, h' => by
    have : b ≥ 128 := h b (by simp)
    rw [List.cons_append, decodeUtf8.go, ite_eq_left this, go_spec hi rest (b :: acc) (fun x hx => h x (by simp [hx])) h']
    simp

theorem dec_is : DecIs decodeUtf8 := by
  intro hi rest h h'
  simp only [decodeUtf8, go_spec hi rest [] h h']; simp

theorem dec_split (s : List Nat) : ∃ hi rest, s = hi ++ rest ∧ (∀ b ∈ hi, 128 ≤ b) ∧ ∀ b ∈ rest.head?, b < 128 := by
  induction s with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons b s ih =>
    by_cases h : 128 ≤ b
    · obtain ⟨hi, rest, rfl, h1, h2⟩ := ih
      exact ⟨b :: hi, rest, rfl, by simpa [h] using h1, h2⟩
    · exact ⟨[], b :: s, rfl, by simp, by simp; omega⟩

def okD : Except Exn (List Nat) × List Nat → Option (List Nat) × List Nat := fun r => (match r.1 with | .ok v => some v | .error _ => none, r.2)

def DecLaw : Prop :=
  DecIs decodeUtf8 ∧ (∀ g, DecIs g → g = decodeUtf8) ∧ ¬ DecIs (fun s => (decodeStrict (s.take 2), s.drop 2)) ∧ ¬ DecIs (fun s => (decodeStrict s, [])) ∧
  ¬ DecIs (fun s => match decodeUtf8 s with | (.error e, _) => (.error e, s) | r => r)

theorem decLaw_proven : DecLaw := by
  refine ⟨dec_is, fun g h => funext fun s => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨hi, rest, rfl, h1, h2⟩ := dec_split s; rw [h hi rest h1 h2, dec_is hi rest h1 h2]
  · exact absurd (congrArg okD (h [195, 169, 195, 169] [97] (by decide) (by decide))) (by decide)
  · exact absurd (congrArg okD (h [195, 169] [97] (by decide) (by decide))) (by decide)
  · exact absurd (congrArg okD (h [255] [97] (by decide) (by decide))) (by decide)

/-! ### `decode_bytes_with_escapes` -/

abbrev BytesFn := Unescape → Filter → RaiseAt → Parser → List Nat → PToken → Option (List Nat) × Parser

/-- `decode_bytes_with_escapes(p, s, len, t)`: an exception of the decoder comes out. The decoded bytes are the result, after one call of
`warn_invalid_escape_sequence` for the first invalid escape, if there is one; if that gives -1 there is no result, and its exception
stays. -/
def BytesIs (f : BytesFn) : Prop := ∀ dec W raiseAt p s t,
  (∀ e, dec s = .error e → f dec W raiseAt p s t = (none, p.setErr (some e))) ∧
  (∀ r, dec s = .ok (r, none) → f dec W raiseAt p s t = (some r, p)) ∧
  ∀ r i rc q, dec s = .ok (r, some i) → warnEscape W raiseAt p (s.take i) (s.drop i) t = (rc, q) →
    (rc < 0 → f dec W raiseAt p s t = (none, q)) ∧ (0 ≤ rc → f dec W raiseAt p s t = (some r, q))

theorem bytes_is : BytesIs decodeBytesEscapes := by
  intro dec W raiseAt p s t
  refine ⟨fun e h => by simp only [decodeBytesEscapes, h], fun r h => by simp only [decodeBytesEscapes, h], fun r i rc q h h' => ⟨fun k => ?_, fun k => ?_⟩⟩
  · simp only [decodeBytesEscapes, h, h', k, ite_true]
  · simp only [decodeBytesEscapes, h, h']; rw [ite_eq_right (by omega)]

/-- Wrong: the result stands although the warning was an error. -/
def bytesKeep : BytesFn := fun dec W raiseAt p s t => match dec s with
  | .ok (r, _) => (some r, (decodeBytesEscapes dec W raiseAt p s t).2)
  | _ => decodeBytesEscapes dec W raiseAt p s t
/-- Wrong: no warning. -/
def bytesQuiet : BytesFn := fun dec W raiseAt p s t => decodeBytesEscapes (fun s => (dec s).map fun r => (r.1, none)) W raiseAt p s t
/-- Wrong: the place of the escape is always the start of the string. -/
def bytesStart : BytesFn := fun dec W raiseAt p s t => decodeBytesEscapes (fun s => (dec s).map fun r => (r.1, r.2.map fun _ => 0)) W raiseAt p s t

def BytesLaw : Prop :=
  BytesIs decodeBytesEscapes ∧ (∀ g, BytesIs g → g = decodeBytesEscapes) ∧ ¬ BytesIs bytesKeep ∧ ¬ BytesIs bytesQuiet ∧ ¬ BytesIs bytesStart

theorem bytesLaw_proven : BytesLaw := by
  let ra : RaiseAt := fun q _ _ _ _ _ => q
  let dec : Unescape := fun s => .ok (s, some 1)
  refine ⟨bytes_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext dec W raiseAt p s t
    have a := h dec W raiseAt p s t
    have b := bytes_is dec W raiseAt p s t
    cases hd : dec s with
    | error e => rw [a.1 e hd, b.1 e hd]
    | ok r =>
      obtain ⟨r, i⟩ := r
      cases i with
      | none => rw [a.2.1 r hd, b.2.1 r hd]
      | some i =>
        have a := a.2.2 r i _ _ hd rfl
        have b := b.2.2 r i _ _ hd rfl
        by_cases hc : (warnEscape W raiseAt p (s.take i) (s.drop i) t).1 < 0
        · rw [a.1 hc, b.1 hc]
        · rw [a.2 (Int.not_lt.1 hc), b.2 (Int.not_lt.1 hc)]
  · have h := ((h dec (fun _ w => some ⟨[w.cat], "", none⟩) ra { featureVersion := 15 } [92, 100] {}).2.2 _ _ _ _ rfl rfl).1 (by decide)
    exact absurd (congrArg (fun r => r.1) h) (by decide)
  · have h := ((h dec (fun _ _ => none) ra { featureVersion := 15 } [92, 100] {}).2.2 _ _ _ _ rfl rfl).2 (by decide)
    exact absurd (congrArg (fun r => r.2.tok.warns.length) h) (by decide)
  · have h := ((h (fun s => .ok (s, some 2)) (fun _ _ => none) ra { featureVersion := 15 } [10, 92, 100] {}).2.2 _ _ _ _ rfl rfl).2 (by decide)
    exact absurd (congrArg (fun r => r.2.tok.warns.map Warn.line) h) (by decide)

end PyLean.PyGrammar.Support
