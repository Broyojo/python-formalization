import PyLean.TextLibs.UrlFinishMisc

/-!
`parse_qsl` (Lib/urllib/parse.py:902-981), `parse_qs` (:859-899) and `unquote_plus` (:983-990)
on every input and every option.
-/

namespace PyLean.TextLibs.Url

open PyLean
open PyLean.UnicodeObj (ErrHandler)

set_option linter.unusedSimpArgs false

/-! ## `unquote_plus`, :983-990 -/

/-- `string.replace('+', ' ')`. -/
def plusSp (x : Str) : Str := x.map (fun c => if c == 43 then 32 else c)

/-- A run raised an exception of class `cls`, checked by evaluation. -/
theorem raises_of_check {α : Type} (r : Py α) (cls : String)
    (h : (match r with | .error e => e.className == cls | .ok _ => false) = true) : r.raises cls := by
  cases r with
  | error e => exact ⟨e, rfl, by simpa using h⟩
  | ok _ => cases h

theorem plusSp_append (a b : Str) (c : Nat) (hc : 128 ≤ c) : plusSp (a ++ c :: b) = plusSp a ++ c :: plusSp b := by
  have h43 : (c == 43) = false := by simp; omega
  have : (if c == 43 then 32 else c) = c := by rw [h43]; rfl
  simp only [plusSp, List.map_append, List.map_cons, this]

theorem mem37_plusSp (x : Str) : 37 ∈ plusSp x ↔ 37 ∈ x := by
  unfold plusSp
  simp only [List.mem_map]
  constructor
  · rintro ⟨c, hc, he⟩
    by_cases h : c = 43
    · subst h; simp at he
    · have : (c == 43) = false := by simpa using h
      simp [this] at he; subst he; exact hc
  · intro h; exact ⟨37, h, by decide⟩

theorem plusSp_ascii (x : Str) (hx : ∀ c ∈ x, c < 128) : ∀ c ∈ plusSp x, c < 128 := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  have := hx d hd
  split <;> omega

/-- For every `str` and every `encoding`/`errors` (`None` meaning `'utf-8'`/`'replace'`, any of
the modelled codecs and handlers): `unquote_plus` is `unquote` after `'+'` becomes `' '`. On
ASCII text that is the `+`-replaced text when it has no `%`, else the decoding (with `encoding`
and `errors`) of the bytes the `%XX` scan gives; a non-ASCII character is kept and splits the
work into the text before and after it, the part before decoded (and raising) first. A `bytes`
argument raises `TypeError` (`b'+'` against `str.replace`'s argument), `None` raises
`AttributeError`. The runs: `'%ff+'` raises `UnicodeDecodeError` with `errors='strict'`, gives
`' '` with `'ignore'`, `'� '` by default; `'é+%41'` gives `'é A'`; `'%e9+'` in Latin-1
gives `'é '`. Source: the docstring ("Like unquote(), but also replace plus signs by spaces,
as required for unquoting HTML form values") and the docs of `unquote`. -/
def UnquotePlusWhole : Prop :=
  (∀ (x : Str) (enc : Option Enc) (h : Option ErrHandler), (∀ c ∈ x, c < 128) →
    unquotePlus (.str x) enc h =
      if 37 ∈ x then decodeWith (enc.getD .utf8) (h.getD .replace) (scan (plusSp x)) else .ok (plusSp x)) ∧
  (∀ (a b : Str) (c : Nat) (enc : Option Enc) (h : Option ErrHandler), 128 ≤ c →
    unquotePlus (.str (a ++ c :: b)) enc h =
      (do let x ← unquotePlus (.str a) enc h; let y ← unquotePlus (.str b) enc h; pure (x ++ c :: y))) ∧
  (∀ (x : Str) (ba : Bool) (enc : Option Enc) (h : Option ErrHandler),
    unquotePlus (.bytes x ba) enc h = .error (.typeError "a bytes-like object is required, not 'str'")) ∧
  (∀ (enc : Option Enc) (h : Option ErrHandler),
    unquotePlus .none enc h = .error (.named "AttributeError" "'NoneType' object has no attribute 'replace'")) ∧
  (unquotePlus (.str (cs "%ff+")) (some .utf8) (some .strict)).raises "UnicodeDecodeError" ∧
  unquotePlus (.str (cs "%ff+")) (some .utf8) (some .ignore) = .ok (cs " ") ∧
  unquotePlus (.str (cs "%ff+")) none none = .ok [0xFFFD, 32] ∧
  unquotePlus (.str [0xE9, 43, 37, 52, 49]) (some .utf8) (some .replace) = .ok [0xE9, 32, 65] ∧
  unquotePlus (.str (cs "%e9+")) (some .latin1) (some .strict) = .ok [0xE9, 32]

theorem unquotePlusWhole_proven : UnquotePlusWhole := by
  refine ⟨?_, ?_, fun _ _ _ _ => rfl, fun _ _ => rfl, raises_of_check _ _ (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro x enc h hx
    show unquote (.str (plusSp x)) enc h = _
    rw [unquoteSpec_proven.1 _ enc h (plusSp_ascii x hx)]
    by_cases hp : 37 ∈ x
    · rw [if_pos ((mem37_plusSp x).2 hp), if_pos hp]
    · rw [if_neg (fun e => hp ((mem37_plusSp x).1 e)), if_neg hp]
  · intro a b c enc h hc
    show unquote (.str (plusSp (a ++ c :: b))) enc h = _
    rw [plusSp_append a b c hc, unquoteSpec_proven.2.1 _ _ c enc h hc]
    rfl

/-! ## `parse_qsl`, :902-981 -/

theorem part_eq (c : Nat) : ∀ s : Str,
    part c s = (s.takeWhile (· != c), if s.contains c then some ((s.dropWhile (· != c)).drop 1) else none)
  | [] => rfl
  | x :: r => by
    by_cases hx : x = c
    · subst hx
      have h0 : part x (x :: r) = ([], some r) := by rw [part]; simp only [beq_self_eq_true, ite_true]
      have h1 : (x :: r).takeWhile (· != x) = [] := by
        rw [List.takeWhile_cons]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      have h2 : (x :: r).contains x = true := by
        rw [List.contains_cons]; simp only [beq_self_eq_true, Bool.true_or]
      have h3 : (x :: r).dropWhile (· != x) = x :: r := by
        rw [List.dropWhile_cons]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      rw [h0, h1, h2, h3]; rfl
    · have hx' : (x == c) = false := beq_eq_false_iff_ne.2 hx
      have hb : (x != c) = true := bne_iff_ne.2 hx
      have hcx : (c == x) = false := beq_eq_false_iff_ne.2 (fun e => hx e.symm)
      have h0 : part c (x :: r) = (x :: (part c r).1, (part c r).2) := by
        rw [part]; simp only [hx', Bool.false_eq_true, ite_false]
      have h1 : (x :: r).takeWhile (· != c) = x :: r.takeWhile (· != c) := by rw [List.takeWhile_cons, if_pos hb]
      have h2 : (x :: r).contains c = r.contains c := by
        rw [List.contains_cons, hcx, Bool.false_or]
      have h3 : (x :: r).dropWhile (· != c) = r.dropWhile (· != c) := by rw [List.dropWhile_cons, if_pos hb]
      rw [h0, h1, h2, h3, part_eq c r]

theorem dropWhile_all (p : Nat → Bool) : ∀ s : Str, (∀ x ∈ s, p x = true) → s.dropWhile p = []
  | [], _ => rfl
  | x :: r, h => by
    rw [List.dropWhile_cons, if_pos (h x List.mem_cons_self)]
    exact dropWhile_all p r (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem part_fst (s : Str) : (part 61 s).1 = s.takeWhile (· != 61) := by rw [part_eq]

theorem part_snd_isNone (s : Str) : (part 61 s).2.isNone = !s.contains 61 := by
  rw [part_eq]; cases s.contains 61 <;> rfl

theorem part_snd_getD (s : Str) : (part 61 s).2.getD [] = (s.dropWhile (· != 61)).drop 1 := by
  rw [part_eq]
  cases hc : s.contains 61
  · have hall : ∀ x ∈ s, (x != 61) = true := by
      intro x hx
      have : x ≠ 61 := by
        intro e; subst e
        have : s.contains 61 = true := by simpa using hx
        rw [hc] at this; cases this
      simpa using this
    have : s.dropWhile (· != 61) = [] := dropWhile_all _ s hall
    simp [this]
  · rfl

/-- One field of the `for name_value in qs.split(separator)` loop (:971-980), in primitive
terms: an empty field is skipped unless `strict_parsing`; a field without `=` raises
`ValueError('bad query field: %r')` under `strict_parsing`; otherwise the name is the text
before the first `=` and the value the text after it (empty without `=`), the pair dropped when
the value is empty and `keep_blank_values` is false, and else the name and then the value are
unquoted. -/
def fieldSem (o : QslOpts) (unq : Str → Py Str) (nv : Str) : Py (List (Str × Str)) :=
  if nv.isEmpty && !o.strict then .ok []
  else if !nv.contains 61 && o.strict then .error (.valueError "~bad query field")
  else
    let name := nv.takeWhile (· != 61)
    let value := (nv.dropWhile (· != 61)).drop 1
    if value.isEmpty && !o.keepBlank then .ok []
    else (unq name).bind (fun n => (unq value).bind (fun v => .ok [(n, v)]))

theorem qslLoop_cons (o : QslOpts) (unq : Str → Py Str) (nv : Str) (r : List Str) :
    qslLoop o unq (nv :: r) = (fieldSem o unq nv).bind (fun h => (qslLoop o unq r).map (h ++ ·)) := by
  simp only [qslLoop, part_fst, part_snd_isNone, part_snd_getD]
  unfold fieldSem
  simp only []
  generalize (nv.dropWhile (· != 61)).drop 1 = value
  generalize nv.takeWhile (· != 61) = name
  generalize nv.isEmpty = e
  generalize nv.contains 61 = cn
  generalize o.strict = st
  generalize o.keepBlank = kb
  generalize qslLoop o unq r = rest
  cases st <;> cases kb <;> cases e <;> cases cn <;> cases value.isEmpty <;>
    simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
      Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, ite_true, ite_false, Bool.false_eq_true,
      bind, Except.bind, pure, Except.pure] <;>
    (cases unq name <;> cases unq value <;> cases rest <;> rfl)

/-- The loop is the fields' results in order, concatenated; the first error stops it. -/
theorem qslLoop_eq (o : QslOpts) (unq : Str → Py Str) :
    ∀ l, qslLoop o unq l = (l.mapM (fieldSem o unq)).map List.flatten
  | [] => rfl
  | nv :: r => by
    rw [qslLoop_cons, qslLoop_eq o unq r, List.mapM_cons]
    simp only [bind, Except.bind, pure, Except.pure]
    cases fieldSem o unq nv with
    | error e => rfl
    | ok h => cases r.mapM (fieldSem o unq) <;> rfl

/-- `str(separator, 'ascii')` when `qs` is a `str` (:934-935). -/
def sepStr : Arg → Py Str
  | .bytes b _ => UnicodeObj.asciiDecode b .strict
  | .str s => .ok s
  | .none => .ok []

/-- `bytes(separator, 'ascii')` when `qs` is bytes-like (:954-955). -/
def sepBytes : Arg → Py Str
  | .str s => asciiEnc s
  | .bytes b _ => .ok b
  | .none => .ok []

/-- After the separator conversion: `if not qs: return []`, the `max_num_fields` check
(`1 + qs.count(separator)` fields), then the loop. -/
def qslAfter (o : QslOpts) (unq : Str → Py Str) (sep q : Str) : Py (List (Str × Str)) :=
  if q.isEmpty then .ok []
  else if o.maxNum.any (fun m => decide (m < ((1 + countSub sep q : Nat) : Int))) then
    .error (.valueError "Max number of fields exceeded")
  else ((splitOn sep q).mapM (fieldSem o unq)).map List.flatten

/-- For every query (`None`, `str`, `bytes`, `bytearray`) and every option (`keep_blank_values`,
`strict_parsing`, `encoding`, `errors`, any `max_num_fields`, any `separator`): a separator that
is not a non-empty `str` or `bytes` raises `ValueError('Separator must be of type string or
bytes.')` before anything else; `None` gives `[]`; a `str` query takes the separator as `str`
(a `bytes` one decoded as ASCII, raising `UnicodeDecodeError` even when the query is empty) and
unquotes with `unquote_plus(s, encoding, errors)`; a bytes-like query takes it as `bytes` (a
`str` one encoded as ASCII, raising `UnicodeEncodeError`) and unquotes with
`unquote_to_bytes(s.replace(b'+', b' '))`, which is the `%XX` scan of the `+`-replaced bytes and
never raises. Then an empty query gives `[]`, more than `max_num_fields` fields raise
`ValueError('Max number of fields exceeded')`, and the result is `fieldSem` of each field of
`qs.split(separator)` in order, concatenated, the first error raised. With a one-character
separator the fields are exactly the list that joins back to the query and has no separator
in any field. The runs cover each branch on 3.15.2: empty, `bytearray` and `None` separators,
empty fields (skipped, and `bad query field: ''` under `strict_parsing`), a field without `=`,
blank values kept and dropped, `max_num_fields` 1 and 2 on two fields, `'+'`, the decode
`errors`, `bytes` and `bytearray` queries, a `bytes` separator for a `str` query and a
two-character separator. Source: the docstring of `parse_qsl` and the docs. -/
def ParseQslWhole : Prop :=
  (∀ (qs : Arg) (o : QslOpts), ¬SepOk o.sep →
    parseQsl qs o = .error (.valueError "Separator must be of type string or bytes.")) ∧
  (∀ o : QslOpts, SepOk o.sep → parseQsl .none o = .ok []) ∧
  (∀ (q : Str) (o : QslOpts), SepOk o.sep →
    parseQsl (.str q) o = (sepStr o.sep).bind (fun sep => qslAfter o (uqOf o) sep q)) ∧
  (∀ (q : Str) (ba : Bool) (o : QslOpts), SepOk o.sep →
    parseQsl (.bytes q ba) o = (sepBytes o.sep).bind (fun sep => qslAfter o (fun s => .ok (scan (plusSp s))) sep q)) ∧
  (∀ (d : Nat) (q : Str) (l : List Str), splitOn [d] q = l ↔ (l ≠ [] ∧ joinWith [d] l = q ∧ ∀ x ∈ l, d ∉ x)) ∧
  parseQsl (.str (cs "a=1")) { sep := .str [] } = .error (.valueError "Separator must be of type string or bytes.") ∧
  parseQsl (.str (cs "a=1")) { sep := .bytes (cs "&") true } = .error (.valueError "Separator must be of type string or bytes.") ∧
  parseQsl (.str (cs "a=1")) { sep := .none } = .error (.valueError "Separator must be of type string or bytes.") ∧
  parseQsl .none {} = .ok [] ∧ parseQsl (.str []) {} = .ok [] ∧
  (parseQsl (.str []) { sep := .bytes [0xFF] false }).raises "UnicodeDecodeError" ∧
  (parseQsl (.bytes (cs "a=1") false) { sep := .str [0xE9] }).raises "UnicodeEncodeError" ∧
  parseQsl (.str (cs "a=1&&b=2")) { strict := true } = .error (.valueError "~bad query field") ∧
  parseQsl (.str (cs "&a=1&&")) {} = .ok [(cs "a", cs "1")] ∧
  parseQsl (.str (cs "a")) { strict := true } = .error (.valueError "~bad query field") ∧
  parseQsl (.str (cs "a=&b")) { keepBlank := true } = .ok [(cs "a", []), (cs "b", [])] ∧
  parseQsl (.str (cs "a=&b=1&c")) {} = .ok [(cs "b", cs "1")] ∧
  parseQsl (.str (cs "a=1&b=2")) { maxNum := some 1 } = .error (.valueError "Max number of fields exceeded") ∧
  parseQsl (.str (cs "a=1&b=2")) { maxNum := some 2 } = .ok [(cs "a", cs "1"), (cs "b", cs "2")] ∧
  parseQsl (.str []) { maxNum := some 0 } = .ok [] ∧
  parseQsl (.str (cs "a+b=c+d")) {} = .ok [(cs "a b", cs "c d")] ∧
  (parseQsl (.str (cs "a=%ff")) { errors := some .strict }).raises "UnicodeDecodeError" ∧
  parseQsl (.str (cs "a=%ff")) {} = .ok [(cs "a", [0xFFFD])] ∧
  parseQsl (.bytes (cs "a=%ff+") false) {} = .ok [(cs "a", [0xFF, 32])] ∧
  parseQsl (.bytes (cs "a=1&b") true) { keepBlank := true } = .ok [(cs "a", cs "1"), (cs "b", [])] ∧
  parseQsl (.str (cs "a=1;b=2")) { sep := .bytes (cs ";") false } = .ok [(cs "a", cs "1"), (cs "b", cs "2")] ∧
  parseQsl (.str (cs "a=1&&b=2")) { sep := .str (cs "&&") } = .ok [(cs "a", cs "1"), (cs "b", cs "2")]

theorem splitOn_iff (d : Nat) (q : Str) (l : List Str) :
    splitOn [d] q = l ↔ (l ≠ [] ∧ joinWith [d] l = q ∧ ∀ x ∈ l, d ∉ x) := by
  constructor
  · rintro rfl
    exact ⟨splitOn_ne_nil _ _, joinWith_splitOn d q, splitOn_parts d q⟩
  · rintro ⟨hne, rfl, hno⟩
    exact splitOn_joinWith d l hne hno

theorem py_throw {β : Type} (e : PyExc) : (throw e : Py β) = .error e := rfl

theorem parseQslWhole_proven : ParseQslWhole := by
  refine ⟨qslSpec_proven.1, fun o h => (qslSpec_proven.2.1 o h).1, ?_, ?_, splitOn_iff, ?_⟩
  · intro q o hs
    obtain ⟨kb, st, en, er, mx, sp⟩ := o
    unfold uqOf
    rcases sp with _ | s | ⟨b, _ | _⟩
    · exact absurd hs (by simp [SepOk])
    · have hs' : s ≠ [] := hs
      have hse : s.isEmpty = false := by cases s <;> simp_all
      simp only [parseQsl, hse, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind,
        pure, Except.pure, sepStr, qslAfter, qslLoop_eq]
      cases q.isEmpty <;> cases mx <;> simp [py_throw]
    · have hs' : b ≠ [] := hs
      have hse : b.isEmpty = false := by cases b <;> simp_all
      simp only [parseQsl, hse, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind,
        pure, Except.pure, sepStr, qslAfter, qslLoop_eq]
      cases UnicodeObj.asciiDecode b .strict with
      | error e => rfl
      | ok sep => cases q.isEmpty <;> cases mx <;> simp [py_throw]
    · exact absurd hs (by simp [SepOk])
  · intro q ba o hs
    obtain ⟨kb, st, en, er, mx, sp⟩ := o
    have hunq : (fun s => unquoteToBytes (.bytes (s.map (fun c => if c == 43 then 32 else c)) false)) =
        (fun s => .ok (scan (plusSp s))) := by
      funext s; exact unquoteSpec_proven.2.2.2.2.1 _
    rcases sp with _ | s | ⟨b, _ | _⟩
    · exact absurd hs (by simp [SepOk])
    · have hs' : s ≠ [] := hs
      have hse : s.isEmpty = false := by cases s <;> simp_all
      simp only [parseQsl, hse, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind,
        pure, Except.pure, sepBytes, qslAfter, qslLoop_eq, hunq]
      cases asciiEnc s with
      | error e => rfl
      | ok sep => cases q.isEmpty <;> cases mx <;> simp [py_throw]
    · have hs' : b ≠ [] := hs
      have hse : b.isEmpty = false := by cases b <;> simp_all
      simp only [parseQsl, hse, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind,
        pure, Except.pure, sepBytes, qslAfter, qslLoop_eq, hunq]
      cases q.isEmpty <;> cases mx <;> simp [py_throw]
    · exact absurd hs (by simp [SepOk])
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      raises_of_check _ _ (by decide +kernel), raises_of_check _ _ (by decide +kernel), ?_⟩
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, raises_of_check _ _ (by decide +kernel), ?_⟩
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `parse_qsl` on every `qs`, the `try`/`except TypeError` of :942-953 included, for every
`warnings.warn` (a fallible effect), every `_stacklevel` and every option: `None`, a `str`,
`bytes` and `bytearray` go as `ParseQslWhole` says; for any other object the separator check
comes first (:931-932); an object with the buffer protocol is its bytes as a `bytes` query
(`sepBytes`, `qslAfter` with the `%XX` scan of the `+`-replaced bytes); an exception other than
`TypeError` from `__buffer__` propagates; a `TypeError` (from `__buffer__`, or `memoryview`'s own
refusal `memoryview: a bytes-like object is required, not '<tp_name>'` for a type without the
buffer protocol) gives: an exception from `bool(qs)` propagating, a true `qs` the `TypeError`
re-raised, and a false `qs` exactly one `warnings.warn` call with the `DeprecationWarning` category,
the message `Accepting <type(qs).__name__> objects with false value in urllib.parse.parse_qsl() is
deprecated as of 3.14` and `stacklevel=_stacklevel + 1`, and then `[]` (or the warning's
exception, under `-W error`). The public default `_stacklevel` is 1. Runs on 3.15.2:
`parse_qsl(0) == []` with a warning, under `-W error` `parse_qsl([])` raises
`DeprecationWarning`, `parse_qsl(5)` raises `TypeError('memoryview: a bytes-like object is
required, not 'int'')`, `parse_qsl(memoryview(b'a=1')) == [(b'a', b'1')]`, `parse_qsl(deque())`
names `collections.deque`, and a bad separator is still checked first. Source: the docs of
`parse_qsl` ("Changed in version 3.14: Accepting objects with false values (like 0 and []) except
empty strings and byte-like objects and None is now deprecated"). -/
def ParseQslObj : Prop :=
  (∀ (warn : WarnFn) (a : Arg) (o : QslOpts) (stl : Int), parseQslX warn (.arg a) o stl = parseQsl a o) ∧
  (∀ (warn : WarnFn) (n tp : String) (buf : Option (Py Str)) (t : Py Bool) (o : QslOpts) (stl : Int),
    ¬SepOk o.sep →
    parseQslX warn (.obj n tp buf t) o stl = .error (.valueError "Separator must be of type string or bytes.")) ∧
  (∀ (warn : WarnFn) (n tp : String) (t : Py Bool) (o : QslOpts) (stl : Int) (b : Str), SepOk o.sep →
    parseQslX warn (.obj n tp (some (.ok b)) t) o stl =
      (sepBytes o.sep).bind (fun sep => qslAfter o (fun s => .ok (scan (plusSp s))) sep b)) ∧
  (∀ (warn : WarnFn) (n tp : String) (t : Py Bool) (o : QslOpts) (stl : Int) (e : PyExc), SepOk o.sep →
    e.className ≠ "TypeError" → parseQslX warn (.obj n tp (some (.error e)) t) o stl = .error e) ∧
  (∀ (warn : WarnFn) (n tp : String) (buf : Option (Py Str)) (o : QslOpts) (stl : Int) (e : PyExc), SepOk o.sep →
    (buf = none ∧ e = .typeError ("memoryview: a bytes-like object is required, not '" ++
      String.ofList (truncU8 200 tp.toList) ++ "'") ∨ ∃ m, buf = some (.error (.typeError m)) ∧ e = .typeError m) →
    (∀ e' : PyExc, parseQslX warn (.obj n tp buf (.error e')) o stl = .error e') ∧
    parseQslX warn (.obj n tp buf (.ok true)) o stl = .error e ∧
    parseQslX warn (.obj n tp buf (.ok false)) o stl =
      (warn "DeprecationWarning" ("Accepting " ++ n ++
        " objects with false value in urllib.parse.parse_qsl() is deprecated as of 3.14") (stl + 1)).map
        (fun _ => [])) ∧
  (∀ (warn : WarnFn) (n tp : String) (buf : Option (Py Str)) (t : Py Bool) (o : QslOpts),
    parseQslX warn (.obj n tp buf t) o = parseQslX warn (.obj n tp buf t) o 1) ∧
  parseQslX (fun _ _ _ => .ok ()) (.obj "int" "int" none (.ok false)) {} = .ok [] ∧
  parseQslX (fun c m _ => .error (.named c m)) (.obj "list" "list" none (.ok false)) {} =
    .error (.named "DeprecationWarning"
      "Accepting list objects with false value in urllib.parse.parse_qsl() is deprecated as of 3.14") ∧
  parseQslX (fun _ _ _ => .ok ()) (.obj "int" "int" none (.ok true)) {} =
    .error (.typeError "memoryview: a bytes-like object is required, not 'int'") ∧
  parseQslX (fun _ _ _ => .ok ()) (.obj "memoryview" "memoryview" (some (.ok (cs "a=1"))) (.ok true)) {} =
    .ok [(cs "a", cs "1")] ∧
  parseQslX (fun _ _ _ => .ok ()) (.obj "deque" "collections.deque" none (.ok true)) {} =
    .error (.typeError "memoryview: a bytes-like object is required, not 'collections.deque'") ∧
  parseQslX (fun _ _ _ => .ok ()) (.obj "int" "int" none (.ok false)) { sep := .none } =
    .error (.valueError "Separator must be of type string or bytes.") ∧
  parseQslX (fun _ _ l => if l = 2 then .ok () else .error (.named "RecWarn" "")) (.obj "int" "int" none (.ok false)) {} =
    .ok []

theorem parseQslObj_proven : ParseQslObj := by
  have sepT : ∀ o : QslOpts, SepOk o.sep → qslSepOk o.sep = true := by
    intro o h
    rcases hs : o.sep with _ | s | ⟨b, _ | _⟩ <;> rw [hs] at h <;> simp_all [SepOk, qslSepOk]
  refine ⟨fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro warn n tp buf t o stl h
    have : qslSepOk o.sep = false := by
      rcases hs : o.sep with _ | s | ⟨b, _ | _⟩ <;> rw [hs] at h <;> simp_all [SepOk, qslSepOk]
    simp only [parseQslX, this]; rfl
  · intro warn n tp t o stl b h
    simp only [parseQslX, sepT o h, Bool.not_true, Bool.false_eq_true, ite_false]
    obtain ⟨kb, st, en, er, mx, sp⟩ := o
    have hunq : (fun s => unquoteToBytes (.bytes (s.map (fun c => if c == 43 then 32 else c)) false)) =
        (fun s => .ok (scan (plusSp s))) := by
      funext s; exact unquoteSpec_proven.2.2.2.2.1 _
    rcases sp with _ | s | ⟨c, _ | _⟩
    · exact absurd h (by simp [SepOk])
    · have hse : s.isEmpty = false := by cases s <;> simp_all [SepOk, qslSepOk]
      simp only [parseQsl, hse, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind,
        pure, Except.pure, sepBytes, qslAfter, qslLoop_eq, hunq]
      cases asciiEnc s with
      | error e => rfl
      | ok sep => cases b.isEmpty <;> cases mx <;> simp [py_throw]
    · have hse : c.isEmpty = false := by cases c <;> simp_all [SepOk, qslSepOk]
      simp only [parseQsl, hse, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind,
        pure, Except.pure, sepBytes, qslAfter, qslLoop_eq, hunq]
      cases b.isEmpty <;> cases mx <;> simp [py_throw]
    · exact absurd h (by simp [SepOk])
  · intro warn n tp t o stl e h he
    have hte : isTypeErr e = false := by cases e <;> simp_all [isTypeErr, PyExc.className]
    simp only [parseQslX, sepT o h, Bool.not_true, Bool.false_eq_true, ite_false, hte]
  · intro warn n tp buf o stl e h hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨m, rfl, rfl⟩ <;> refine ⟨fun e' => ?_, ?_, ?_⟩ <;>
      simp only [parseQslX, sepT o h, Bool.not_true, Bool.false_eq_true, ite_false, memoryviewRefusal,
        isTypeErr, ite_true, qslDeprecMsg]

/-- `parse_qsl` on every argument. -/
def ParseQslAll : Prop := ParseQslWhole ∧ ParseQslObj

theorem parseQslAll_proven : ParseQslAll := ⟨parseQslWhole_proven, parseQslObj_proven⟩

/-! ## `parse_qs`, :859-899 -/

/-- The distinct names, in the order they first occur. -/
def dedupKeys (l : List Str) : List Str := l.foldl (fun acc k => if acc.any (· == k) then acc else acc ++ [k]) []

/-- The dict `parse_qs` builds: each distinct name, in first-seen order, with all its values in
order. -/
def groupSpec (pairs : List (Str × Str)) : List (Str × List Str) :=
  (dedupKeys (pairs.map Prod.fst)).map (fun k => (k, (pairs.filter (·.1 == k)).map Prod.snd))

theorem mem_dedup_foldl (k : Str) : ∀ (l acc : List Str),
    k ∈ l.foldl (fun acc k => if acc.any (· == k) then acc else acc ++ [k]) acc ↔ k ∈ acc ∨ k ∈ l
  | [], acc => by simp
  | x :: r, acc => by
    simp only [List.foldl_cons]
    rw [mem_dedup_foldl k r]
    split
    · next h =>
      have : x ∈ acc := by simpa using h
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl this
          · exact Or.inr h
    · simp only [List.mem_append, List.mem_singleton, List.mem_cons]
      simp [or_assoc]

theorem groupPairs_spec : ∀ (l p : List (Str × Str)), groupPairs l (groupSpec p) = groupSpec (p ++ l)
  | [], p => by simp [groupPairs]
  | (n, v) :: r, p => by
    simp only [groupPairs]
    have hd : dedupKeys ((p ++ [(n, v)]).map Prod.fst) =
        if (dedupKeys (p.map Prod.fst)).any (· == n) then dedupKeys (p.map Prod.fst)
        else dedupKeys (p.map Prod.fst) ++ [n] := by
      simp [dedupKeys, List.foldl_append]
    have hany : (groupSpec p).any (·.1 == n) = (dedupKeys (p.map Prod.fst)).any (· == n) := by
      simp [groupSpec, List.any_map, Function.comp_def]
    have hfilt : ∀ k, ((p ++ [(n, v)]).filter (·.1 == k)).map Prod.snd =
        (p.filter (·.1 == k)).map Prod.snd ++ (if n == k then [v] else []) := by
      intro k; by_cases h : n = k <;> simp [List.filter_append, h]
    rw [hany]
    split
    · next h =>
      rw [show p ++ (n, v) :: r = (p ++ [(n, v)]) ++ r by simp, ← groupPairs_spec r (p ++ [(n, v)])]
      congr 1
      unfold groupSpec
      rw [hd, if_pos h, List.map_map]
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, hfilt]
      by_cases hk : k = n
      · subst hk; simp
      · have : (n == k) = false := beq_eq_false_iff_ne.2 (fun e => hk e.symm)
        have : (k == n) = false := beq_eq_false_iff_ne.2 hk
        simp [*]
    · next h =>
      rw [show p ++ (n, v) :: r = (p ++ [(n, v)]) ++ r by simp, ← groupPairs_spec r (p ++ [(n, v)])]
      congr 1
      unfold groupSpec
      rw [hd, if_neg h, List.map_append]
      have hnot : n ∉ p.map Prod.fst := by
        intro hm
        apply h
        have : n ∈ dedupKeys (p.map Prod.fst) := by
          unfold dedupKeys; rw [mem_dedup_foldl]; exact Or.inr hm
        exact List.any_eq_true.2 ⟨n, this, beq_self_eq_true n⟩
      congr 1
      · apply List.map_congr_left
        intro k hk
        have hkn : k ≠ n := by
          intro e; subst e; apply h; exact List.any_eq_true.2 ⟨k, hk, beq_self_eq_true k⟩
        have : (n == k) = false := beq_eq_false_iff_ne.2 (fun e => hkn e.symm)
        simp [hfilt, this]
      · have : p.filter (·.1 == n) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha he
          apply hnot
          exact List.mem_map.2 ⟨a, ha, by simpa using he⟩
        simp [hfilt, this]

/-- For every query and every option: `parse_qs` is `parse_qsl` (its errors included, as
`ParseQslWhole` pins it) grouped into a dict whose keys are the distinct names in the order
they first occur, each with every value of that name in order. `parse_qs('a=1&b=2&a=3') ==
{'a': ['1', '3'], 'b': ['2']}`. Source: the docstring ("Returns a dictionary") and the docs
("The dictionary keys are the unique query variable names and the values are lists of values
for each name"). -/
def ParseQsWhole : Prop :=
  (∀ (qs : Arg) (o : QslOpts), parseQs qs o = (parseQsl qs o).map groupSpec) ∧
  parseQs (.str (cs "a=1&b=2&a=3")) {} = .ok [(cs "a", [cs "1", cs "3"]), (cs "b", [cs "2"])] ∧
  parseQs (.str (cs "a=1&b")) { strict := true } = .error (.valueError "~bad query field")

theorem parseQsWhole_proven : ParseQsWhole := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro qs o
  unfold parseQs
  have := groupPairs_spec
  cases parseQsl qs o with
  | error e => rfl
  | ok pairs =>
    have h := groupPairs_spec pairs []
    simp only [List.nil_append] at h
    show Except.ok (groupPairs pairs []) = _
    rw [show ([] : List (Str × List Str)) = groupSpec [] from rfl, h]
    rfl

/-- `parse_qs` on every `qs`: `parse_qsl` with `_stacklevel=2` (:890-893) grouped as
`groupSpec`; on `None`/`str`/`bytes`/`bytearray` exactly `ParseQsWhole`; and so a false object
without the buffer protocol makes one `warnings.warn` call with `stacklevel=3`, which names the
caller of `parse_qs` (with `_stacklevel=1` it would name `parse_qs` itself inside
urllib/parse.py, which the default `ignore::DeprecationWarning` filter hides). The run: a
`warnings.warn` that succeeds only for `stacklevel == 3` lets `parse_qs(0)` return `{}`. -/
def ParseQsObj : Prop :=
  (∀ (warn : WarnFn) (qs : QsObj) (o : QslOpts), parseQsX warn qs o = (parseQslX warn qs o 2).map groupSpec) ∧
  (∀ (warn : WarnFn) (a : Arg) (o : QslOpts), parseQsX warn (.arg a) o = parseQs a o) ∧
  (∀ (warn : WarnFn) (n tp : String) (o : QslOpts), SepOk o.sep →
    parseQsX warn (.obj n tp none (.ok false)) o =
      (warn "DeprecationWarning" ("Accepting " ++ n ++
        " objects with false value in urllib.parse.parse_qsl() is deprecated as of 3.14") 3).map (fun _ => [])) ∧
  parseQsX (fun _ _ l => if l = 3 then .ok () else .error (.named "RecWarn" "")) (.obj "int" "int" none (.ok false)) {} = .ok []

theorem parseQsObj_proven : ParseQsObj := by
  have hmap : ∀ (warn : WarnFn) (qs : QsObj) (o : QslOpts), parseQsX warn qs o = (parseQslX warn qs o 2).map groupSpec := by
    intro warn qs o
    unfold parseQsX
    cases parseQslX warn qs o 2 with
    | error e => rfl
    | ok pairs =>
      have h := groupPairs_spec pairs []
      simp only [List.nil_append] at h
      show Except.ok (groupPairs pairs []) = _
      rw [show ([] : List (Str × List Str)) = groupSpec [] from rfl, h]
      rfl
  refine ⟨hmap, ?_, ?_, by decide +kernel⟩
  · intro warn a o
    rw [hmap, parseQsWhole_proven.1]; rfl
  · intro warn n tp o h
    rw [hmap, (parseQslObj_proven.2.2.2.2.1 warn n tp none o 2 _ h (Or.inl ⟨rfl, rfl⟩)).2.2]
    rw [show (2 : Int) + 1 = 3 from rfl]
    cases warn "DeprecationWarning" _ 3 <;> rfl

/-- `parse_qs` on every argument. -/
def ParseQsAll : Prop := ParseQsWhole ∧ ParseQsObj

theorem parseQsAll_proven : ParseQsAll := ⟨parseQsWhole_proven, parseQsObj_proven⟩

/-! ## `_encode_result`, :109-111, at every call site -/

/-- Every use of `_encode_result` (the result coercion `_coerce_args` returns for bytes
arguments): on the result objects of `urlsplit` and `urlparse` of ASCII bytes (`BytesTwin`,
`ParseBytesTwin`: the `str` result's fields each encoded, so the `bytes` result decodes back to
it), and on the `str` that `urlunsplit`/`urlunparse` build from bytes components
(`UnsplitBytesTwin`: the `bytes` of the `str` result, never the `str` itself); the runs
`urlunsplit((b'http', b'h', b'/p', b'', b''))` is `b'http://h/p'`, with `keep_empty=True`
`b'http://h/p?#'`, and `urlunparse((b'http', b'h', b'/p', b'x', None, bytearray(b'f')))` is
`b'http://h/p;x#f'`. -/
def EncodeResultWhole : Prop :=
  BytesTwin ∧ ParseBytesTwin ∧ UnsplitBytesTwin ∧
  urlunsplit { parts := [.bytes (cs "http") false, .bytes (cs "h") false, .bytes (cs "/p") false, .bytes [] false,
    .bytes [] false], keep := none } none = .ok (.bytes (cs "http://h/p") false) ∧
  urlunsplit { parts := [.bytes (cs "http") false, .bytes (cs "h") false, .bytes (cs "/p") false, .bytes [] false,
    .bytes [] false], keep := none } (some true) = .ok (.bytes (cs "http://h/p?#") false) ∧
  urlunparse { parts := [.bytes (cs "http") false, .bytes (cs "h") false, .bytes (cs "/p") false, .bytes (cs "x") false,
    .none, .bytes (cs "f") true], keep := none } none = .ok (.bytes (cs "http://h/p;x#f") false)

theorem encodeResultWhole_proven : EncodeResultWhole :=
  ⟨bytesTwin_proven, parseBytesTwin_proven, unsplitBytesTwin_proven, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- `geturl()` of `SplitResult`/`ParseResult` and their `Bytes` twins on every field tuple and
every `_keep_empty`, with the runs on default and `missing_as_none=True` results. -/
def GeturlWhole : Prop := SplitGeturlSpec ∧ ParseGeturlSpec ∧ GeturlRuns

theorem geturlWhole_proven : GeturlWhole := ⟨splitGeturlSpec_proven, parseGeturlSpec_proven, geturlRuns_proven⟩

/-- `_replace`/`__replace__` on every result, with the runs through `geturl()`. -/
def ReplaceAll : Prop := ReplaceWhole ∧ ReplaceRuns

theorem replaceAll_proven : ReplaceAll := ⟨replaceWhole_proven, replaceRuns_proven⟩

end PyLean.TextLibs.Url
