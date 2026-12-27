import PyLean.PyGrammar.Support.Iter

/-! What the functions of `Parser/tokenizer/readline_tokenizer.c` and `_PyTokenizer_FromUTF8` do. -/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_EOF E_ERROR E_DECODE utf8Decode utf8Encode)

/-- `bs` written at `inp`, and `inp` after it; what is before `inp` stays, what was after it is gone. -/
def Tok.put (s : Tok) (bs : List Nat) : Tok :=
  { s with mem := (List.range s.inp).map (fun i => s.mem.getD i 0) ++ bs, inp := s.inp + bs.length }

theorem upTo_eq (l : List Nat) (n : Nat) : (l ++ List.replicate (n - l.length) 0).take n = (List.range n).map fun i => l.getD i 0 := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_map]
  by_cases h : i < n
  · rw [ite_eq_left h, List.getElem?_range h]
    by_cases hl : i < l.length
    · simp [List.getElem?_append_left hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate, ite_eq_left (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hl)]
  · rw [ite_eq_right h, List.getElem?_eq_none (by simp; omega)]; rfl

/-! ### `tok_readline_string` -/

def typeErr (m : String) : Exn := ⟨["TypeError", "Exception", "BaseException", "object"], m, none⟩

/-- The text of the object that `readline` returned: with an encoding only `bytes` will do, which are decoded; without one only `str`. -/
def LineOf (dec : Codec) (enc : Option (List Nat)) (raw : Obj) (r : Except Exn (List Nat)) : Prop :=
  (∀ e b, enc = some e → raw = .bytes b → r = dec e b) ∧
  (∀ e, enc = some e → (∀ b, raw ≠ .bytes b) → r = .error (typeErr "readline() returned a non-bytes object")) ∧
  (∀ cs, enc = none → raw = .str cs → r = .ok cs) ∧
  (enc = none → (∀ cs, raw ≠ .str cs) → r = .error (typeErr "readline() returned a non-string object"))

abbrev ReadFn := Readline → Codec → (Tok → Nat → Bool) → Tok → Bool × Tok

/-- `tok_readline_string(tok)`. After the call of `readline`, in the state `q` that it leaves: `StopIteration`, or a subclass, is cleared
and the result is 1 with nothing added. Any other exception, of `readline`, of the codec, for an object of the wrong type or for a
surrogate, stays, the tokenizer is at `E_DECODE` without a buffer, and the result is 0. Without room it is 0 with `E_NOMEM`. Else the text
is added after `inp` in UTF-8, `line_start` is `cur`, and the result is 1. -/
def ReadIs (f : ReadFn) : Prop := ∀ call dec room s,
  let q := (call s).2
  let failed (e : Exn) : Bool × Tok := (false, { errorRet q with err := some e })
  (∀ e, (call s).1 = .error e →
    (e.isA "StopIteration" = true → f call dec room s = (true, { q with err := none })) ∧
    (e.isA "StopIteration" = false → f call dec room s = failed e)) ∧
  ∀ raw t, (call s).1 = .ok raw → LineOf dec q.encoding raw t →
    (∀ e, t = .error e → f call dec room s = failed e) ∧
    ∀ cs, t = .ok cs →
      (cs.any isSurrogate = true → f call dec room s = failed (surrogateExn cs)) ∧
      (cs.any isSurrogate = false →
        (room q ((utf8Encode cs).length + 2) = false → f call dec room s = (false, { q with done := 15 })) ∧
        (room q ((utf8Encode cs).length + 2) = true → f call dec room s = (true, { q.put (utf8Encode cs) with lineStart := q.cur })))

theorem lineOf_unique {dec : Codec} {enc : Option (List Nat)} {raw : Obj} {a b : Except Exn (List Nat)} (ha : LineOf dec enc raw a)
    (hb : LineOf dec enc raw b) : a = b := by
  cases enc with
  | none => cases raw with
    | str cs => rw [ha.2.2.1 cs rfl rfl, hb.2.2.1 cs rfl rfl]
    | bytes b => rw [ha.2.2.2 rfl (by simp), hb.2.2.2 rfl (by simp)]
    | other => rw [ha.2.2.2 rfl (by simp), hb.2.2.2 rfl (by simp)]
  | some e => cases raw with
    | bytes b => rw [ha.1 e b rfl rfl, hb.1 e b rfl rfl]
    | str cs => rw [ha.2.1 e rfl (by simp), hb.2.1 e rfl (by simp)]
    | other => rw [ha.2.1 e rfl (by simp), hb.2.1 e rfl (by simp)]

theorem lineObject_is (dec : Codec) (enc : Option (List Nat)) (raw : Obj) : LineOf dec enc raw (lineObject dec enc raw) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro e b rfl rfl; rfl
  · rintro e rfl h; cases raw <;> first | rfl | exact absurd rfl (h _)
  · rintro cs rfl rfl; rfl
  · rintro rfl h; cases raw <;> first | rfl | exact absurd rfl (h _)

theorem read_eq (call : Readline) (dec : Codec) (room : Tok → Nat → Bool) (s : Tok) : readlineString call dec room s =
    match (call s).1 with
    | .error e => if e.isA "StopIteration" then (true, { (call s).2 with err := none }) else (false, { errorRet (call s).2 with err := some e })
    | .ok raw => match lineObject dec (call s).2.encoding raw with
      | .error e => (false, { errorRet (call s).2 with err := some e })
      | .ok cs => if cs.any isSurrogate then (false, { errorRet (call s).2 with err := some (surrogateExn cs) })
        else if !room (call s).2 ((utf8Encode cs).length + 2) then (false, { (call s).2 with done := 15 })
        else (true, { (call s).2.put (utf8Encode cs) with lineStart := (call s).2.cur }) := by
  unfold readlineString
  rcases hc : call s with ⟨_ | raw, q⟩
  · rfl
  · have key : ∀ cs, (match asUtf8 cs with
        | .error e => (false, errorRet { q with err := some e })
        | .ok buf => if (!room q (buf.length + 2)) = true then (false, { q with done := 15 })
          else (true, { q with mem := (q.mem ++ List.replicate (q.inp - q.mem.length) 0).take q.inp ++ buf, inp := q.inp + buf.length, lineStart := q.cur })) =
        if cs.any isSurrogate then (false, { errorRet q with err := some (surrogateExn cs) })
        else if !room q ((utf8Encode cs).length + 2) then (false, { q with done := 15 })
        else (true, { q.put (utf8Encode cs) with lineStart := q.cur }) := by
      intro cs
      by_cases h : cs.any isSurrogate = true
      · simp only [asUtf8, h, ite_true]; rfl
      · simp only [asUtf8, h, ite_false, upTo_eq]; rfl
    dsimp only
    cases lineObject dec q.encoding raw with
    | error e => rfl
    | ok cs => exact key cs

theorem read_is : ReadIs readlineString := by
  intro call dec room s q failed
  refine ⟨fun e h => ⟨fun h' => ?_, fun h' => ?_⟩, fun raw t h ht => ?_⟩
  · rw [read_eq, h]; simp only [h', ite_true]; rfl
  · rw [read_eq, h]; simp only [h', Bool.false_eq_true, ite_false]; rfl
  · have ht : lineObject dec q.encoding raw = t := lineOf_unique (lineObject_is dec _ raw) ht
    refine ⟨fun e he => ?_, fun cs hcs => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩⟩
    · rw [read_eq, h]; simp only [show lineObject dec (call s).2.encoding raw = .error e from ht.trans he]; rfl
    all_goals
      rw [read_eq, h]
      simp only [show lineObject dec (call s).2.encoding raw = .ok cs from ht.trans hcs, h1, ite_true, Bool.false_eq_true, ite_false]
    · rfl
    · simp only [show room (call s).2 ((utf8Encode cs).length + 2) = false from h2, Bool.not_false, ite_true]; rfl
    · simp only [show room (call s).2 ((utf8Encode cs).length + 2) = true from h2, Bool.not_true, Bool.false_eq_true, ite_false]; rfl

theorem read_unique (g : ReadFn) (h : ReadIs g) : g = readlineString := by
  funext call dec room s
  have a := h call dec room s
  have b := read_is call dec room s
  cases hc : (call s).1 with
  | error e =>
    cases he : e.isA "StopIteration" with
    | true => exact ((a.1 e hc).1 he).trans ((b.1 e hc).1 he).symm
    | false => exact ((a.1 e hc).2 he).trans ((b.1 e hc).2 he).symm
  | ok raw =>
    have hl := lineObject_is dec (call s).2.encoding raw
    have a := a.2 raw _ hc hl
    have b := b.2 raw _ hc hl
    generalize lineObject dec (call s).2.encoding raw = t at a b
    cases t with
    | error e => exact (a.1 e rfl).trans (b.1 e rfl).symm
    | ok cs =>
      have a := a.2 cs rfl
      have b := b.2 cs rfl
      cases h1 : cs.any isSurrogate with
      | true => exact (a.1 h1).trans (b.1 h1).symm
      | false =>
        cases h2 : room (call s).2 ((utf8Encode cs).length + 2) with
        | false => exact ((a.2 h1).1 h2).trans ((b.2 h1).1 h2).symm
        | true => exact ((a.2 h1).2 h2).trans ((b.2 h1).2 h2).symm

/-- Wrong: every exception of `readline` ends the text. -/
def readAnyEnd : ReadFn := fun call dec room s => match (call s).1 with
  | .error _ => (true, { (call s).2 with err := none })
  | _ => readlineString call dec room s
/-- Wrong: a `str` will do although there is an encoding. -/
def readLax : ReadFn := fun call dec room s =>
  readlineString (fun s => match call s with | (.ok (.str cs), q) => (.ok (.bytes (utf8Encode cs)), q) | r => r) dec room s
/-- Wrong: `line_start` is where the new text begins. -/
def readStart : ReadFn := fun call dec room s =>
  let r := readlineString call dec room s
  (r.1, if r.1 then { r.2 with lineStart := (call s).2.inp } else r.2)
/-- Wrong: the state before the call is used after it. -/
def readStale : ReadFn := fun call dec room s => readlineString (fun s => ((call s).1, s)) dec room s

def givesObj (o : Obj) : Readline := fun s => (.ok o, s)
def decOk : Codec := fun _ b => .ok b
def yes : Tok → Nat → Bool := fun _ _ => true

def ReadLaw : Prop :=
  ReadIs readlineString ∧ (∀ g, ReadIs g → g = readlineString) ∧ ¬ ReadIs readAnyEnd ∧ ¬ ReadIs readLax ∧ ¬ ReadIs readStart ∧ ¬ ReadIs readStale

theorem readLaw_proven : ReadLaw := by
  refine ⟨read_is, read_unique, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h := ((h (fun s => (.error (mkExn "ValueError" ""), s)) decOk yes {}).1 _ rfl).2 (by decide)
    exact absurd (congrArg (·.1) h) (by decide)
  · have h := ((h (givesObj (.str [97])) decOk yes { encoding := some [] }).2 _ _ rfl (lineObject_is _ _ _)).1 _ rfl
    exact absurd (congrArg (·.1) h) (by decide)
  · have h := (((h (givesObj (.str [97])) decOk yes { inp := 1 }).2 _ _ rfl (lineObject_is _ _ _)).2 _ rfl).2 (by decide)
    exact absurd (congrArg (·.2.lineStart) (h.2 rfl)) (by decide)
  · have h := (((h (fun s => (.ok (.str [97]), { s with lineno := 5 })) decOk yes {}).2 _ _ rfl (lineObject_is _ _ _)).2 _ rfl).2 (by decide)
    exact absurd (congrArg (·.2.lineno) (h.2 rfl)) (by decide)

/-! ### `tok_underflow_readline` -/

abbrev UnderFn := Readline → Codec → (Tok → Nat → Bool) → Underflow → Tok → Bool × Tok

/-- `tok_underflow_readline(tok)`. Between tokens, outside f-strings, the buffer starts anew. Then `tok_readline_string` runs; `q` is the
state after it. If it fails, so does this. If nothing is left to read, 0 with `E_EOF`. Else the line gets a newline if its last byte is
none, which `implicit_newline` tells; `lineno` goes up and the column is 0. Without an encoding `_PyTokenizer_ensure_utf8` looks at the
text, and if it says no, the result is 0 at `E_DECODE` without a buffer. Else the result is whether `done` is still `E_OK`. -/
def UnderIs (f : UnderFn) : Prop := ∀ call dec room ensure s r q,
  readlineString call dec room (if s.start = none ∧ s.modeIndex = 0 then { s with cur := s.buf, inp := s.buf } else s) = (r, q) →
  (r = false → f call dec room ensure s = (false, q)) ∧
  (r = true → q.inp = q.cur → f call dec room ensure s = (false, { q with done := E_EOF })) ∧
  (r = true → q.inp ≠ q.cur →
    let nl := q.at (q.inp - 1) = 10
    let line := { (if nl then q else q.put [10]) with lineno := q.lineno + 1, col := 0, implicitNewline := decide (¬ nl) }
    (q.encoding ≠ none → f call dec room ensure s = (decide (q.done = E_OK), line)) ∧
    (q.encoding = none → ∀ ok q', ensure line = (ok, q') →
      (ok = false → f call dec room ensure s = (false, errorRet q')) ∧ (ok = true → f call dec room ensure s = (decide (q'.done = E_OK), q'))))

/-- The body after the call of `tok_readline_string`. -/
def underTail (ensure : Underflow) (r : Bool × Tok) : Bool × Tok :=
  let s := r.2
  if !r.1 then (false, s)
  else if s.inp = s.cur then (false, { s with done := E_EOF })
  else
    let s := { s with implicitNewline := false }
    let s := if s.at (s.inp - 1) ≠ 10 then
        let s := { s with mem := (s.mem ++ List.replicate (s.inp - s.mem.length) 0).take s.inp ++ [10] }
        let s := { s with inp := s.inp + 1 }
        { s with implicitNewline := true }
      else s
    let s := { s with lineno := s.lineno + 1 }
    let s := { s with col := 0 }
    let r : Bool × Tok := if s.encoding.isNone then ensure s else (true, s)
    if !r.1 then (false, errorRet r.2) else (decide (r.2.done = E_OK), r.2)

theorem tail_eq (ensure : Underflow) (r : Bool) (q : Tok) : underTail ensure (r, q) =
    if !r then (false, q) else if q.inp = q.cur then (false, { q with done := E_EOF }) else
      let line := { (if q.at (q.inp - 1) = 10 then q else q.put [10]) with
        lineno := q.lineno + 1, col := 0, implicitNewline := decide (¬ q.at (q.inp - 1) = 10) }
      let r : Bool × Tok := if q.encoding.isNone then ensure line else (true, line)
      if !r.1 then (false, errorRet r.2) else (decide (r.2.done = E_OK), r.2) := by
  by_cases h10 : q.at (q.inp - 1) = 10
  · have h10' : ¬ ({ q with implicitNewline := false } : Tok).at (q.inp - 1) ≠ 10 := fun k => k h10
    simp only [underTail, ite_eq_right h10', ite_eq_left h10, h10, not_true_eq_false, decide_false]
    rfl
  · have h10' : ({ q with implicitNewline := false } : Tok).at (q.inp - 1) ≠ 10 := h10
    simp only [underTail, ite_eq_left h10', ite_eq_right h10, h10, not_false_eq_true, decide_true, upTo_eq]
    rfl

theorem under_is : UnderIs underflowReadline := by
  intro call dec room ensure s r q h
  have hs : (if (decide (s.start = none) && decide (s.modeIndex = 0)) = true then { s with cur := s.buf, inp := s.buf } else s) =
      if s.start = none ∧ s.modeIndex = 0 then { s with cur := s.buf, inp := s.buf } else s := by
    by_cases h : s.start = none ∧ s.modeIndex = 0
    · rw [ite_eq_left h, ite_eq_left (by simp [h.1, h.2])]
    · rw [ite_eq_right h, ite_eq_right (by simpa using h)]
  have key : underflowReadline call dec room ensure s = underTail ensure (r, q) := by
    rw [← h, ← hs]; rfl
  rw [tail_eq] at key
  refine ⟨fun hr => ?_, fun hr hi => ?_, fun hr hi => ⟨fun he => ?_, fun he ok q' hq => ⟨fun ho => ?_, fun ho => ?_⟩⟩⟩
  · subst hr; rw [key]; rfl
  · subst hr; rw [key]; simp only [Bool.not_true, Bool.false_eq_true, ite_false]; rw [ite_eq_left hi]
  all_goals
    subst hr; rw [key]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ite_eq_right hi]
  · have : q.encoding.isNone = false := by cases hq : q.encoding with | none => exact absurd hq he | some _ => rfl
    simp only [this, Bool.false_eq_true, ite_false, Bool.not_true]
    split <;> rfl
  all_goals
    have hn : q.encoding.isNone = true := by rw [he]; rfl
    simp only [hn, ite_true]
    subst ho
  · erw [hq]; rfl
  · erw [hq]; rfl

theorem under_unique (g : UnderFn) (h : UnderIs g) : g = underflowReadline := by
  funext call dec room ensure s
  rcases hp : readlineString call dec room (if s.start = none ∧ s.modeIndex = 0 then { s with cur := s.buf, inp := s.buf } else s) with ⟨r, q⟩
  have a := h call dec room ensure s _ _ hp
  have b := under_is call dec room ensure s _ _ hp
  cases r with
  | false => exact (a.1 rfl).trans (b.1 rfl).symm
  | true =>
    by_cases hi : q.inp = q.cur
    · exact (a.2.1 rfl hi).trans (b.2.1 rfl hi).symm
    · have a := a.2.2 rfl hi
      have b := b.2.2 rfl hi
      by_cases he : q.encoding = none
      · have a := a.2 he _ _ rfl
        have b := b.2 he _ _ rfl
        generalize ensure _ = p at a b
        obtain ⟨ok, q'⟩ := p
        cases ok with
        | false => exact (a.1 rfl).trans (b.1 rfl).symm
        | true => exact (a.2 rfl).trans (b.2 rfl).symm
      · exact (a.1 he).trans (b.1 he).symm

/-- Wrong: `implicit_newline` is never set. -/
def underQuiet : UnderFn := fun call dec room ensure s =>
  let r := underflowReadline call dec room ensure s
  (r.1, if r.1 then { r.2 with implicitNewline := false } else r.2)
/-- Wrong: the text is not looked at. -/
def underTrust : UnderFn := fun call dec room _ s => underflowReadline call dec room (fun s => (true, s)) s
/-- Wrong: the end of the text gives no `E_EOF`. -/
def underEnd : UnderFn := fun call dec room ensure s =>
  let r := underflowReadline call dec room ensure s
  (r.1, { r.2 with done := if r.2.done = E_EOF then E_OK else r.2.done })
/-- Wrong: the buffer grows for ever. -/
def underGrow : UnderFn := fun call dec room ensure s => underflowReadline call dec room ensure { s with buf := s.cur }

def UnderLaw : Prop :=
  UnderIs underflowReadline ∧ (∀ g, UnderIs g → g = underflowReadline) ∧ ¬ UnderIs underQuiet ∧ ¬ UnderIs underTrust ∧ ¬ UnderIs underEnd ∧
  ¬ UnderIs underGrow

theorem underLaw_proven : UnderLaw := by
  let ens : Underflow := fun s => (true, s)
  refine ⟨under_is, under_unique, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h := ((h (givesObj (.str [97])) decOk yes ens {} _ _ rfl).2.2 (by decide) (by decide)).2 (by decide) _ _ rfl
    exact absurd (congrArg (·.2.implicitNewline) (h.2 rfl)) (by decide)
  · have h := ((h (givesObj (.str [97])) decOk yes (fun s => (false, s)) {} _ _ rfl).2.2 (by decide) (by decide)).2 (by decide) _ _ rfl
    exact absurd (congrArg (·.1) (h.1 rfl)) (by decide)
  · have h := (h (givesObj (.str [])) decOk yes ens {} _ _ rfl).2.1 (by decide) (by decide)
    exact absurd (congrArg (·.2.done) h) (by decide)
  · have h := ((h (givesObj (.str [97])) decOk yes ens { cur := 1, inp := 1 } _ _ rfl).2.2 (by decide) (by decide)).2 (by decide) _ _ rfl
    exact absurd (congrArg (·.2.inp) (h.2 rfl)) (by decide)

/-! ### `_PyTokenizer_FromReadline` -/

abbrev FromReadFn := Nat → Int → Int → Int → Option (List Nat) → Bool → Bool → Option Exn → Option (Raw × Option (List Nat)) × Option Exn

/-- `_PyTokenizer_FromReadline(readline, enc, exec_input, preserve_crlf)`: `NULL` with `MemoryError` if one of the two allocations, or
three with an encoding, fails; else a fresh state but for an empty buffer of 8192 bytes, a copy of the encoding, `STATE_NORMAL`, the
callable and its underflow function. The last two arguments do nothing. No line is read. -/
def FromReadIs (f : FromReadFn) : Prop := ∀ room b e o enc x y err,
  let need := if enc = none then 2 else 3
  (room < need → f room b e o enc x y err = (none, some noMemory)) ∧
  (need ≤ room → ∃ t, Fresh t ∧ f room b e o enc x y err =
    (some ({ { t with buf := b, cur := b, inp := b, stop := b + 8192, encoding := if enc = none then 0 else e } with
      decodingState := 2, underflow := UNDERFLOW_READLINE, readline := o }, enc), err))

theorem fresh_new : Fresh (fill zeroRaw) := by
  obtain ⟨-, -, t, a, b⟩ := new_is none
  obtain rfl := Option.some.inj a
  exact b

theorem fromRead_is : FromReadIs fromReadline := by
  intro room b e o enc x y err need
  refine ⟨fun h => ?_, fun h => ⟨fill zeroRaw, fresh_new, ?_⟩⟩
  · simp only [need] at h
    match room, enc, h with
    | 0, _, _ => rfl
    | 1, _, _ => rfl
    | 2, some _, _ => rfl
    | 2, none, h => exact absurd h (by decide)
    | n + 3, none, h => rw [ite_eq_left rfl] at h; omega
    | n + 3, some _, h => rw [ite_eq_right (by simp)] at h; omega
  · simp only [need] at h
    have h0 : 0 < room := by split at h <;> omega
    have h2 : ¬ room < 2 := by split at h <;> omega
    cases enc with
    | none => simp only [fromReadline, tokNew, h0, decide_true, ite_true, h2, ite_false]; rfl
    | some s =>
      have h3 : ¬ room < 3 := by rw [ite_eq_right (by simp)] at h; omega
      simp only [fromReadline, tokNew, h0, decide_true, ite_true, h2, h3, ite_false]; rfl

/-- Wrong: the encoding is not kept. -/
def fromNoEnc : FromReadFn := fun room b e o _ x y err => fromReadline room b e o none x y err
/-- Wrong: the exception of a failed allocation is not set. -/
def fromSilent : FromReadFn := fun room b e o enc x y err => ((fromReadline room b e o enc x y err).1, err)
/-- Wrong: the encoding is still to be found. -/
def fromSeek : FromReadFn := fun room b e o enc x y err =>
  ((fromReadline room b e o enc x y err).1.map fun r => ({ r.1 with decodingState := 1 }, r.2), (fromReadline room b e o enc x y err).2)

def FromReadLaw : Prop :=
  FromReadIs fromReadline ∧ (∀ g, FromReadIs g → g = fromReadline) ∧ ¬ FromReadIs fromNoEnc ∧ ¬ FromReadIs fromSilent ∧ ¬ FromReadIs fromSeek

theorem fromReadLaw_proven : FromReadLaw := by
  refine ⟨fromRead_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext room b e o enc x y err
    have a := h room b e o enc x y err
    have b' := fromRead_is room b e o enc x y err
    by_cases hr : room < if enc = none then 2 else 3
    · exact (a.1 hr).trans (b'.1 hr).symm
    · obtain ⟨t, h1, h2⟩ := a.2 (Nat.le_of_not_lt hr)
      obtain ⟨u, h3, h4⟩ := b'.2 (Nat.le_of_not_lt hr)
      rw [h2, h4, fresh_unique h1 h3]
  · obtain ⟨t, -, h⟩ := (h 3 1 1 1 (some []) true true none).2 (by decide)
    have k : (some none : Option (Option (List Nat))) = some (some []) := congrArg (·.1.map (·.2)) h
    exact absurd k (by decide)
  · exact absurd (congrArg (·.2) ((h 0 1 1 1 none true true none).1 (by decide))) (by decide)
  · obtain ⟨t, -, h⟩ := (h 2 1 1 1 none true true none).2 (by decide)
    have k : (some 1 : Option Int) = some 2 := congrArg (·.1.map (·.1.decodingState)) h
    exact absurd k (by decide)

/-! ### `_PyTokenizer_FromUTF8` -/

abbrev FromUtf8Fn := Translate → Nat → Int → Int → List Nat → Bool → Bool → Option Exn → Option (Raw × Texts) × Option Exn

/-- `_PyTokenizer_FromUTF8(str, exec_input, preserve_crlf)`: `NULL` with `MemoryError` if an allocation fails; else a fresh state whose
buffer, `input` and `str` are the text that `_PyTokenizer_translate_newlines` makes with the same arguments, of which nothing has been
read (`inp` is at its start), whose encoding is `utf-8`, with no `enc`, `STATE_NORMAL` and the underflow function for strings. No cookie is
looked for, and the bytes are not checked. -/
def FromUtf8Is (f : FromUtf8Fn) : Prop := ∀ translate room b e str x y err,
  (room < 2 ∨ translate str x y = none → f translate room b e str x y err = (none, some noMemory)) ∧
  ∀ s, 2 ≤ room → translate str x y = some s → ∃ t, Fresh t ∧ f translate room b e str x y err =
    (some ({ { t with buf := b, cur := b, inp := b, stop := b, input := b, str := b } with
      encoding := e, decodingState := 2, underflow := UNDERFLOW_STRING }, ⟨s, ofS "utf-8"⟩), err)

theorem fromUtf8_is : FromUtf8Is fromUtf8 := by
  intro translate room b e str x y err
  refine ⟨fun h => ?_, fun s hr hs => ⟨fill zeroRaw, fresh_new, ?_⟩⟩
  · by_cases h0 : 0 < room
    · cases ht : translate str x y with
      | none => simp only [fromUtf8, tokNew, h0, decide_true, ite_true, ht]
      | some s =>
        have hr : room < 2 := h.resolve_right (by rw [ht]; simp)
        simp only [fromUtf8, tokNew, h0, decide_true, ite_true, ht, hr]
    · obtain rfl : room = 0 := by omega
      rfl
  · have h0 : 0 < room := by omega
    have h2 : ¬ room < 2 := by omega
    simp only [fromUtf8, tokNew, h0, decide_true, ite_true, hs, h2, ite_false]; rfl

/-- Wrong: carriage returns are always translated. -/
def utfCr : FromUtf8Fn := fun translate room b e str x _ err => fromUtf8 translate room b e str x false err
/-- Wrong: the text counts as read. -/
def utfRead : FromUtf8Fn := fun translate room b e str x y err =>
  ((fromUtf8 translate room b e str x y err).1.map fun r => ({ r.1 with inp := b + r.2.source.length }, r.2),
    (fromUtf8 translate room b e str x y err).2)
/-- Wrong: the text as it was given. -/
def utfRaw : FromUtf8Fn := fun _ room b e str x y err => fromUtf8 (fun s _ _ => some s) room b e str x y err

def FromUtf8Law : Prop :=
  FromUtf8Is fromUtf8 ∧ (∀ g, FromUtf8Is g → g = fromUtf8) ∧ ¬ FromUtf8Is utfCr ∧ ¬ FromUtf8Is utfRead ∧ ¬ FromUtf8Is utfRaw

theorem fromUtf8Law_proven : FromUtf8Law := by
  refine ⟨fromUtf8_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext translate room b e str x y err
    have a := h translate room b e str x y err
    have b' := fromUtf8_is translate room b e str x y err
    by_cases hr : room < 2 ∨ translate str x y = none
    · exact (a.1 hr).trans (b'.1 hr).symm
    · cases ht : translate str x y with
      | none => exact absurd (.inr ht) hr
      | some s =>
        have h2 : 2 ≤ room := Nat.le_of_not_lt fun k => hr (.inl k)
        obtain ⟨t, h1, h2'⟩ := a.2 s h2 ht
        obtain ⟨u, h3, h4⟩ := b'.2 s h2 ht
        rw [h2', h4, fresh_unique h1 h3]
  · obtain ⟨t, -, h⟩ := (h (fun _ _ y => some [if y then 1 else 0]) 2 1 1 [] true true none).2 _ (by decide) rfl
    have k : (some [0] : Option (List Nat)) = some [1] := congrArg (·.1.map (·.2.source)) h
    exact absurd k (by decide)
  · obtain ⟨t, -, h⟩ := (h (fun s _ _ => some s) 2 1 1 [97] true true none).2 _ (by decide) rfl
    have k : (some 2 : Option Int) = some 1 := congrArg (·.1.map (·.1.inp)) h
    exact absurd k (by decide)
  · obtain ⟨t, -, h⟩ := (h (fun _ _ _ => some []) 2 1 1 [97] true true none).2 _ (by decide) rfl
    have k : (some [97] : Option (List Nat)) = some [] := congrArg (·.1.map (·.2.source)) h
    exact absurd k (by decide)

end PyLean.PyGrammar.Support
