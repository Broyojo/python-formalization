import PyLean.TextLibs.CsvMend

/-!
`Modules/_csv.c`, CPython 3.15.2: the loop of `next(reader)` from any state of the parser, so with fields before and after the one that
spans the line break, and `writerow` for a row that mixes `str`, `None`, numbers and other objects.
-/

namespace PyLean.TextLibs.Csv.Mend

open PyLean PyLean.TextLibs PyLean.TextLibs.Csv

/-! ## The reader -/

/-- The parser reads the items `ls` from the state `s`, one after the other with an end of line after each, without an error, and after
each of them the record is still open; it is in the state `t` then. -/
inductive Open (d : Dialect) (lim : Int) : RSt → List (List Nat) → RSt → Prop
  | nil (s) : Open d lim s [] s
  | cons {s s' t l ls} : parseLine d lim s l = (s', Option.none) → s'.state ≠ .START_RECORD → Open d lim s' ls t → Open d lim s (l :: ls) t

/-- `next(reader)` (:925-996, :999-1006) for items that are `str`, whatever the reader did before. `items` leave the record open, in the state
`t`: the fields saved so far, the field that is being read, and the parser's state all go on to the next item.
* The item `last` closes the record: the row is the fields that it leaves, those of `t` among them.
* The parser refuses `last`: its error.
* The input ends: with nothing read, StopIteration; with an unfinished field, or inside quotes, csv.Error in strict mode, else the field is
  saved and the row is given (or the ValueError of its float conversion).
Just the items up to and with `last` are taken, and line_num has grown by their number. -/
def LoopOf (next : Dialect → Nat → RCtx → RCtx × Py (Option (List Field))) : Prop :=
  ∀ (d : Dialect) (s0 t : RSt) (n : Nat) (lim : Int) (items : List (List Nat)) (rest : List Step) (fuel : Nat),
    Open d lim (parseReset s0) items t → items.length + 5 ≤ fuel →
    (∀ last t', parseLine d lim t last = (t', Option.none) → t'.state = .START_RECORD →
      ∃ c', next d fuel (reader s0 n lim ((items.map fun l => .ret (.str l)) ++ .ret (.str last) :: rest)) =
          (c', .ok (some t'.fields)) ∧ c'.acts = rest ∧ c'.lineNum = (n + items.length + 1) % 2 ^ 64) ∧
    (∀ last t' e, parseLine d lim t last = (t', some e) →
      ∃ c', next d fuel (reader s0 n lim ((items.map fun l => .ret (.str l)) ++ .ret (.str last) :: rest)) =
          (c', .error e) ∧ c'.acts = rest ∧ c'.lineNum = (n + items.length + 1) % 2 ^ 64) ∧
    (next d fuel (reader s0 n lim (items.map fun l => .ret (.str l)))).2 =
      if t.field = [] ∧ t.state ≠ .IN_QUOTED_FIELD then .ok Option.none
      else if d.strict then .error (csvErr "unexpected end of data")
      else (parseSaveField d t).map fun u => some u.fields

def Loop : Prop := LoopOf readerNext

theorem save_null {d : Dialect} {s s' : RSt} (h : parseSaveField d s = .ok s') (hn : s.nullFields = false) : s'.nullFields = false := by
  unfold parseSaveField appendField at h
  simp only [hn, Bool.false_eq_true, if_false] at h
  split at h
  · cases h; rfl
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h; rfl

theorem add_null {lim : Int} {s s' : RSt} {c : Nat} (h : parseAddChar lim s c = .ok s') (hn : s.nullFields = false) : s'.nullFields = false := by
  unfold parseAddChar at h
  split at h
  · cases h
  · cases h; exact hn

theorem bind_null {s : RSt} {x : Py RSt} {f : RSt → Py RSt} (h : x.bind f = .ok s) (h1 : ∀ y, x = .ok y → y.nullFields = false)
    (h2 : ∀ y z, y.nullFields = false → f y = .ok z → z.nullFields = false) : s.nullFields = false := by
  cases x with
  | error e => cases h
  | ok y => exact h2 y s (h1 y rfl) h

theorem inField_null {d : Dialect} {lim : Int} {s s' : RSt} {c : Nat} (hn : s.nullFields = false) (h : inFieldStep d lim s c = .ok s') :
    s'.nullFields = false := by
  unfold inFieldStep at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact hn)
    | exact save_null h hn
    | exact add_null h hn
    | (refine bind_null h (fun y hy => ?_) fun y z hy hz => ?_
       · first | exact save_null hy hn | exact add_null hy hn
       · cases hz; exact hy)

theorem startField_null {d : Dialect} {lim : Int} {s s' : RSt} {c : Nat} (hn : s.nullFields = false) (h : startFieldStep d lim s c = .ok s') :
    s'.nullFields = false := by
  unfold startFieldStep at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact hn)
    | exact save_null h hn
    | exact add_null h hn
    | (refine bind_null h (fun y hy => ?_) fun y z hy hz => ?_
       · first | exact save_null hy hn | exact add_null hy hn
       · cases hz; exact hy)

theorem step_null {d : Dialect} {lim : Int} {s s' : RSt} {c : Nat} (hn : s.nullFields = false) (h : parseProcessChar d lim s c = .ok s') :
    s'.nullFields = false := by
  unfold parseProcessChar at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact hn)
    | exact save_null h hn
    | exact add_null h hn
    | exact startField_null hn h
    | exact startField_null (s := { s with state := .START_FIELD }) hn h
    | exact inField_null hn h
    | exact inField_null (s := { s with state := .IN_FIELD }) hn h
    | (refine bind_null h (fun y hy => ?_) fun y z hy hz => ?_
       · first | exact save_null hy hn | exact add_null hy hn
       · cases hz; exact hy)

theorem stepP_null {d : Dialect} {lim : Int} {s s' : RSt} {c : Nat} (hn : s.nullFields = false)
    (h : parseProcessCharP d lim s c = (s', Option.none)) : s'.nullFields = false := by
  unfold parseProcessCharP at h
  split at h
  · rename_i u hu; cases h; exact step_null hn hu
  · simp at h

theorem chars_null {d : Dialect} {lim : Int} : ∀ (l : List Nat) {s s' : RSt}, s.nullFields = false →
    parseChars d lim s l = (s', Option.none) → s'.nullFields = false
  | [], _, _, hn, h => by cases h; exact hn
  | c :: cs, s, s', hn, h => by
    unfold parseChars at h
    split at h
    · simp at h
    · rename_i u hu; exact chars_null cs (stepP_null hn hu) h

theorem line_null {d : Dialect} {lim : Int} {s s' : RSt} {l : List Nat} (hn : s.nullFields = false)
    (h : parseLine d lim s l = (s', Option.none)) : s'.nullFields = false := by
  unfold parseLine at h
  split at h
  · simp at h
  · rename_i u hu; exact stepP_null (chars_null l hn hu) h

theorem loop_open {d : Dialect} {lim : Int} {s t : RSt} {items : List (List Nat)} (h : Open d lim s items t) :
    ∀ (n fuel : Nat), s.nullFields = false → 1 ≤ fuel → t.nullFields = false ∧ ∃ m, (m + 1) % 2 ^ 64 = (n + items.length + 1) % 2 ^ 64 ∧
      ∀ acts, readerLoop d (fuel + 1 + items.length) (reader s n lim ((items.map fun l => .ret (.str l)) ++ acts)) =
        readerLoop d (fuel + 1) (reader t m lim acts) := by
  induction h with
  | nil s => intro n fuel hn _; exact ⟨hn, n, rfl, fun acts => rfl⟩
  | @cons s s' t l ls h1 h2 _ ih =>
    intro n fuel hn hf
    obtain ⟨a, m, b, k⟩ := ih ((n + 1) % 2 ^ 64) fuel (line_null hn h1) hf
    refine ⟨a, m, ?_, fun acts => ?_⟩
    · simp only [List.length_cons] at b ⊢; omega
    · rw [← k acts, show fuel + 1 + (l :: ls).length = (fuel + ls.length) + 2 by simp only [List.length_cons]; omega,
        show fuel + 1 + ls.length = (fuel + ls.length) + 1 by omega]
      unfold reader
      conv => lhs; unfold readerLoop
      simp only [List.map_cons, List.cons_append, iterNext, Obj.asStr, hn, Bool.false_eq_true, if_false, h1, h2]

theorem loop_proven : Loop := by
  intro d s0 t n lim items rest fuel ho hf
  obtain ⟨k, rfl⟩ : ∃ k, fuel = (k + 1 + 1 + items.length) + 1 := ⟨fuel - items.length - 3, by omega⟩
  obtain ⟨a, m, b, key⟩ := loop_open ho n (k + 1) rfl (by omega)
  have start : ∀ acts, readerNext d ((k + 1 + 1 + items.length) + 1) (reader s0 n lim ((items.map fun l => .ret (.str l)) ++ acts)) =
      readerLoop d (k + 2) (reader t m lim acts) := by
    intro acts
    rw [← key acts]
    conv => lhs; unfold readerNext
    rfl
  refine ⟨fun last t' h1 h2 => ?_, fun last t' e h1 => ?_, ?_⟩
  · refine ⟨reader { t' with fields := [], nullFields := true } ((m + 1) % 2 ^ 64) lim rest, ?_, rfl, b⟩
    rw [start]
    unfold reader
    simp only [readerLoop, iterNext, Obj.asStr, a, Bool.false_eq_true, if_false, h1, h2, if_true]
  · refine ⟨reader t' ((m + 1) % 2 ^ 64) lim rest, ?_, rfl, b⟩
    rw [start]
    unfold reader
    simp only [readerLoop, iterNext, Obj.asStr, a, Bool.false_eq_true, if_false, h1]
  · have := start []
    rw [List.append_nil] at this
    rw [this]
    unfold reader
    simp only [readerLoop, iterNext]
    by_cases h : t.field = [] ∧ t.state ≠ .IN_QUOTED_FIELD
    · rw [if_pos h, if_neg (by simp [h.1, h.2])]
    · rw [if_neg h, if_pos (by
        by_cases h1 : t.field = []
        · exact .inr (Classical.not_not.1 fun h2 => h ⟨h1, h2⟩)
        · exact .inl (by simpa using h1))]
      cases hs : d.strict
      · simp only [Bool.false_eq_true, if_false]
        cases parseSaveField d t <;> rfl
      · simp

/-! ## The writer -/

/-- What `writerow` looks at in a field. -/
inductive Kind where
  | text | numText | null | number | other
  deriving DecidableEq

/-- `str` and its subclasses; those of them that have `__index__`, `__int__` or `__float__`; `None`; what has `__index__`, `__int__` or `__float__` or is a complex (PyNumber_Check): int, bool, float,
Decimal; the rest. -/
def kind (f : Obj) : Kind :=
  if f.asStr.isSome then (if f.isNumber then .numText else .text) else if f.isNone then .null else if f.isNumber then .number else .other

/-- The quoting styles that ask for quotes round a field of each kind, whatever is in it. -/
def styles : Kind → List Int
  | .text => [QUOTE_ALL, QUOTE_NONNUMERIC, QUOTE_STRINGS, QUOTE_NOTNULL]
  | .numText => [QUOTE_ALL, QUOTE_STRINGS, QUOTE_NOTNULL]
  | .null => [QUOTE_ALL, QUOTE_NONNUMERIC]
  | .number => [QUOTE_ALL, QUOTE_NOTNULL]
  | .other => [QUOTE_ALL, QUOTE_NONNUMERIC, QUOTE_NOTNULL]

/-- `f` is written as the characters `t`: a `str` as it is, `None` as nothing, any other object as its `str()`. -/
def Text (f : Obj) (t : List Nat) : Prop :=
  match kind f with
  | .text | .numText => f.asStr = some t
  | .null => t = []
  | _ => f.pyStr = ([], .ok t)

/-- One field of the record: its text (`fieldText`, textlibs-csv-join-field), in quotes if the style asks for them. -/
def cell (d : Dialect) (p : Obj × List Nat) : List Nat := fieldText d ((styles (kind p.1)).contains d.quoting) p.2

/-- The record of the fields `ps`, objects with their characters: a delimiter between them. -/
def record (d : Dialect) : List (Obj × List Nat) → List Nat
  | [] => []
  | p :: ps => cell d p ++ ps.flatMap fun q => d.delimiter :: cell d q

/-- `writerow(seq)` (:1327-1428, :1438-1445) on a writer whose `write` returns None, for every iterable `seq` whose items are `ps`, objects
of any kind with the characters that are written for them:
* a character that needs an escape, without an escapechar: csv.Error, and `write` is not called;
* else `write` gets the record and the line terminator, once;
* but a record without a character that has a field, which is one empty field without quotes, is written as two quotes; under QUOTE_NONE,
  and for None under QUOTE_STRINGS and QUOTE_NOTNULL, it is csv.Error. -/
def MixedOf (w : Dialect → Nat → WCtx → Obj → WCtx × Py Obj) : Prop :=
  ∀ (d : Dialect) (seq : Obj) (ps : List (Obj × List Nat)) (c : WCtx) (fuel : Nat), Accepted d → c.calls = [] →
    ¬ (d.delimiter = 32 ∧ d.skipinitialspace = true) → ps.length + 1 < 2 ^ 31 → ps.length + 5 ≤ fuel →
    seq.getIter = .ok (ps.map fun p => .ret p.1) → (∀ p ∈ ps, Text p.1 p.2) →
    ((∃ p ∈ ps, blocked d p.2) → ∃ c', w d fuel c seq =
      (c', .error (csvErr "need to escape, but no escapechar set")) ∧ c'.written = c.written) ∧
    ((∀ p ∈ ps, ¬ blocked d p.2) →
      (¬ (∃ f, ps = [(f, [])] ∧ d.quoting ∉ styles (kind f)) → ∃ c', w d fuel c seq = (c', .ok .none) ∧
        c'.written = c.written ++ [record d ps ++ d.lineterminator]) ∧
      (∀ f, ps = [(f, [])] → d.quoting ∉ styles (kind f) →
        (d.quoting = QUOTE_NONE ∨ kind f = .null ∧ (d.quoting = QUOTE_STRINGS ∨ d.quoting = QUOTE_NOTNULL) →
          ∃ c', w d fuel c seq = (c', .error (csvErr "single empty field record must be quoted")) ∧ c'.written = c.written) ∧
        (¬ (d.quoting = QUOTE_NONE ∨ kind f = .null ∧ (d.quoting = QUOTE_STRINGS ∨ d.quoting = QUOTE_NOTNULL)) →
          ∃ c', w d fuel c seq = (c', .ok .none) ∧
            c'.written = c.written ++ [[d.quotechar, d.quotechar] ++ d.lineterminator])))

def Mixed : Prop := MixedOf writerowM

theorem style_eq {d : Dialect} (h : 0 ≤ d.quoting ∧ d.quoting ≤ 5) (f : Obj) :
    initialQuoted d f = (styles (kind f)).contains d.quoting := by
  have : d.quoting = 0 ∨ d.quoting = 1 ∨ d.quoting = 2 ∨ d.quoting = 3 ∨ d.quoting = 4 ∨ d.quoting = 5 := by omega
  cases f with
  | other a b k e n g i | strSub _ _ _ n => cases n <;> rcases this with h | h | h | h | h | h <;>
      simp [initialQuoted, kind, styles, h, QUOTE_ALL, QUOTE_NONNUMERIC, QUOTE_STRINGS, QUOTE_NOTNULL, Obj.isNumber, Obj.asStr, Obj.isNone]
  | _ => rcases this with h | h | h | h | h | h <;>
      simp [initialQuoted, kind, styles, h, QUOTE_ALL, QUOTE_NONNUMERIC, QUOTE_STRINGS, QUOTE_NOTNULL, Obj.isNumber, Obj.asStr, Obj.isNone]

theorem null_iff (f : Obj) : kind f = .null ↔ f.isNone = true := by
  cases f <;> simp [kind, Obj.isNone, Obj.asStr]
  all_goals split <;> simp

/-- One field of the loop. -/
theorem field_step {d : Dialect} (hv : 0 ≤ d.quoting ∧ d.quoting ≤ 5) (f : Obj) (t : List Nat) (ht : Text f t) (c : WCtx) (k : Nat)
    (r : List Step) (nf : Bool) :
    fieldLoop d (k + 2) c (.ret f :: r) nf =
      match joinAppend d c.buf c.numFields (if f.isNone then Option.none else some t) ((styles (kind f)).contains d.quoting) with
      | .error e => (c, .error e)
      | .ok (buf, n) => fieldLoop d (k + 1) { c with buf := buf, numFields := n } r f.isNone := by
  rw [← style_eq hv]
  unfold Text at ht
  conv => lhs; unfold fieldLoop
  by_cases hs : f.asStr.isSome = true
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hs
    have ht : f.asStr = some t := by
      cases hu : f.isNumber <;> simpa [kind, hs, hu] using ht
    have hn : f.isNone = false := by cases f <;> simp_all [Obj.asStr, Obj.isNone]
    simp only [ht, hn, Bool.false_eq_true, if_false]
    rfl
  · have hs : f.asStr = Option.none := by simpa using hs
    by_cases hn : f.isNone = true
    · simp only [hs, hn, if_true]
      rfl
    · have hn : f.isNone = false := by simpa using hn
      have ht : f.pyStr = ([], .ok t) := by
        cases hu : f.isNumber <;> simpa [kind, hs, hn, hu] using ht
      simp only [hs, hn, Bool.false_eq_true, if_false, ht, runEffs]
      rfl

def lastNone (ps : List (Obj × List Nat)) (nf : Bool) : Bool := match ps with
  | [] => nf
  | p :: ps => lastNone ps p.1.isNone

theorem fields_mixed {d : Dialect} (hv : 0 ≤ d.quoting ∧ d.quoting ≤ 5)
    (hs : ¬ (d.delimiter = 32 ∧ d.skipinitialspace = true)) : ∀ (ps : List (Obj × List Nat)) (c : WCtx) (fuel : Nat) (nf : Bool),
    0 ≤ c.numFields → c.numFields + ps.length + 1 < 2 ^ 31 → ps.length + 2 ≤ fuel → (∀ p ∈ ps, Text p.1 p.2) →
    ((∃ p ∈ ps, blocked d p.2) → ∃ c', fieldLoop d fuel c (ps.map fun p => .ret p.1) nf =
      (c', .error (csvErr "need to escape, but no escapechar set")) ∧ c'.written = c.written) ∧
    ((∀ p ∈ ps, ¬ blocked d p.2) → fieldLoop d fuel c (ps.map fun p => .ret p.1) nf =
      ({ c with buf := c.buf ++ (if 0 < c.numFields then ps.flatMap fun q => d.delimiter :: cell d q else record d ps),
                numFields := c.numFields + ps.length }, .ok (lastNone ps nf))) := by
  intro ps
  induction ps with
  | nil =>
    intro c fuel nf h0 h1 h2 _
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    refine ⟨fun ⟨f, hf, _⟩ => absurd hf (by simp), fun _ => ?_⟩
    simp [fieldLoop, record, lastNone]
  | cons p ps ih =>
    intro c fuel nf h0 h1 h2 ht
    simp only [List.length_cons] at h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 2 := ⟨fuel - 2, by omega⟩
    have hp := ht p (by simp)
    have hopt : (if p.1.isNone then Option.none else some p.2).getD [] = p.2 := by
      by_cases hn : p.1.isNone = true
      · have hk := (null_iff p.1).2 hn
        unfold Text at hp; rw [hk] at hp
        simp only [hn, if_true, Option.getD_none]; exact hp.symm
      · simp [hn]
    obtain ⟨j1, j2, _⟩ := (join_proven d c.buf c.numFields (if p.1.isNone then Option.none else some p.2)
      ((styles (kind p.1)).contains d.quoting) h0 (by omega)).1 (fun h => hs h.2)
    rw [hopt] at j1 j2
    have st := field_step hv p.1 p.2 hp c k (ps.map fun p => .ret p.1) nf
    simp only [List.map_cons]
    rw [st]
    by_cases hb : blocked d p.2
    · exact ⟨fun _ => ⟨c, by rw [j1 hb], rfl⟩, fun h => absurd hb (h p (by simp))⟩
    · have j := j2 hb
      obtain ⟨i1, i2⟩ := ih (WCtx.mk
        (c.buf ++ (if 0 < c.numFields then [d.delimiter] else []) ++ cell d p)
        (c.numFields + 1) c.written c.calls) (k + 1) p.1.isNone (by dsimp only; omega) (by dsimp only; omega) (by omega)
        (fun q hq => ht q (by simp [hq]))
      constructor
      · rintro ⟨x, hx, hxb⟩
        have hx' : x ∈ ps := by
          rcases List.mem_cons.1 hx with rfl | h
          · exact absurd hxb hb
          · exact h
        obtain ⟨c', r1, r2⟩ := i1 ⟨x, hx', hxb⟩
        refine ⟨c', ?_, r2⟩
        rw [j]
        exact r1
      · intro h
        have r := i2 fun x hx => h x (by simp [hx])
        rw [j]
        refine Eq.trans r ?_
        have hpos : 0 < c.numFields + 1 := by omega
        simp only [hpos, if_true, List.length_cons, Prod.mk.injEq, WCtx.mk.injEq, and_true, lastNone]
        refine ⟨?_, by omega⟩
        by_cases hn : 0 < c.numFields <;> simp [hn, record]

theorem record_nil {d : Dialect} {ps : List (Obj × List Nat)} (h : record d ps = []) (hr : ps ≠ []) :
    ∃ f, ps = [(f, [])] ∧ d.quoting ∉ styles (kind f) := by
  cases ps with
  | nil => exact absurd rfl hr
  | cons p ps =>
    simp only [record, List.append_eq_nil_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hf : ps = [] := by
      cases ps with
      | nil => rfl
      | cons g gs => simp at h2
    obtain ⟨f, t⟩ := p
    unfold cell fieldText at h1
    split at h1
    · simp at h1
    · next hq =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hq
      have ht : t = [] := escaped_nil h1
      exact ⟨f, by rw [hf, ht], by simpa using hq.1⟩

theorem mixed_proven : Mixed := by
  intro d seq ps c fuel hd hc hs hl hf hi ht
  have hv : 0 ≤ d.quoting ∧ d.quoting ≤ 5 := by
    obtain ⟨⟨a, ha⟩, _⟩ := hd
    exact (dialectValid_proven a d ha).1
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
  obtain ⟨r1, r2⟩ := fields_mixed hv hs ps { c with buf := [], numFields := 0 } (k + 2) false (Int.le_refl 0)
    (by dsimp only; omega) (by omega) ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c', a1, a2⟩ := r1 h
    exact ⟨c', by simp only [writerowM, hi, a1], a2⟩
  · have a := r2 h
    simp only [Int.lt_irrefl, if_false, List.nil_append, Int.zero_add] at a
    have hw : writerowM d (k + 3) c seq = finishRow d (k + 2)
        { c with buf := record d ps, numFields := (ps.length : Int) } (lastNone ps false) := by
      simp only [writerowM, hi, a]
    refine ⟨fun h1 => ?_, fun f h1 h2 => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
    · have hne : ¬ ((ps.length : Int) > 0 ∧ (record d ps).isEmpty = true) := by
        rintro ⟨b1, b2⟩
        exact h1 (record_nil (List.isEmpty_iff.1 b2) (by rintro rfl; simp at b1))
      refine ⟨{ c with buf := record d ps ++ d.lineterminator, numFields := (ps.length : Int), written := c.written ++ [record d ps ++ d.lineterminator] }, ?_, rfl⟩
      rw [hw]
      simp only [finishRow, if_neg hne, callWrite, hc]
    all_goals
      subst h1
      have e0 : record d [(f, [])] = [] := by
        have : (styles (kind f)).contains d.quoting = false := by simpa using h2
        simp [record, cell, fieldText, escaped, this, h2]
      have hnn : lastNone [(f, [])] false = f.isNone := rfl
    · refine ⟨{ c with buf := [], numFields := 1 }, ?_, rfl⟩
      rw [hw, e0, hnn]
      rw [null_iff] at h3
      simp [finishRow, h3]
    · have hj := ((join_proven d [] 0 Option.none true (by decide) (by decide)).1 (fun h => hs h.2)).2.1
        (by simp [blocked])
      have hj : joinAppend d [] 0 Option.none true = .ok ([d.quotechar, d.quotechar], 1) := by
        rw [hj]; simp [fieldText, escaped]
      refine ⟨{ c with buf := [d.quotechar, d.quotechar] ++ d.lineterminator, numFields := 1, written := c.written ++ [[d.quotechar, d.quotechar] ++ d.lineterminator] }, ?_, rfl⟩
      rw [hw, e0, hnn]
      rw [null_iff] at h3
      simp [finishRow, h3, hj, callWrite, hc]

/-! ## Wrong functions -/

/-- The fields saved before a line break are dropped when the reader goes on (the review's): `a,"x\n` then `y"\n` gives `[['x\ny']]`. -/
def dropsSaved (d : Dialect) (fuel : Nat) (c : RCtx) : RCtx × Py (Option (List Field)) := match c.acts with
  | .ret (.str l) :: r =>
    let s := (parseLine d c.limit (parseReset c.s) l).1
    if s.state = .START_RECORD then readerNext d fuel c else readerLoop d fuel { c with s := { s with fields := [] }, acts := r }
  | _ => readerNext d fuel c

/-- `a,"x\n`. -/
def l1 : List Nat := [97, 44, 34, 120, 10]
/-- `y"\n`. -/
def l2 : List Nat := [121, 34, 10]
def after1 : RSt := { fields := [.str [97]], state := .IN_QUOTED_FIELD, field := [120, 10] }

theorem open1 : Open excel 1000 (parseReset {}) [l1] after1 :=
  .cons (s' := after1) (by decide +kernel) (by decide) (.nil _)

theorem row1 {next} (h : LoopOf next) : (next excel 10 (reader {} 0 1000 [.ret (.str l1), .ret (.str l2)])).2 =
    .ok (some [.str [97], .str [120, 10, 121]]) := by
  obtain ⟨c', h1, _⟩ := (h excel {} after1 0 1000 [l1] [] 10 open1 (by decide)).1 l2
    (parseLine excel 1000 after1 l2).1 (by decide +kernel) (by decide +kernel)
  refine (congrArg Prod.snd h1).trans ?_
  show (Except.ok (some (parseLine excel 1000 after1 l2).1.fields) : Py (Option (List Field))) = _
  decide +kernel

theorem dropsSaved_wrong : ¬ LoopOf dropsSaved := fun h => absurd (row1 h) (by decide +kernel)
/-- One item, one row. -/
theorem lineRow_wrong : ¬ LoopOf (fun d fuel c => match c.acts with
    | .ret (.str l) :: r => ({ c with acts := r }, (parseSaveField d (parseLine d c.limit (parseReset c.s) l).1).map fun u => some u.fields)
    | _ => readerNext d fuel c) := fun h => absurd (row1 h) (by decide +kernel)
/-- The rest at the end of the input is given in strict mode too. -/
theorem laxEnd_wrong : ¬ LoopOf (fun d => readerNext { d with strict := false }) := fun h => by
  have := (h strictD {} after1 0 1000 [l1] [] 10
    (.cons (s' := after1) (by decide +kernel) (by decide) (.nil _)) (by decide)).2.2
  exact absurd this (by decide +kernel)
/-- An unfinished record is thrown away at the end of the input. -/
theorem dropsEnd_wrong : ¬ LoopOf (fun d fuel c => match readerNext d fuel c with
    | (c', .ok (some r)) => if c'.acts.isEmpty && c'.lineNum == 1 then (c', .ok Option.none) else (c', .ok (some r)) | r => r) := fun h => by
  have := (h excel {} after1 0 1000 [l1] [] 10 open1 (by decide)).2.2
  exact absurd this (by decide +kernel)

def quoted (q : Int) : Dialect := { excel with quoting := q }
theorem ok_quoted (q : Int) (h : q ∈ [0, 1, 2, 3, 4, 5]) : Accepted (quoted q) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  refine ⟨⟨{ quoting := some (.int q) }, ?_⟩, by show 44 < _; decide, .inl (by show 34 < _; decide), .inr rfl⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `[None, 5, 'a']`. -/
def three : List (Obj × List Nat) := [(.none, []), (.int 5, [53]), (.str [97], [97])]
theorem three_text : ∀ p ∈ three, Text p.1 p.2 := by
  intro p hp
  simp only [three, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rfl
  · show (Obj.int 5).pyStr = ([], .ok [53])
    have h1 : (toString (5 : Int).natAbs).toList.map Char.toNat = [53] := by decide +kernel
    simp only [Obj.pyStr, intText, h1]
    rfl
  · rfl

theorem three_out {w} (h : MixedOf w) (q : Int) (hq : q ∈ [0, 1, 2, 3, 4, 5]) (hb : ∀ p ∈ three, ¬ blocked (quoted q) p.2) :
    (w (quoted q) 9 {} (iterObj (three.map fun p => .ret p.1))).1.written = [record (quoted q) three ++ [13, 10]] := by
  obtain ⟨c', h1, h2⟩ := ((h (quoted q) (iterObj (three.map fun p => .ret p.1)) three {} 9 (ok_quoted q hq) rfl (by simp [quoted, excel])
    (by decide) (by decide) rfl three_text).2 hb).1 (by rintro ⟨f, hf, _⟩; simp [three] at hf)
  rw [h1]; exact h2

/-- `None` written as its `str()` (the review's). -/
theorem noneText_wrong : ¬ MixedOf (fun d fuel c o => match o with
    | .other a b k e n s (.ok steps) => writerowM d fuel c (.other a b k e n s (.ok (steps.map fun x => match x with
        | .ret .none => .ret (.str (strToList "None")) | x => x)))
    | o => writerowM d fuel c o) := fun h => absurd (three_out h 0 (by decide) (by decide +kernel)) (by decide +kernel)
/-- Numbers in quotes under QUOTE_NONNUMERIC (the review's). -/
theorem quotesNumbers_wrong : ¬ MixedOf (fun d => writerowM (if d.quoting = 2 then { d with quoting := 1 } else d)) :=
  fun h => absurd (three_out h 2 (by decide) (by decide +kernel)) (by decide +kernel)
/-- `str` asked before the number: a `str` subclass with `__float__` in quotes under QUOTE_NONNUMERIC (the review's). -/
theorem strFirst_wrong : ¬ MixedOf (fun d fuel c o => match o with
    | .other a b k e n s (.ok steps) => writerowM d fuel c (.other a b k e n s (.ok (steps.map fun x => match x with
        | .ret (.strSub t s k _) => .ret (.strSub t s k false) | x => x)))
    | o => writerowM d fuel c o) := fun h => by
  let f : Obj := .strSub (builtinTy "S") [120] .noMatch true
  obtain ⟨c', h1, h2⟩ := ((h (quoted 2) (iterObj [.ret f]) [(f, [120])] {} 9 (ok_quoted 2 (by decide)) rfl (by simp [quoted, excel])
    (by decide) (by decide) rfl (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; rfl)).2 (by decide +kernel)).1
    (by rintro ⟨g, hg, _⟩; simp at hg)
  have h3 := (congrArg (fun r => r.1.written) h1).trans h2
  exact absurd h3 (by decide +kernel)
/-- An int refused (the review's). -/
theorem refusesInt_wrong : ¬ MixedOf (fun d fuel c o => match o with
    | .other _ _ _ _ _ _ (.ok steps) => if steps.any (fun x => match x with | .ret (.int _) => true | _ => false)
        then (c, .error (.typeError "int")) else writerowM d fuel c o
    | o => writerowM d fuel c o) := fun h => absurd (three_out h 0 (by decide) (by decide +kernel)) (by decide +kernel)
/-- QUOTE_NOTNULL as QUOTE_STRINGS: numbers without quotes. -/
theorem notnullAsStrings_wrong : ¬ MixedOf (fun d => writerowM (if d.quoting = 5 then { d with quoting := 4 } else d)) :=
  fun h => absurd (three_out h 5 (by decide) (by decide +kernel)) (by decide +kernel)

end PyLean.TextLibs.Csv.Mend
