import PyLean.UnicodeObj.ObjectJoinProps

/-!
`str.join`: `unicode_join(self, iterable)`, Objects/unicodeobject.c:12267-12272, which is
`PyUnicode_Join(self, iterable)` (:10019-10042) with `self` as the separator, so through
`PySequence_Fast` (Objects/abstract.c:2103-2129) and `_PyUnicode_JoinArray` (:10045-10209).

`self` is a `str` (exact or a subclass instance; `_PyUnicode_JoinArray` only asks
`PyUnicode_Check(separator)`, :10095-10100), so the separator is never `NULL` nor a non-`str`.
Allocation failure of `PyUnicode_New` is not modelled (as in `ObjectJoin`).
-/

namespace PyLean.UnicodeObj.Jrs

open PyLean PyLean.UnicodeObj

/-- `unicode_join(self, iterable)`, :12267-12272. -/
def unicodeJoin (self : Str) (seq : JSeq) : Py JOut :=
  pyUnicodeJoin (.str self) seq                                         -- :12271

/-- What a caller of `join` can see of a result: `none` for the item itself (`Py_NewRef(items[0])`,
an object identity), else the characters and the kind they are stored in. The `memcpy` flag of
`JOut.fresh` only says how the bytes moved. -/
def joinView : JOut → Option (Str × Kind)
  | .itself => none
  | .fresh t k _ => some (t, k)

/-! ## The documented reading -/

/-- The items of an iterator's steps before its first exception, and that exception (`none`: the
steps end without one). -/
def stepsSplit : List (Py JItem) → List JItem × Option PyExc
  | [] => ([], none)
  | .error e :: _ => ([], some e)
  | .ok x :: t => (x :: (stepsSplit t).1, (stepsSplit t).2)

/-- What iterating `iterable` gives, read from the iterator protocol (`next` signals the end by
raising `StopIteration`, Doc/library/stdtypes.rst "Iterator Types", and an `except` clause
matches subclasses) and `PySequence_Fast`'s documented message: a list or tuple gives its items;
an iterator its items until the first exception, where a `StopIteration` (or subclass) is the end
and any other is raised; `__iter__` raising a `TypeError` (or subclass) is "can only join an
iterable", any other exception is kept, and so is an exception raised by the list building before
the first `next`. -/
def seqDoc : JSeq → Py (List JItem)
  | .array items => .ok items
  | .iter steps =>
    match stepsSplit steps with
    | (items, none) => .ok items
    | (items, some e) => if excIsA e "StopIteration" then .ok items else .error e
  | .getIterFails e =>
    if excIsA e "TypeError" then .error (.typeError "can only join an iterable") else .error e
  | .extendFails e => .error e

/-- The longest prefix of strings, and the type name of the first item that is not a `str`. -/
def splitBad : List JItem → List JItem × Option String
  | [] => ([], none)
  | .other tp :: _ => ([], some tp)
  | x :: t => (x :: (splitBad t).1, (splitBad t).2)

/-- `sep.join(items)` as `str.join` documents it: "a string which is the concatenation of the
strings in iterable", "a TypeError will be raised if there are any non-string values", "the
separator between elements is the string providing this method"; the result is stored in the
canonical kind (`_PyUnicode_CheckConsistency`). One exact `str` comes back itself. An
`OverflowError` replaces the result when the length of the strings before the first non-string,
with the separators between them, exceeds `PY_SSIZE_T_MAX`; otherwise a non-string raises a
`TypeError` naming its index. -/
def joinDoc (sep : Str) (items : List JItem) : Py (Option (Str × Kind)) :=
  match items with
  | [.exact _] => .ok none
  | _ =>
    if (joinSize sep.length 0 (splitBad items).1 : Int) > ssizeMax then
      .error (.overflowError "join() result is too long for a Python string")
    else match (splitBad items).2 with
      | some tp => .error (.typeError
          s!"sequence item {(splitBad items).1.length}: expected str instance, {tpName80 tp} found")
      | none =>
        let t := sep.intercalate (items.map JItem.text)
        .ok (some (t, canonicalKind t))

/-! ## Lemmas -/

theorem splitBad_eq : ∀ items : List JItem,
    (∀ x ∈ (splitBad items).1, x.isStr = true) ∧
    (match (splitBad items).2 with
      | none => items = (splitBad items).1
      | some tp => ∃ post, items = (splitBad items).1 ++ .other tp :: post) := by
  intro items
  induction items with
  | nil => simp [splitBad]
  | cons x t ih =>
    cases x with
    | other tp => exact ⟨by simp [splitBad], ⟨t, by simp [splitBad]⟩⟩
    | exact s =>
      refine ⟨?_, ?_⟩
      · intro y hy
        simp only [splitBad, List.mem_cons] at hy
        rcases hy with rfl | hy
        · rfl
        · exact ih.1 y hy
      · have h2 := ih.2
        simp only [splitBad]
        split at h2
        · next h => exact congrArg _ h2
        · next tp h =>
          obtain ⟨post, hp⟩ := h2
          exact ⟨post, by rw [List.cons_append, ← hp]⟩
    | sub s =>
      refine ⟨?_, ?_⟩
      · intro y hy
        simp only [splitBad, List.mem_cons] at hy
        rcases hy with rfl | hy
        · rfl
        · exact ih.1 y hy
      · have h2 := ih.2
        simp only [splitBad]
        split at h2
        · next h => exact congrArg _ h2
        · next tp h =>
          obtain ⟨post, hp⟩ := h2
          exact ⟨post, by rw [List.cons_append, ← hp]⟩

/-- The pre-pass overflows on a prefix of strings that is already too long, whatever follows. -/
theorem prepass_over_app (seplen : Nat) (rest : List JItem) : ∀ (pre : List JItem) (i : Nat) (p : JPass),
    (∀ x ∈ pre, x.isStr = true) → (p.sz : Int) ≤ ssizeMax →
    (p.sz + joinSize seplen i pre : Int) > ssizeMax →
    joinPrepass seplen i (pre ++ rest) p =
      .error (.overflowError "join() result is too long for a Python string") := by
  intro pre
  induction pre with
  | nil =>
    intro i p _ hp hf
    simp only [joinSize] at hf
    omega
  | cons x t ih =>
    intro i p hs hp hf
    simp only [joinSize] at hf
    rw [List.cons_append, prepass_step _ _ _ _ _ (hs x List.mem_cons_self)]
    by_cases hc : ((x.text.length + (if i != 0 then seplen else 0) : Nat) : Int) > ssizeMax - p.sz
    · rw [if_pos hc]
    · rw [if_neg hc]
      exact ih (i + 1) (jstep seplen i x.text p) (fun y hy => hs y (List.mem_cons_of_mem _ hy))
        (by simp only [jstep]; omega) (by simp only [jstep]; omega)

theorem seqDoc_eq : ∀ seq : JSeq, sequenceFast seq = seqDoc seq := by
  intro seq
  cases seq with
  | array items => rfl
  | getIterFails e => rfl
  | extendFails e => rfl
  | iter steps =>
    simp only [sequenceFast, seqDoc]
    induction steps with
    | nil => rfl
    | cons r t ih =>
      cases r with
      | error e =>
        simp only [iterList, stepsSplit]
      | ok x =>
        simp only [iterList, stepsSplit]
        revert ih
        rcases stepsSplit t with ⟨items, _ | e⟩
        · intro ih
          simp only [bind, Except.bind, ih]
          rfl
        · intro ih
          by_cases h : excIsA e "StopIteration" = true
          · simp only [h, if_true] at ih ⊢
            simp only [bind, Except.bind, ih]
            rfl
          · simp only [h] at ih ⊢
            simp only [bind, Except.bind, ih]
            rfl

/-- The array part, for every separator `str` and every list. -/
theorem joinArray_doc (sep : Str) (items : List JItem) :
    (joinArray (.str sep) items).map joinView = joinDoc sep items := by
  obtain ⟨hstr, hshape⟩ := splitBad_eq items
  have h0 : (0 : Int) ≤ ssizeMax := ssize_nonneg
  -- the shape of the list, by its length
  match items, hstr, hshape with
  | [], _, _ =>
    simp [joinArray, joinDoc, splitBad, joinSize, joinView, Except.map]
    rfl
  | [.exact s], _, _ => rfl
  | [.sub s], _, _ =>
    by_cases hb : (s.length : Int) > ssizeMax
    · have : joinPrepass 0 0 [.sub s] { sz := 0, maxchar := 0, useMemcpy := true, last := none } =
          .error (.overflowError "join() result is too long for a Python string") := by
        simp only [joinPrepass]
        rw [if_pos (by simp at hb ⊢; omega)]
      rw [join_sub, this]
      simp [joinDoc, splitBad, joinSize, JItem.text, hb, Except.map]
    · obtain ⟨q, h1, h2⟩ := prepass_ok 0 [.sub s] 0
        { sz := 0, maxchar := 0, useMemcpy := true, last := none } (by simp [JItem.isStr]) (by
          simp [joinSize, JItem.text]; omega)
      rw [join_sub, h1]
      simp only [h2, joinCap, JItem.text]
      have e : max 0 (max (strMaxValue s) 0) = max 0 (strMaxValue s) := by omega
      rw [e, join_one_kind]
      simp [joinDoc, splitBad, joinSize, JItem.text, hb, joinCopy, joinView, Except.map]
  | [.other tp], _, _ =>
    rw [join_other]
    simp [joinDoc, splitBad, joinSize, joinPrepass, h0, Except.map]
  | x :: y :: r, hstr, hshape =>
    have hne : ¬ ∃ s, x :: y :: r = [JItem.exact s] := by simp
    have hdoc : joinDoc sep (x :: y :: r) =
        (if (joinSize sep.length 0 (splitBad (x :: y :: r)).1 : Int) > ssizeMax then
          .error (.overflowError "join() result is too long for a Python string")
        else match (splitBad (x :: y :: r)).2 with
          | some tp => .error (.typeError
              s!"sequence item {(splitBad (x :: y :: r)).1.length}: expected str instance, {tpName80 tp} found")
          | none =>
            let t := sep.intercalate ((x :: y :: r).map JItem.text)
            .ok (some (t, canonicalKind t))) := by cases x <;> rfl
    rw [hdoc, join_many]
    simp only
    generalize hpre : (splitBad (x :: y :: r)).1 = pre at hstr hshape
    generalize hbad : (splitBad (x :: y :: r)).2 = bad at hshape
    by_cases hov : (joinSize sep.length 0 pre : Int) > ssizeMax
    · rw [if_pos hov]
      have key : ∀ rest, x :: y :: r = pre ++ rest →
          joinPrepass sep.length 0 (x :: y :: r)
            { sz := 0, maxchar := strMaxValue sep, useMemcpy := true,
              last := some (canonicalKind sep).width } =
            .error (.overflowError "join() result is too long for a Python string") := by
        intro rest he
        rw [he]
        exact prepass_over_app sep.length rest pre 0 _ hstr (by simpa using h0) (by simpa using hov)
      cases bad with
      | none => simp only at hshape; rw [key [] (by simpa using hshape)]; rfl
      | some tp =>
        obtain ⟨post, hp⟩ := hshape
        rw [key _ hp]; rfl
    · rw [if_neg hov]
      cases bad with
      | none =>
        simp only at hshape
        rw [← hshape] at hstr
        obtain ⟨q, h1, h2⟩ := prepass_ok sep.length (x :: y :: r) 0
          { sz := 0, maxchar := strMaxValue sep, useMemcpy := true,
            last := some (canonicalKind sep).width } hstr (by rw [← hshape] at hov; simpa using hov)
        simp only [h1, h2]
        rw [copy_all rfl, join_kind sep x (y :: r) (by simp)]
        rfl
      | some tp =>
        obtain ⟨post, hp⟩ := hshape
        have := prepass_item sep.length tp post pre 0
          { sz := 0, maxchar := strMaxValue sep, useMemcpy := true,
            last := some (canonicalKind sep).width } hstr (by simpa using hov)
        rw [hp, this]
        simp
        rfl

/-! ## The theorem -/

/-- `str.join` (`unicode_join`, :12267-12272, through `PyUnicode_Join` and `_PyUnicode_JoinArray`),
for every `str` `self` and every iterable: the outcome of iterating it (`seqDoc`: the items up to
a `StopIteration` (or subclass) from `next`, else the first other exception `next` raises,
"can only join an iterable" for a `TypeError` (or subclass) from `__iter__`, any other exception
from `__iter__`, an exception of the list building), then `joinDoc`: one exact `str` is returned itself (identity);
otherwise an `OverflowError` when the strings before the first non-string with their separators
are longer than `PY_SSIZE_T_MAX`, else a `TypeError` naming the first non-string's index and
`%.80s` of its type name, else the items with `self` between them, stored in their canonical kind
(one item of a subclass ignores the separator's width; no item gives `''`).

No hypothesis. Wrong functions this rejects (each checked on 3.15.2 by the `jrs_join` difftest):
always building a new string (`''.join(['abc'])` is the item), returning a one-item subclass
instance itself (`type(''.join([S('a')])) is str`), counting the separator in the kind of a one-item
result (`'€'.join([S('a')])` is ASCII), numbering the bad item from 1 (`'-'.join(['a', 1])` says
`item 1`), replacing a `TypeError` raised by `next` (it propagates as raised), propagating a
`StopIteration` raised by a class's `__next__` (`'-'.join(It(['a', StopIteration(), 'b']))` is
`'a'`), and keeping a `TypeError` subclass raised by `__iter__` (it becomes "can only join an
iterable"). -/
def UnicodeJoinExact : Prop :=
  ∀ (self : Str) (seq : JSeq),
    (unicodeJoin self seq).map joinView = (seqDoc seq).bind (joinDoc self)

theorem unicodeJoinExact_proven : UnicodeJoinExact := by
  intro self seq
  simp only [unicodeJoin, pyUnicodeJoin, seqDoc_eq]
  cases seqDoc seq with
  | error e => rfl
  | ok items =>
    show (joinArray (.str self) items).map joinView = joinDoc self items
    exact joinArray_doc self items

end PyLean.UnicodeObj.Jrs
