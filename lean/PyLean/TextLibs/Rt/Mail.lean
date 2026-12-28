import PyLean.TextLibs.Em.Quo
import PyLean.TextLibs.Em.UtilTape
import PyLean.TextLibs.Em.DateRun

/-!
`email.utils.decode_rfc2231` (Lib/email/utils.py:372-377) and `email.quoprimime._max_append` (Lib/email/quoprimime.py:107-115) on actual texts.
A list that changes is `it k`: the items `k` of the state.
-/

namespace PyLean.TextLibs.Rt.Mail

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise lift bind_run pure_run)

/-- Texts, integers and lists of the state; a list has `[-1]`, `[-1] =` and `append`. -/
def mW : XWorld St V := { ut emR0 with
  op := fun o l => match o, l with
    | .item, [.it k, .int (-1)] => do match (← cell k).getLast? with
      | some v => pure v
      | none => raise (.py (.indexError "list index out of range"))
    | _, _ => (ut emR0).op o l
  prim := fun name l => match name, l with
    | "+=", [.str a, .str b] => pure (.str (a ++ b))
    | "setitem", [.it k, .int (-1), v] => do match ← cell k with
      | [] => raise (.py (.indexError "list assignment index out of range"))
      | l => putCell k (l.dropLast ++ [v])
    | _, _ => (ut emR0).prim name l
  getattr := fun o k => match o, k with
    | .it k, "append" => pure (.bound (.it k) "append")
    | _, _ => emR0.getattr o k
  call := fun f l => match f, l with
    | .bound (.it k) "append", [v] => do putCell k ((← cell k) ++ [v])
    | _, _ => emBuiltin f l }

/-! ### decode_rfc2231 -/

/-- `f(t)` for a text: with fewer than two `'` it is the tuple `(None, None, t)`. Else it is a list of three texts: what is before the first `'`, between
the first and the second, and all the rest, in which there may be more of them. Nothing changes. -/
def Decode2231Law (f : V → JM St V V) : Prop := ∀ (t : PStr) (s : St),
  (t.count 39 < 2 ∧ f (.str t) s = (.ok (.tup (.chain [.none, .none, .str t])), s)) ∨
  ∃ charset language rest, 39 ∉ charset ∧ 39 ∉ language ∧ t = charset ++ [39] ++ language ++ [39] ++ rest ∧
    f (.str t) s = (.ok (.list (.chain [.str charset, .str language, .str rest])), s)
def Decode2231Real : Prop := Decode2231Law (dec2231P mW)

theorem splitN_one (t : PStr) : (39 ∉ t ∧ splitN 39 1 t = [t]) ∨ ∃ a b, 39 ∉ a ∧ t = a ++ [39] ++ b ∧ splitN 39 1 t = [a, b] := by
  induction t with
  | nil => exact .inl ⟨by simp, rfl⟩
  | cons x t ih =>
    by_cases hx : x = 39
    · subst hx
      refine .inr ⟨[], t, by simp, rfl, ?_⟩
      cases t <;> simp [splitN]
    · rcases ih with ⟨h, e⟩ | ⟨a, b, h, ht, e⟩
      · exact .inl ⟨by simp [h, Ne.symm hx], by simp [splitN, hx, e]⟩
      · exact .inr ⟨x :: a, b, by simp [h, Ne.symm hx], by simp [ht], by simp [splitN, hx, e]⟩

theorem splitN_two (t : PStr) : (t.count 39 < 2 ∧ (splitN 39 2 t).length ≤ 2) ∨
    ∃ a b c, 39 ∉ a ∧ 39 ∉ b ∧ t = a ++ [39] ++ b ++ [39] ++ c ∧ splitN 39 2 t = [a, b, c] := by
  induction t with
  | nil => exact .inl ⟨by simp, by simp [splitN]⟩
  | cons x t ih =>
    by_cases hx : x = 39
    · subst hx
      rcases splitN_one t with ⟨h, e⟩ | ⟨a, b, h, ht, e⟩
      · exact .inl ⟨by simp [List.count_eq_zero.mpr h], by simp [splitN, e]⟩
      · exact .inr ⟨[], a, b, by simp, h, by simp [ht], by simp [splitN, e]⟩
    · rcases ih with ⟨h, e⟩ | ⟨a, b, c, h, h', ht, e⟩
      · refine .inl ⟨by simpa [List.count_cons, hx] using h, ?_⟩
        simp only [splitN, hx, if_false]
        cases h2 : splitN 39 2 t with
        | nil => simp
        | cons l r => rw [h2] at e; simpa using e
      · exact .inr ⟨x :: a, b, c, by simp [h, Ne.symm hx], h', by simp [ht], by simp [splitN, hx, e]⟩

theorem chain_items (l : List V) : (V.chain l).items = l := by induction l with | nil => rfl | cons a l ih => simp [V.chain, V.items, ih]

theorem decode_eq (t : PStr) (s : St) : dec2231P mW (.str t) s =
    if (splitN 39 2 t).length ≤ 2 then (.ok (.tup (.chain [.none, .none, .str t])), s) else (.ok (strV (splitN 39 2 t)), s) := by
  have h : dec2231P mW (.str t) s = (do
      if decide (((V.chain ((splitN 39 2 t).map .str)).items.length : Int) ≤ 2) = true then pure (V.tup (.chain [.none, .none, .str t]))
      else pure (strV (splitN 39 2 t)) : JM St V V) s := rfl
  rw [h, chain_items, List.length_map]
  by_cases h2 : (splitN 39 2 t).length ≤ 2
  · rw [if_pos (by simp; omega), if_pos h2]; rfl
  · rw [if_neg (by simp; omega), if_neg h2]; rfl

theorem decode2231Real_proven : Decode2231Real := fun t s => by
  rcases splitN_two t with ⟨h, e⟩ | ⟨a, b, c, h, h', ht, e⟩
  · exact .inl ⟨h, by rw [decode_eq, if_pos e]⟩
  · exact .inr ⟨a, b, c, h, h', ht, by rw [decode_eq, e]; rfl⟩

/-! ### _max_append -/

/-- The lines `old` with the piece `t` put to them: at the end of the last line, after `extra`, if there is a line and it and `t` have together at most
`most` characters, those of `extra` not counted; else as a new line, without the white space at its beginning. -/
def Appended (most : Int) (extra t : PStr) (old new : List PStr) : Prop :=
  (∃ before last, old = before ++ [last] ∧ (last.length + t.length : Int) ≤ most ∧ new = before ++ [last ++ extra ++ t]) ∨
  ((∀ before last, old = before ++ [last] → most < last.length + t.length) ∧
    ∃ space line, t = space ++ line ∧ (∀ c ∈ space, UnicodeObj.isSpace c = true) ∧ (∀ c r, line = c :: r → UnicodeObj.isSpace c = false) ∧ new = old ++ [line])

/-- `f(L, s, maxlen, extra)` gives None, and the lines of the list `L` are those of before with the piece `s` put to them; nothing else changes. A number
for `s` stands for its character. -/
def MaxAppendLaw (f : V × V × V × V → JM St V V) : Prop := ∀ (k : Nat) (old : List PStr) (most : Int) (extra : PStr) (s : St), Cell k (texts old) s →
  (∀ t : PStr, ∃ new, Appended most extra t old new ∧ f (.it k, .str t, .int most, .str extra) s = (.ok .none, { s with its := s.its.set k (texts new) })) ∧
  ∀ c : Nat, c < 1114112 → ∃ new, Appended most extra [c] old new ∧ f (.it k, .int c, .int most, .str extra) s = (.ok .none, { s with its := s.its.set k (texts new) })
def MaxAppendReal : Prop := MaxAppendLaw (maxAppendP mW)

theorem strip_parts (t : PStr) : ∃ space line, t = space ++ line ∧ (∀ c ∈ space, UnicodeObj.isSpace c = true) ∧ (∀ c r, line = c :: r → UnicodeObj.isSpace c = false) ∧ Email.lstrip t = line := by
  refine ⟨t.takeWhile UnicodeObj.isSpace, t.dropWhile UnicodeObj.isSpace, List.takeWhile_append_dropWhile.symm, fun c h => ?_, fun c r h => ?_, rfl⟩
  · induction t with
    | nil => simp at h
    | cons a t ih =>
      rw [List.takeWhile_cons] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · assumption
        · exact ih h
      · simp at h
  · have := List.head?_dropWhile_not UnicodeObj.isSpace t
    rw [h] at this; simpa using this

theorem append_new {k : Nat} {old : List PStr} {s : St} (h : Cell k (texts old) s) (t : PStr) :
    appendStripped mW (.it k) (.str t) s = (.ok .none, { s with its := s.its.set k (texts (old ++ [Email.lstrip t])) }) := by
  have e : appendStripped mW (.it k) (.str t) s = (.ok .none, { s with its := s.its.set k (s.its.getD k [] ++ [.str (Email.lstrip t)]) }) := rfl
  rw [e, h.get]; simp [texts]

theorem maxAppend_text {k : Nat} {old : List PStr} {s : St} (h : Cell k (texts old) s) (most : Int) (extra t : PStr) :
    ∃ new, Appended most extra t old new ∧ maxAppendP mW (.it k, .str t, .int most, .str extra) s = (.ok .none, { s with its := s.its.set k (texts new) }) := by
  obtain ⟨sp, ln, h1, h2, h3, h4⟩ := strip_parts t
  rcases List.eq_nil_or_concat old with rfl | ⟨before, last, rfl⟩
  · refine ⟨[] ++ [ln], .inr ⟨fun b l e => by simp at e, sp, ln, h1, h2, h3, rfl⟩, ?_⟩
    have e : maxAppendP mW (.it k, .str t, .int most, .str extra) s =
      (if decide (s.its.getD k [] ≠ []) = true then maxAppendP mW (.it k, .str t, .int most, .str extra) s else appendStripped mW (.it k) (.str t) s) := by
      rw [h.get]
      show (do if ← mW.truth (.it k) then _ else _ : JM St V V) s = _
      rw [bind_run, show mW.truth (.it k) s = (.ok (decide (s.its.getD k [] ≠ [])), s) from rfl, h.get]; rfl
    rw [e, h.get, if_neg (by simp [texts]), append_new h, h4]
  · have hc : s.its.getD k [] = texts before ++ [.str last] := by rw [h.get]; simp [texts]
    have ht : mW.truth (.it k) s = (.ok true, s) := by
      rw [show mW.truth (.it k) s = (.ok (decide (s.its.getD k [] ≠ [])), s) from rfl, hc]; simp
    have hl : mW.op .item [.it k, .int (-1)] s = (.ok (.str last), s) := by
      show (do match (← cell k).getLast? with | some v => pure v | none => raise (.py (.indexError "list index out of range")) : JM St V V) s = _
      rw [bind_run, show cell k s = (.ok (s.its.getD k []), s) from rfl, hc]; simp; rfl
    have hs (v : V) : mW.prim "setitem" [.it k, .int (-1), v] s = (.ok .none, { s with its := s.its.set k (texts before ++ [v]) }) := by
      show (do match ← cell k with | [] => raise (.py (.indexError "list assignment index out of range")) | l => putCell k (l.dropLast ++ [v]) : JM St V V) s = _
      rw [bind_run, show cell k s = (.ok (s.its.getD k []), s) from rfl, hc]
      cases hb : texts before with
      | nil => rfl
      | cons a b =>
        have e := List.dropLast_concat (l₁ := a :: b) (b := V.str last)
        show (Except.ok V.none, { s with its := s.its.set k ((a :: b ++ [V.str last]).dropLast ++ [v]) }) = _
        rw [e]
    have e : maxAppendP mW (.it k, .str t, .int most, .str extra) s =
        (if (last.length + t.length : Int) ≤ most then (.ok .none, { s with its := s.its.set k (texts before ++ [.str (last ++ (extra ++ t))]) })
          else appendStripped mW (.it k) (.str t) s) := by
      show (do if ← mW.truth (.it k) then _ else _ : JM St V V) s = _
      rw [bind_run, ht]
      show (do let last ← mW.op .item [.it k, .int (-1)]; _ : JM St V V) s = _
      rw [bind_run, hl]
      show (do if decide ((last.length + t.length : Int) ≤ most) = true then _ else _ : JM St V V) s = _
      by_cases hf : (last.length + t.length : Int) ≤ most
      · rw [if_pos (by simpa using hf), if_pos hf, bind_run, show mW.op .item [.it k, mW.int (-1)] s = _ from hl]
        show (do let _ ← mW.prim "setitem" [.it k, mW.int (-1), .str (last ++ (extra ++ t))]; pure V.none : JM St V V) s = _
        rw [bind_run, show mW.prim "setitem" [.it k, mW.int (-1), .str (last ++ (extra ++ t))] s = _ from hs _]; rfl
      · rw [if_neg (by simpa using hf), if_neg hf]
    rw [e]
    by_cases hf : (last.length + t.length : Int) ≤ most
    · exact ⟨before ++ [last ++ extra ++ t], .inl ⟨before, last, by simp, hf, rfl⟩, by rw [if_pos hf]; simp [texts]⟩
    · refine ⟨before.concat last ++ [ln], .inr ⟨fun b l e => ?_, sp, ln, h1, h2, h3, rfl⟩, by rw [if_neg hf, append_new h, h4]⟩
      have e2 : before = b ∧ last = l := by simpa [List.append_inj_right] using e
      rw [← e2.2]; omega

theorem chr_m (n : Int) (s : St) : g mW "chr" [.int n] s = chrV n s := rfl
theorem maxAppend_chr {n : Int} {c : Nat} {s : St} (h : chrV n s = (.ok (.str [c]), s)) (L m x : V) :
    maxAppendP mW (L, .int n, m, x) s = maxAppendP mW (L, .str [c], m, x) s := by
  have e : g mW "chr" [.int n] s = (.ok (.str [c]), s) := (chr_m _ s).trans h
  have i : mW.isinst (.int n) "str" s = (.ok false, s) := rfl
  have j : mW.isinst (.str [c]) "str" s = (.ok true, s) := rfl
  unfold maxAppendP
  dsimp only
  rw [bind_run, i]
  dsimp only
  rw [if_neg (by simp), bind_run, e]
  dsimp only
  symm
  rw [bind_run, j]
  dsimp only
  rw [if_pos rfl]; rfl
theorem chr_ok (c : Nat) (hc : c < 1114112) (s : St) : chrV c s = (.ok (.str [c]), s) := chrV_ok c hc s
theorem maxAppendReal_proven : MaxAppendReal := fun k old most extra s h => by
  refine ⟨fun t => maxAppend_text h most extra t, fun c hc => ?_⟩
  obtain ⟨new, h1, h2⟩ := maxAppend_text h most extra [c]
  exact ⟨new, h1, (maxAppend_chr (chr_ok c hc s) _ _ _).trans h2⟩
end PyLean.TextLibs.Rt.Mail
