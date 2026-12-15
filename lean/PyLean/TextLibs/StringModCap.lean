import PyLean.UnicodeObj.ObjectJoinProps
import PyLean.UnicodeObj.MethCase
import PyLean.TextLibs.StringModTpl

/-!
`string.capwords`, `Lib/string/__init__.py:37-48`:
`(sep or ' ').join(map(str.capitalize, s.split(sep)))`.

Scope: `sep` is `None` or a `str` (documented). `s` is a `str` (whose `split` is the reviewed
`StrSearch.strSplit`) or any object, whose `split(sep)` is a fallible callback returning the
items (a `str`, or anything else by type name). `str.capitalize` is the reviewed
`unicodeCapitalize` (`CaseDocSpec`); the unbound method refuses a non-`str` item with its
descriptor `TypeError`. `join` is the reviewed `_PyUnicode_JoinArray` (`joinArray`), reached
through `PyUnicode_Join` after `list(map(...))` has called `capitalize` on every item in order.
-/

namespace PyLean.TextLibs.StringMod

open PyLean

/-- An item that `s.split(sep)` returns. -/
inductive CItem where
  | str (s : Str)
  | other (tp : String)
  deriving Repr, DecidableEq

/-- The first argument of `capwords`. -/
inductive CapS where
  | str (s : Str)
  | obj (split : Option Str → Py (List CItem))

/-- `str.capitalize(item)`, the unbound method. -/
def capItem : CItem → Py Str
  | .str s => UnicodeObj.unicodeCapitalize s
  | .other tp =>
    .error (.typeError s!"descriptor 'capitalize' for 'str' objects doesn't apply to a '{tp}' object")

/-- The text of what `_PyUnicode_JoinArray` returns: the one item itself, or the new string. -/
def joutText (items : List Str) : UnicodeObj.JOut → Str
  | .itself => items.headD []
  | .fresh t _ _ => t

/-- `capwords(s, sep)`, `Lib/string/__init__.py:48`. -/
def capwords (s : CapS) (sep : Option Str) : Py Str := do
  let j : Str := match sep with
    | some (c :: cs) => c :: cs
    | _ => [32]
  let ws ← match s with
    | .str x => (fun l => l.map CItem.str) <$> StrSearch.strSplit x sep (-1)
    | .obj split => split sep
  let caps ← ws.mapM capItem
  let out ← UnicodeObj.joinArray (.str j) (caps.map .exact)
  .ok (joutText caps out)

/-- `capwords(s, sep)` for every `str` `s` and every `sep` (None or a `str`): `''` as `sep` raises
`ValueError('empty separator')`; otherwise the words are `s.split(sep)` (the reviewed `str.split`:
for None the runs of non-whitespace), each is `str.capitalize`d in order (the reviewed
`str.capitalize`: first character titlecased, the rest lowercased in context; its only failure
is the `OverflowError` above `PY_SSIZE_T_MAX // 12` characters), and the result is the words
joined by `sep`, or by one space when `sep` is None: `sep.join` of two or more words raises
`OverflowError('join() result is too long for a Python string')` exactly when the joined length
passes `PY_SSIZE_T_MAX`. For any other object, `s.split(sep)` is called (its exception
propagates), each item is capitalized in order (a non-`str` item raises the descriptor
`TypeError`), then joined the same way. -/
def CapwordsSpec : Prop :=
  ∀ (s : CapS) (sep : Option Str),
    let j : Str := match sep with
      | some (c :: cs) => c :: cs
      | _ => [32]
    let finish (caps : List Str) : Py Str :=
      if 2 ≤ caps.length ∧
          (UnicodeObj.joinSize j.length 0 (caps.map UnicodeObj.JItem.exact) : Int) > ssizeMax then
        .error (.overflowError "join() result is too long for a Python string")
      else .ok (j.intercalate caps)
    capwords s sep =
      match s with
      | .str x =>
        if sep = some [] then .error (.valueError "empty separator")
        else do
          let ws ← StrSearch.strSplit x sep (-1)
          let caps ← ws.mapM UnicodeObj.unicodeCapitalize
          finish caps
      | .obj split => do
        let ws ← split sep
        let caps ← ws.mapM capItem
        finish caps

theorem mapM_capItem_str (ws : List Str) :
    (ws.map CItem.str).mapM capItem = ws.mapM UnicodeObj.unicodeCapitalize := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [List.mapM_cons, capItem, ih]

theorem join_text (j : Str) (caps : List Str) :
    ((UnicodeObj.joinArray (.str j) (caps.map .exact)) >>= fun out => (.ok (joutText caps out) : Py Str)) =
      if 2 ≤ caps.length ∧
          (UnicodeObj.joinSize j.length 0 (caps.map UnicodeObj.JItem.exact) : Int) > ssizeMax then
        .error (.overflowError "join() result is too long for a Python string")
      else .ok (j.intercalate caps) := by
  match caps with
  | [] => rfl
  | [c] =>
    show (UnicodeObj.joinArray (.str j) [.exact c] >>= fun out => (.ok (joutText [c] out) : Py Str)) = _
    rw [(UnicodeObj.joinSpec_proven).1]
    have : ¬ (2 ≤ [c].length) := by simp
    rw [if_neg (fun h => this h.1)]
    simp [bind, Except.bind, joutText]
  | a :: b :: t =>
    have hl : 2 ≤ (a :: b :: t).length := by simp
    have hl' : 2 ≤ ((a :: b :: t).map UnicodeObj.JItem.exact).length := by simp
    have hstr : ∀ x ∈ (a :: b :: t).map UnicodeObj.JItem.exact, x.isStr = true := by
      intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨y, _, rfl⟩ <;> rfl
    by_cases hz : (UnicodeObj.joinSize j.length 0 ((a :: b :: t).map UnicodeObj.JItem.exact) : Int) > ssizeMax
    · rw [(UnicodeObj.joinErrors_proven).2.2.2 j _ hl' hstr hz, if_pos ⟨hl, hz⟩]
      rfl
    · obtain ⟨m, hm⟩ := (UnicodeObj.joinSpec_proven).2.2.2.1 j _ hl' hstr (by omega)
      rw [hm, if_neg (fun h => hz h.2)]
      have hid : (UnicodeObj.JItem.text ∘ UnicodeObj.JItem.exact) = id := rfl
      simp [bind, Except.bind, joutText, List.map_map, hid, UnicodeObj.JItem.text]

theorem capwordsSpec_proven : CapwordsSpec := by
  intro s sep
  simp only
  cases s with
  | str x =>
    by_cases he : sep = some []
    · subst he
      simp only [↓reduceIte, capwords]
      have : StrSearch.strSplit x (some []) (-1) = .error (.valueError "empty separator") := by
        have hk : StrSearch.kindOf ([] : List Nat) = 1 := rfl
        have hk2 : 1 ≤ StrSearch.kindOf x := by
          unfold StrSearch.kindOf; split
          · omega
          · split <;> omega
        have ha : StrSearch.argSsize (-1) = .ok (-1) := by decide
        have hn : ¬ (StrSearch.kindOf x < StrSearch.kindOf [] ∨ x.length < 0) := by
          rw [hk]; omega
        simp only [StrSearch.strSplit, ha, bind, Except.bind, List.length_nil, hn, ↓reduceIte]
        rfl
      rw [this]; rfl
    · simp only [he, ↓reduceIte, capwords]
      cases hs : StrSearch.strSplit x sep (-1) with
      | error e => rfl
      | ok ws =>
        simp only [Functor.map, Except.map, bind, Except.bind, mapM_capItem_str]
        cases hc : ws.mapM UnicodeObj.unicodeCapitalize with
        | error e => rfl
        | ok caps =>
          simp only
          exact join_text _ caps
  | obj split =>
    simp only [capwords]
    cases hs : split sep with
    | error e => rfl
    | ok ws =>
      simp only [bind, Except.bind]
      cases hc : ws.mapM capItem with
      | error e => rfl
      | ok caps => exact join_text _ caps

end PyLean.TextLibs.StringMod
