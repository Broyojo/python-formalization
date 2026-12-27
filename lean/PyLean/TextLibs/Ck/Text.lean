import PyLean.TextLibs.Ck.Rx

/-! `_is_legal_key`, `_has_control_character`, `_quote` and `_unquote` on texts, with the regular expressions as they stand. -/

namespace PyLean.TextLibs.Ck

open PyLean PyLean.JsonMod Rx

/-- `re.compile('[' + re.escape(_LegalChars) + ']+').fullmatch(t)`: is there a match? -/
def legalRx : Rx := .seq (.cls legalCh) (.star (.cls legalCh))
def isLegalKey (t : PStr) : Bool := (first legalRx t {} fun u c => if u = [] then some (c, u) else none).isSome

/-- `_control_character_re.search(t)`: is there a match at some place? -/
def ctlSearch : PStr → Bool
  | [] => false
  | a :: t => (first (.cls isCtl) (a :: t) {} done).isSome || ctlSearch t

/-- `_UnescapedChars` -/
def unescCh (c : Nat) : Bool := legalCh c || (cs " ()/<=>?@[]{}").contains c

/-- `c` in `_Translator`; the default of `str.translate` is the character itself. -/
def transCh (c : Nat) : PStr :=
  if c = 34 then [92, 34] else if c = 92 then [92, 92]
  else if c < 256 ∧ unescCh c = false then [92, 48 + c / 64, 48 + c / 8 % 8, 48 + c % 8] else [c]

/-- `_quote(t)` -/
def quoteT (t : PStr) : PStr := if isLegalKey t then t else [34] ++ t.flatMap transCh ++ [34]

/-- `\\(?:([0-3][0-7][0-7])|(.))`; its group 1 is `key` here, and its group 2 `val`. -/
def escRx : Rx := .seq (one 92) (.alt
  (.grpKey (.seq (.cls fun c => 48 ≤ c ∧ c ≤ 51) (.seq (.cls fun c => 48 ≤ c ∧ c ≤ 55) (.cls fun c => 48 ≤ c ∧ c ≤ 55)))) (.grpVal (.cls (· != 10))))

/-- `_unquote_replace(m)`: `chr(int(m[1], 8))` or `m[2]`. -/
def unqReplaceT (c : Caps) : PStr :=
  match c.key with
  | some o => [o.foldl (fun n d => 8 * n + (d - 48)) 0]
  | none => c.val.getD []

/-- `_unquote_sub(_unquote_replace, t)`: every match from the left, and the characters between them. `n` is the length of the text. -/
def subT : Nat → PStr → PStr
  | 0, t => t
  | _, [] => []
  | n + 1, a :: t =>
    match first escRx (a :: t) {} done with
    | some (c, u) => unqReplaceT c ++ subT n u
    | none => a :: subT n t

/-- `_unquote(t)` -/
def unquoteT (t : PStr) : PStr :=
  if t.length < 2 then t else if t.head? ≠ some 34 ∨ t.getLast? ≠ some 34 then t
  else let u := (t.drop 1).dropLast; subT u.length u

end PyLean.TextLibs.Ck
