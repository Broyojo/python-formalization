import PyLean.TextLibs.StringModLines

/-!
`string.Template` with the default class attributes, against the documented placeholder syntax
(Doc/library/string.rst, "Template strings"): `$$` is an escape and is replaced with a single
`$`; `$identifier` names a placeholder, the identifier being any case-insensitive ASCII
alphanumeric string (including underscores) that starts with an underscore or ASCII letter, and
the first non-identifier character after the `$` ends it; `${identifier}` is equivalent; any other
appearance of `$` is invalid (`ValueError`, with its line and column).
-/

namespace PyLean.TextLibs.StringMod

open PyLean

/-- A piece of a template read with the documented syntax. -/
inductive Piece where
  /-- A character outside any placeholder. -/
  | ch (c : Nat)
  /-- `$$`. -/
  | esc
  /-- `$identifier` or `${identifier}`: the identifier and the placeholder's text. -/
  | ident (w : Str) (text : Str)
  /-- Any other `$`, at position `pos`. -/
  | bad (pos : Nat)
  deriving Repr, DecidableEq

def Piece.isBad : Piece → Bool
  | .bad _ => true
  | _ => false

/-- The identifier of a placeholder, if the piece is one. -/
def Piece.ident? : Piece → Option Str
  | .ident w _ => some w
  | _ => none

/-- A template read left to right with the documented syntax (`pos`: where `r` starts). -/
def piecesD (pos : Nat) : List Nat → List Piece
  | [] => []
  | c :: t =>
    if c ≠ 36 then .ch c :: piecesD (pos + 1) t
    else
      match t with
      | [] => [.bad pos]
      | d :: u =>
        if d = 36 then .esc :: piecesD (pos + 2) u
        else if isIdStart d then
          .ident (d :: u.takeWhile isIdCont) (36 :: d :: u.takeWhile isIdCont) ::
            piecesD (pos + 2 + (u.takeWhile isIdCont).length) (u.dropWhile isIdCont)
        else if d = 123 ∧ (bracedId u).isSome then
          .ident (u.takeWhile isIdCont) ([36, 123] ++ u.takeWhile isIdCont ++ [125]) ::
            piecesD (pos + 3 + (u.takeWhile isIdCont).length) (u.dropWhile isIdCont).tail
        else .bad pos :: piecesD (pos + 1) (d :: u)
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := dropWhile_len_le isIdCont u; omega)
    | (have := dropWhile_len_le isIdCont u; have := List.length_tail (l := u.dropWhile isIdCont); omega)

/-- The concatenation of `f` over the pieces, in order; the first exception wins. -/
def joinM (f : Piece → Py Str) : List Piece → Py Str
  | [] => .ok []
  | x :: xs => do
    let a ← f x
    let b ← joinM f xs
    .ok (a ++ b)

/-- What `substitute` makes of a piece: `val w` is `str(mapping[w])`. -/
def renderSub (val : Str → Py Str) (s : Str) : Piece → Py Str
  | .ch c => .ok [c]
  | .esc => .ok [36]
  | .ident w _ => val w
  | .bad pos => .error (invalidMsg (lineColSpec (s.take (pos + 1))))

/-- What `safe_substitute` makes of a piece: a `KeyError` keeps the placeholder's text. -/
def renderSafe (val : Str → Py Str) : Piece → Py Str
  | .ch c => .ok [c]
  | .esc => .ok [36]
  | .ident w text =>
    match val w with
    | .error (.keyError _) => .ok text
    | r => r
  | .bad _ => .ok [36]

/-! ## The scanner against the pieces -/

theorem bracedId_some {u : List Nat} (h : (bracedId u).isSome = true) :
    (u.takeWhile isIdCont).head?.map isIdStart = some true ∧ (u.dropWhile isIdCont).head? = some 125 := by
  unfold bracedId at h
  split at h
  · assumption
  · simp at h

theorem bracedId_ne {u : List Nat} (h : (bracedId u).isSome = true) : u.takeWhile isIdCont ≠ [] := by
  have := (bracedId_some h).1
  intro e; rw [e] at this; simp at this


end PyLean.TextLibs.StringMod
