import PyLean.PyIO.Text

/-!
`find_control_char` and `_PyIO_find_line_ending`, `Modules/_io/textio.c:2186-2287` (3.15.2), as loops over the characters
in memory.

A buffer is its characters `s`; the character after the last one is a NUL that can be read, and nothing after that can.
A pointer is an index. `none` as the result of a function is a read out of these bounds, or a loop that does not end; the
theorems of `NlLineProps.lean` show that neither happens.
-/

namespace PyLean.PyIO.NlC

open PyLean

/-- `PyUnicode_READ(kind, s, i)`. -/
def rd (s : List Nat) (i : Nat) : Option Nat :=
  if i < s.length then s[i]? else if i = s.length then some 0 else none

/-- `while (PyUnicode_READ(kind, s, i) > ch) i++;` from `i`: the first index whose character is not above `ch`. -/
def skipGt (s : List Nat) (ch : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, i =>
    match rd s i with
    | none => none
    | some x => if x > ch then skipGt s ch n (i + 1) else some i

/-- `memchr(s + i, ch, end - (s + i))` on characters of one byte. -/
def memchr (s : List Nat) (ch : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, i => if s[i]? = some ch then some i else memchr s ch n (i + 1)

/-- The loop of `find_control_char`, textio.c:2192-2200. -/
def findLoop (s : List Nat) (ch : Nat) : Nat → Nat → Option (Option Nat)
  | 0, _ => none
  | n + 1, i =>
    match skipGt s ch (s.length + 1) i with
    | none => none
    | some i =>
      if rd s i = some ch then some (some i)
      else if i = s.length then some none
      else findLoop s ch n (i + 1)

/-- `find_control_char(kind, s + i, end, ch)`, textio.c:2185-2201. The inner `none` is `NULL`. For one byte a character,
`memchr` gets `(char) ch`. -/
def findControlChar (kind : Nat) (s : List Nat) (i ch : Nat) : Option (Option Nat) :=
  if kind = 1 then some (memchr s (ch % 256) (s.length - i) i)
  else findLoop s ch (s.length + 1) i

/-- What `_PyIO_find_line_ending` returns, and `*consumed` after it. -/
structure Found where
  ret : Int
  consumed : Int
  deriving DecidableEq, Repr

/-- The universal loop, textio.c:2224-2245. -/
def uniLoop (s : List Nat) (consumed : Int) : Nat → Nat → Option Found
  | 0, _ => none
  | n + 1, i =>
    match skipGt s 13 (s.length + 1) i with
    | none => none
    | some i =>
      if i ≥ s.length then some ⟨-1, s.length⟩
      else
        match rd s i with
        | none => none
        | some ch =>
          let i := i + 1
          if ch = 10 then some ⟨i, consumed⟩
          else if ch = 13 then
            match rd s i with
            | none => none
            | some x => if x = 10 then some ⟨i + 1, consumed⟩ else some ⟨i, consumed⟩
          else uniLoop s consumed n i

/-- `for (i = 1; i < readnl_len; i++) if (READ(pos, i) != nl[i]) break;`, textio.c:2271-2274, over the rest of `nl`: whether it
got to the end. -/
def sameRest (s : List Nat) : List Nat → Nat → Option Bool
  | [], _ => some true
  | c :: nl, i =>
    match rd s i with
    | none => none
    | some x => if x ≠ c then some false else sameRest s nl (i + 1)

/-- `while (s < e)`, textio.c:2266-2278: the start of the first `nl` that starts before `e`, or `none` after the loop. -/
def nlLoop (kind : Nat) (s nl : List Nat) (e : Nat) : Nat → Nat → Option (Option Nat)
  | 0, _ => none
  | n + 1, i =>
    if i < e then
      match findControlChar kind s i (nl.headD 0) with
      | none => none
      | some none => some none
      | some (some pos) =>
        if pos ≥ e then some none
        else
          match sameRest s nl.tail (pos + 1) with
          | none => none
          | some true => some (some pos)
          | some false => nlLoop kind s nl e n (pos + 1)
    else some none

/-- `_PyIO_find_line_ending(translated, universal, readnl, kind, start, end, &consumed)`, textio.c:2203-2287; `consumed` is
the value of `*consumed` before the call. -/
def findLineEnding (translated universal : Bool) (nl : List Nat) (kind : Nat) (s : List Nat) (consumed : Int) :
    Option Found :=
  let len := s.length
  if translated then
    match findControlChar kind s 0 10 with
    | none => none
    | some (some pos) => some ⟨pos + 1, consumed⟩
    | some none => some ⟨-1, len⟩
  else if universal then uniLoop s consumed (len + 1) 0
  else if nl.length = 1 then
    match findControlChar kind s 0 (nl.headD 0) with
    | none => none
    | some (some pos) => some ⟨pos + 1, consumed⟩
    | some none => some ⟨-1, len⟩
  else
    -- `e = end - (readnl_len - 1)*kind; if (e < s) e = s;`
    let e : Int := (len : Int) - ((nl.length : Int) - 1)
    let e : Nat := if e < 0 then 0 else e.toNat
    match nlLoop kind s nl e (len + 1) 0 with
    | none => none
    | some (some pos) => some ⟨pos + nl.length, consumed⟩
    | some none =>
      match findControlChar kind s e (nl.headD 0) with
      | none => none
      | some none => some ⟨-1, len⟩
      | some (some pos) => some ⟨-1, pos⟩

end PyLean.PyIO.NlC
