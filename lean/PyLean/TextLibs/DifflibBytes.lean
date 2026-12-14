import PyLean.TextLibs.DifflibHtml

/-!
`diff_bytes`, `Lib/difflib.py:1294-1322`, for any `dfunc`.

An argument is a `bytes` or `bytearray` (`BArg.bytes`, whose `decode('ascii', 'surrogateescape')` maps a
byte below 128 to itself and any other byte `b` to `U+DC00 + b`), or an object with no `decode`
attribute, by its type name and its `repr`, which may raise. `a` and `b` are iterables: what `iter()`
and `next()` give (`Gen BArg`, a non-iterable being an immediate `TypeError`). `dfunc` is any callable
of the eight converted arguments that returns an iterable of lines (`Gen DLine`: what iterating it
yields, and how that ends, a call that raises included). A line is a `str` or an object with no
`encode`. Scope limits: objects whose own `decode`/`encode` is not that of `bytes`/`str`, and `dfunc` or
iterators with effects beyond their results.
-/

namespace PyLean.TextLibs.Difflib

open PyLean

inductive BArg where
  | bytes (b : List Nat)
  | other (ty : String) (repr : Py Str)

/-- A line `dfunc` yields. -/
inductive DLine where
  | str (s : Str)
  | other (ty : String)

/-- `bytes.decode('ascii', 'surrogateescape')`. -/
def decodeSE (b : List Nat) : Str := b.map fun x => if x < 128 then x else 0xDC00 + x

/-- `decode(s)`, `Lib/difflib.py:1305-1311`: the `AttributeError` of a missing `decode` becomes a
`TypeError` with `type(s).__name__` and `repr(s)`; a `repr` that raises raises instead. -/
def decodeArg : BArg → Py Str
  | .bytes b => .ok (decodeSE b)
  | .other ty r =>
    match r with
    | .error e => .error e
    | .ok rs => .error (.typeError s!"all arguments must be bytes, not {ty} ({String.ofList (rs.map Char.ofNat)})")

/-- `list(map(decode, a))`, `Lib/difflib.py:1312-1313`: each item is decoded as it is reached. -/
def decodeAll : List BArg → Py Unit → Py (List Str)
  | [], fin =>
    match fin with
    | .error e => .error e
    | .ok () => .ok []
  | x :: r, fin =>
    match decodeArg x with
    | .error e => .error e
    | .ok s =>
      match decodeAll r fin with
      | .error e => .error e
      | .ok l => .ok (s :: l)

def hexDigit (d : Nat) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

def hexN : Nat → Nat → String
  | 0, _ => ""
  | k + 1, n => hexN k (n / 16) ++ (hexDigit (n % 16)).toString

/-- How `UnicodeEncodeError.__str__` shows one character (Objects/exceptions.c). -/
def escChar (c : Nat) : String :=
  if c ≤ 0xff then "\\x" ++ hexN 2 c else if c ≤ 0xffff then "\\u" ++ hexN 4 c else "\\U" ++ hexN 8 c

def encodeErr (c start stop : Nat) : PyExc :=
  if stop - start = 1 then
    .named "UnicodeEncodeError" s!"'ascii' codec can't encode character '{escChar c}' in position {start}: ordinal not in range(128)"
  else
    .named "UnicodeEncodeError" s!"'ascii' codec can't encode characters in position {start}-{stop - 1}: ordinal not in range(128)"

def isEsc (x : Nat) : Bool := 0xDC80 ≤ x && x ≤ 0xDCFF

/-- `str.encode('ascii', 'surrogateescape')`: `unicode_encode_ucs1` (Objects/unicodeobject.c) takes each
run of characters past 127; the surrogates `U+DC80..U+DCFF` at its start become their bytes, and the first
other one raises, for the rest of the run. -/
def encodeSE (s : Str) : Nat → Py (List Nat)
  | pos =>
    match s with
    | [] => .ok []
    | c :: r =>
      if c < 128 then
        match encodeSE r (pos + 1) with
        | .error e => .error e
        | .ok l => .ok (c :: l)
      else
        let run := (c :: r).takeWhile (fun x => !(x < 128))
        match run.findIdx? (fun x => !isEsc x) with
        | some k => .error (encodeErr (run.getD k 0) (pos + k) (pos + run.length))
        | none =>
          match encodeSE ((c :: r).drop run.length) (pos + run.length) with
          | .error e => .error e
          | .ok l => .ok (run.map (· - 0xDC00) ++ l)
termination_by s.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have : 0 < (List.takeWhile (fun x => !decide (x < 128)) (c :: r)).length := by
         simp [List.takeWhile_cons, show ¬ c < 128 by omega]
       simp; omega)

/-- `line.encode('ascii', 'surrogateescape')`. -/
def encodeLine : DLine → Py (List Nat)
  | .str s => encodeSE s 0
  | .other ty => .error (.named "AttributeError" s!"'{ty}' object has no attribute 'encode'")

/-- `for line in lines: yield line.encode(...)`, `Lib/difflib.py:1321-1322`. -/
def encodeAll : List DLine → Py Unit → Gen (List Nat)
  | [], fin => ([], fin)
  | x :: r, fin =>
    match encodeLine x with
    | .error e => ([], .error e)
    | .ok b => Gen.and ([b], .ok ()) (encodeAll r fin)

/-- `dfunc(a, b, fromfile, tofile, fromfiledate, tofiledate, n, lineterm)`, iterated. -/
abbrev DFunc := List Str → List Str → Str → Str → Str → Str → Int → Str → Gen DLine

/-- `diff_bytes(dfunc, a, b, fromfile, tofile, fromfiledate, tofiledate, n, lineterm)`,
`Lib/difflib.py:1294-1322`, run to its end. Nothing runs before the first `next()`. -/
def diffBytes (dfunc : DFunc) (a b : Gen BArg) (fromfile tofile fromdate todate : BArg) (n : Int)
    (lineterm : BArg) : Gen (List Nat) :=
  let args : Py (List Str × List Str × Str × Str × Str × Str × Str) :=
    match decodeAll a.1 a.2 with
    | .error e => .error e
    | .ok a =>
      match decodeAll b.1 b.2 with
      | .error e => .error e
      | .ok b =>
        match decodeArg fromfile with
        | .error e => .error e
        | .ok f =>
          match decodeArg tofile with
          | .error e => .error e
          | .ok t =>
            match decodeArg fromdate with
            | .error e => .error e
            | .ok fd =>
              match decodeArg todate with
              | .error e => .error e
              | .ok td =>
                match decodeArg lineterm with
                | .error e => .error e
                | .ok lt => .ok (a, b, f, t, fd, td, lt)
  match args with
  | .error e => ([], .error e)
  | .ok (a, b, f, t, fd, td, lt) =>
    let lines := dfunc a b f t fd td n lt
    encodeAll lines.1 lines.2

end PyLean.TextLibs.Difflib
