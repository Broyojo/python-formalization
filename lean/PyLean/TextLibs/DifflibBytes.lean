import PyLean.TextLibs.DifflibHtml
import PyLean.UnicodeObj.Repr

/-!
`diff_bytes`, `Lib/difflib.py:1294-1322`, over arbitrary objects and any `dfunc`.

An object is an exact `bytes` or `bytearray`, an exact `str`, or any other object (`BObj.user k`), whose
behaviour is given by a `BWorld`: what `x.decode('ascii', 'surrogateescape')` and
`x.encode('ascii', 'surrogateescape')` give (the attribute lookup and the call together, each able to
return any object or raise anything), `type(x).__name__`, and `repr(x)` (which may raise, a `__repr__`
returning a non-`str` included). `attrSub` and `stopSub` say which `named` exception classes are
subclasses of `AttributeError` and of `StopIteration`, for `except AttributeError`, for the end of
`list(map(...))` and of `for`, and for PEP 479.

`a` and `b` are what `iter(a)` gives (`.error` when it raises) and then what iterating it yields and how
that ends (`Gen BObj`). `dfunc` is any function of its eight arguments giving what calling it and taking
`iter()` of the result does, then how iterating that goes. `n` reaches `dfunc` as it is.

`diff_bytes` is a generator: calling it runs nothing, and the result here is what the successive `next()`
calls give: the yielded values, then how the last one ended.

Scope limits: callbacks are functions of their arguments (no effect another callback can see, so the
interleaving of iteration and decoding is not observable), and the `__cause__`/`__context__` of the
raised exceptions is not modelled.
-/

namespace PyLean.TextLibs.Difflib

open PyLean

/-- An object `diff_bytes` meets. -/
inductive BObj where
  /-- An exact `bytes` (`arr = false`) or `bytearray` (`arr = true`), its values below 256. -/
  | bytes (arr : Bool) (b : List Nat)
  /-- An exact `str`. -/
  | str (s : Str)
  /-- Any other object, subclasses of the above included, its behaviour in `BWorld`. -/
  | user (k : Nat)
  deriving DecidableEq, Repr

/-- How the objects `.user k` behave. -/
structure BWorld where
  /-- `x.decode('ascii', 'surrogateescape')`: the lookup and the call. -/
  decode : Nat → Py BObj
  /-- `x.encode('ascii', 'surrogateescape')`: the lookup and the call. -/
  encode : Nat → Py BObj
  /-- `type(x).__name__`. -/
  tyName : Nat → String
  /-- `repr(x)`, which may raise. -/
  repr : Nat → Py Str
  /-- Classes, other than `AttributeError` itself, that subclass `AttributeError`. -/
  attrSub : String → Bool
  /-- Classes, other than `StopIteration` itself, that subclass `StopIteration`. -/
  stopSub : String → Bool

/-- `isinstance(e, AttributeError)`: no builtin exception other than `AttributeError` subclasses it. -/
def isAttr (W : BWorld) : PyExc → Bool
  | .named c _ => c == "AttributeError" || W.attrSub c
  | _ => false

/-- `isinstance(e, StopIteration)`. -/
def isStop (W : BWorld) : PyExc → Bool
  | .stopIteration => true
  | .named c _ => c == "StopIteration" || W.stopSub c
  | _ => false

/-- PEP 479 (`stopiteration_error`, Python/intrinsics.c:141-175): a `StopIteration` leaving a generator's frame is
replaced by a `RuntimeError`. -/
def genRaise (W : BWorld) (e : PyExc) : PyExc :=
  if isStop W e then .named "RuntimeError" "generator raised StopIteration" else e

/-- `bytes.decode('ascii', 'surrogateescape')`. -/
def decodeSE (b : List Nat) : Str := b.map fun x => if x < 128 then x else 0xDC00 + x

/-- The `TypeError` of `Lib/difflib.py:1309-1311`: `%s` of the type name and `%r` of the object; a
`repr` that raises raises instead. -/
def badArg (ty : String) : Py Str → PyExc
  | .error e => e
  | .ok rs => .typeError ("all arguments must be bytes, not " ++ ty ++ " (" ++ String.ofList (rs.map Char.ofNat) ++ ")")

/-- `except AttributeError as err:`, `Lib/difflib.py:1308-1311`, for an object of type name `ty` and
`repr` `r`. -/
def decodeCatch (W : BWorld) (ty : String) (r : Py Str) (e : PyExc) : Py BObj :=
  if isAttr W e then .error (badArg ty r) else .error e

/-- `decode(s)`, `Lib/difflib.py:1305-1311`. `bytes.decode` and `bytearray.decode` with
`surrogateescape` cannot raise; a `str` has no `decode`; any other object's `decode` is called and what it
returns is returned, whatever it is. -/
def decodeObj (W : BWorld) : BObj → Py BObj
  | .bytes _ b => .ok (.str (decodeSE b))
  | .str s => decodeCatch W "str" (.ok (UnicodeObj.unicodeRepr s))
      (.named "AttributeError" "'str' object has no attribute 'decode'")
  | .user k =>
    match W.decode k with
    | .ok v => .ok v
    | .error e => decodeCatch W (W.tyName k) (W.repr k) e

/-- `list(map(decode, it))`, `Lib/difflib.py:1312-1313`, past `iter()`: `map_next`
(Python/bltinmodule.c:1593-1606) takes the next item and decodes it, and `list_extend_iter_lock_held`
(Objects/listobject.c:1337-1347) ends the list quietly at a `StopIteration`, whether the iterator or
`decode` raised it. `map` has no `__length_hint__`, so `PyObject_LengthHint` (Objects/listobject.c:1310)
calls nothing. -/
def decodeList (W : BWorld) : List BObj → Py Unit → Py (List BObj)
  | [], fin =>
    match fin with
    | .ok () => .ok []
    | .error e => if isStop W e then .ok [] else .error e
  | x :: r, fin =>
    match decodeObj W x with
    | .error e => if isStop W e then .ok [] else .error e
    | .ok v =>
      match decodeList W r fin with
      | .error e => .error e
      | .ok l => .ok (v :: l)

def hexDigit (d : Nat) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

def hexN : Nat → Nat → String
  | 0, _ => ""
  | k + 1, n => hexN k (n / 16) ++ (hexDigit (n % 16)).toString

/-- How `UnicodeEncodeError.__str__` shows one character (Objects/exceptions.c:3741-3801). -/
def escChar (c : Nat) : String :=
  if c ≤ 0xff then "\\x" ++ hexN 2 c else if c ≤ 0xffff then "\\u" ++ hexN 4 c else "\\U" ++ hexN 8 c

def encodeErr (c start stop : Nat) : PyExc :=
  if stop - start = 1 then
    .named "UnicodeEncodeError" s!"'ascii' codec can't encode character '{escChar c}' in position {start}: ordinal not in range(128)"
  else
    .named "UnicodeEncodeError" s!"'ascii' codec can't encode characters in position {start}-{stop - 1}: ordinal not in range(128)"

def isEsc (x : Nat) : Bool := 0xDC80 ≤ x && x ≤ 0xDCFF

/-- `str.encode('ascii', 'surrogateescape')`: `unicode_encode_ucs1` (Objects/unicodeobject.c:7245-7425, the escape case at 7335-7346) takes each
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

/-- `line.encode('ascii', 'surrogateescape')`, `Lib/difflib.py:1322`: `str.encode`; `bytes` and
`bytearray` have no `encode`; any other object's `encode` returns anything or raises. -/
def encodeObj (W : BWorld) : BObj → Py BObj
  | .str s =>
    match encodeSE s 0 with
    | .error e => .error e
    | .ok l => .ok (.bytes false l)
  | .bytes arr _ =>
    .error (.named "AttributeError" ("'" ++ (if arr then "bytearray" else "bytes") ++ "' object has no attribute 'encode'"))
  | .user k => W.encode k

/-- `for line in lines: yield line.encode(...)`, `Lib/difflib.py:1321-1322`: a `StopIteration` from the
iterator ends the loop; one from `encode` leaves the frame. -/
def encodeLoop (W : BWorld) : List BObj → Py Unit → Gen BObj
  | [], fin =>
    ([], match fin with
      | .ok () => .ok ()
      | .error e => if isStop W e then .ok () else .error e)
  | x :: r, fin =>
    match encodeObj W x with
    | .error e => ([], .error (genRaise W e))
    | .ok v =>
      let g := encodeLoop W r fin
      (v :: g.1, g.2)

/-- `dfunc(a, b, fromfile, tofile, fromfiledate, tofiledate, n, lineterm)` and `iter()` of its result,
then how iterating that goes. -/
abbrev DFunc := List BObj → List BObj → BObj → BObj → BObj → BObj → BObj → BObj → Py (Gen BObj)

/-- The part of `Lib/difflib.py:1312-1320` before the loop: `iter(a)` and its decoding, then `b`'s, then
the five named arguments in order, then `dfunc` and `iter()` of what it returned. -/
def dbPrelude (W : BWorld) (dfunc : DFunc) (a b : Py (Gen BObj)) (fromfile tofile fromdate todate n lineterm : BObj) :
    Py (Gen BObj) := do
  let ga ← a
  let as ← decodeList W ga.1 ga.2
  let gb ← b
  let bs ← decodeList W gb.1 gb.2
  let f ← decodeObj W fromfile
  let t ← decodeObj W tofile
  let fd ← decodeObj W fromdate
  let td ← decodeObj W todate
  let lt ← decodeObj W lineterm
  dfunc as bs f t fd td n lt

/-- `diff_bytes(dfunc, a, b, fromfile, tofile, fromfiledate, tofiledate, n, lineterm)`,
`Lib/difflib.py:1294-1322`: the successive `next()` calls. Nothing runs before the first, which runs the
prelude; an exception there, or from an `encode`, leaves the frame (PEP 479 applying). -/
def diffBytes (W : BWorld) (dfunc : DFunc) (a b : Py (Gen BObj)) (fromfile tofile fromdate todate n lineterm : BObj) :
    Gen BObj :=
  match dbPrelude W dfunc a b fromfile tofile fromdate todate n lineterm with
  | .error e => ([], .error (genRaise W e))
  | .ok lines => encodeLoop W lines.1 lines.2

end PyLean.TextLibs.Difflib
