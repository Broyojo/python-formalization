import PyLean.TextLibs.ShlexModel
import PyLean.TextLibs.PathModel
import PyLean.UnicodeObj.Repr
import PyLean.LongObj.StrLimit

/-!
The `shlex` object, `Lib/shlex.py:15-302`, with `split` (`Lib/shlex.py:304-312`) and
`_print_tokens` (`Lib/shlex.py:341-343`), CPython 3.15.2.

`Obj` holds every attribute the methods read or write. `read_token` is `readToken` of
`ShlexModel.lean`, on the `Cfg` and `Lx` parts.

Callbacks are explicit and fallible: a stream's `read(1)`, `readline()` and `close()` (`Src`),
`sourcehook` (a `Hook`: the method `get_token` calls through `self`, so a subclass's override, or
the default `sourcehook` with `open` as `opn`), `str()` of an `infile` that is not a `str`, and
`int()` of a `lineno` that is not an `int`.

Scope limits, stated:
* `debug` is 0. Its prints (`Lib/shlex.py:72-73`, `84-88`, `94-96`, `103-104`, `124-128`, and those
  of `read_token`) are not modelled.
* Tokens, `source`, `eof` and the attributes `read_token` reads are `str` or `None`; `instream` and
  `newstream` are a `str` or a stream; a stream is not on the stack twice (so `close()` of the
  popped one does not reach another).
* `punctuation_chars` is `False`, `True`, `None` or a `str`, the documented arguments.
* A hook does not re-enter the lexer, and gets the lexer's state but its changes to it are its
  own result. After an exception the lexer's state is not modelled.
-/

namespace PyLean.TextLibs.Shlex

open PyLean PyLean.TextLibs.Path

/-- An `infile`: `None`, a `str`, or another object, with what `str()` of it does. -/
inductive Inf where
  | none
  | str (s : List Nat)
  | obj (strv : Py (List Nat))
  deriving Repr, Inhabited

/-- `instream` of `__init__`. -/
inductive InArg where
  | none
  | str (s : List Nat)
  | stream (s : Src)
  deriving Repr, Inhabited

/-- `newstream` of `push_source`. -/
inductive StreamArg where
  | str (s : List Nat)
  | stream (s : Src)
  deriving Repr, Inhabited

/-- `punctuation_chars` of `__init__`. -/
inductive PArg where
  | none
  | bool (b : Bool)
  | str (s : List Nat)
  deriving Repr, Inhabited

/-- The attributes of a `shlex`. `l.src` is `instream`. -/
structure Obj where
  c : Cfg
  l : Lx
  infile : Inf
  eof : Option (List Nat)
  /-- `self.filestack`, left end first: `(infile, instream, lineno)`. -/
  filestack : List (Inf × Src × Nat) := []
  source : Option (List Nat) := none
  deriving Repr, Inhabited

/-- `StringIO(s)` for a `str`, the object itself otherwise (`isinstance(x, str)`). -/
def srcOf : StreamArg → Src
  | .str s => { data := s }
  | .stream s => s

/-- `punctuation_chars` after `Lib/shlex.py:52-55`. -/
def punctOf : PArg → List Nat
  | .str s => s
  | .bool true => toCps "();<>|&"
  | _ => []

/-- `shlex.__init__`, `Lib/shlex.py:17-64`. `stdin` is `sys.stdin`. `defaults` is `:29-44` and
`:57-64`; `Lx`'s defaults are `state = ' '`, `token = ''`, `lineno = 1` and empty
`pushback` and `_pushback_chars` (`:45-49`, `:59`). -/
def init (stdin : Src) (instream : InArg) (infile : Inf) (posix : Bool) (pc : PArg) : Obj :=
  -- `:21-22`
  let inst : Option StreamArg := match instream with
    | .none => none
    | .str s => some (.str s)
    | .stream s => some (.stream s)
  -- `:23-28`
  let (src, inf) := match inst with
    | some a => (srcOf a, infile)
    | none => (stdin, Inf.none)
  -- `:30-33`
  let eof := if posix then none else some []
  { c := defaults posix (punctOf pc), l := { src }, infile := inf, eof }

/-- `push_token`, `Lib/shlex.py:70-74`: `self.pushback.appendleft(tok)`. -/
def pushToken (o : Obj) (tok : List Nat) : Obj :=
  { o with l := { o.l with pushback := tok :: o.l.pushback } }

/-- `push_source`, `Lib/shlex.py:76-88`. -/
def pushSource (o : Obj) (newstream : StreamArg) (newfile : Inf) : Obj :=
  let s := srcOf newstream
  { o with filestack := (o.infile, o.l.src, o.l.lineno) :: o.filestack, infile := newfile,
           l := { o.l with src := s, lineno := 1 } }

/-- `pop_source`, `Lib/shlex.py:90-97`: `close()` first, then `popleft()`. -/
def popSource (o : Obj) : Py Obj :=
  match o.l.src.closeErr with
  | some e => .error e
  | none =>
    match o.filestack with
    | [] => .error (.indexError "pop from an empty deque")
    | (inf, s, n) :: r =>
      .ok { o with infile := inf, filestack := r, l := { o.l with src := s, lineno := n, state := some 32 } }

/-- `self.read_token()` on the object. -/
def readTokO (fuel : Nat) (o : Obj) : Py (Obj × Option (List Nat)) :=
  match readToken o.c fuel false 32 o.l with
  | .error e => .error e
  | .ok (l, t) => .ok ({ o with l }, t)

/-- `self.sourcehook(tok)`: its result, a false value or `(newfile, newstream)`. -/
abbrev Hook := Obj → Option (List Nat) → Py (Obj × Option (Inf × StreamArg))

/-- `sourcehook`, `Lib/shlex.py:277-285`. `opn` is `open(newfile, "r")`. `os.path` is
`posixpath`. -/
def sourcehook (opn : List Nat → Py Src) : Hook := fun o tok =>
  match tok with
  -- `newfile[0]` of `None`
  | none => .error (.typeError "'NoneType' object is not subscriptable")
  | some nf =>
    match nf with
    | [] => .error (.indexError "string index out of range")
    | c0 :: _ => do
      -- `:280-281`
      let nf := if c0 == 34 then (nf.drop 1).dropLast else nf
      -- `:283-284`
      let nf ← match o.infile with
        | .str inf => do
          let ab ← isabsP (.val ⟨false, nf⟩)
          if !ab then do
            let d ← dirnameP (.val ⟨false, inf⟩)
            let j ← joinP (.val d) [.val ⟨false, nf⟩]
            pure j.s
          else pure nf
        | _ => pure nf
      -- `:285`
      let s ← opn nf
      return (o, some (.str nf, .stream s))

mutual
  /-- `get_token`, `Lib/shlex.py:99-129`. -/
  def getTok (H : Hook) : Nat → Obj → Py (Obj × Option (List Nat))
    | 0, _ => .error .modelFuel
    | n + 1, o =>
      match o.l.pushback with
      -- `:101-105`
      | t :: r => .ok ({ o with l := { o.l with pushback := r } }, some t)
      | [] =>
        -- `:107`
        match readTokO n o with
        | .error e => .error e
        | .ok (o, raw) =>
          -- `:109-115`
          match (if o.source.isSome then srcLoop H n o raw else .ok (o, raw)) with
          | .error e => .error e
          -- `:117-122`
          | .ok (o, raw) => eofLoop H n o raw
  termination_by structural n _ => n

  /-- `while raw == self.source:`, `Lib/shlex.py:110-115`. -/
  def srcLoop (H : Hook) : Nat → Obj → Option (List Nat) → Py (Obj × Option (List Nat))
    | 0, o, raw => if raw == o.source then .error .modelFuel else .ok (o, raw)
    | n + 1, o, raw =>
      if raw == o.source then
        match readTokO n o with
        | .error e => .error e
        | .ok (o, tok) =>
          match H o tok with
          | .error e => .error e
          | .ok (o, spec) =>
            let o := match spec with
              | some (newfile, newstream) => pushSource o newstream newfile
              | none => o
            match getTok H n o with
            | .error e => .error e
            | .ok (o, raw) => srcLoop H n o raw
      else .ok (o, raw)
  termination_by structural n _ _ => n

  /-- `while raw == self.eof:`, `Lib/shlex.py:117-122`. -/
  def eofLoop (H : Hook) : Nat → Obj → Option (List Nat) → Py (Obj × Option (List Nat))
    | 0, o, raw =>
      if raw == o.eof then (if o.filestack.isEmpty then .ok (o, o.eof) else .error .modelFuel)
      else .ok (o, raw)
    | n + 1, o, raw =>
      if raw == o.eof then
        match o.filestack with
        | [] => .ok (o, o.eof)
        | _ :: _ =>
          match popSource o with
          | .error e => .error e
          | .ok o =>
            match getTok H n o with
            | .error e => .error e
            | .ok (o, raw) => eofLoop H n o raw
      else .ok (o, raw)
  termination_by structural n _ _ => n
end

/-- `__next__`, `Lib/shlex.py:298-302`: `StopIteration` at `self.eof`. -/
def nextTok (H : Hook) (n : Nat) (o : Obj) : Py (Obj × Option (List Nat)) :=
  match getTok H n o with
  | .error e => .error e
  | .ok (o, t) => if t == o.eof then .error .stopIteration else .ok (o, t)

/-- `list(lex)`: `__iter__` (`Lib/shlex.py:295-296`) is the lexer itself, and `list` calls
`__next__` until `StopIteration`. `calls` bounds the number of calls. -/
def listAll (H : Hook) (n : Nat) : (calls : Nat) → Obj → Py (List (Option (List Nat)))
  | 0, _ => .error .modelFuel
  | calls + 1, o =>
    match nextTok H n o with
    | .error .stopIteration => .ok []
    | .error e => .error e
    | .ok (o, t) =>
      match listAll H n calls o with
      | .error e => .error e
      | .ok r => .ok (t :: r)

/-- The lexer of `split`, `Lib/shlex.py:308-311`. -/
def splitObj (stdin : Src) (s : StreamArg) (comments posix : Bool) : Obj :=
  let o := init stdin (match s with | .str x => .str x | .stream x => .stream x) .none posix (.bool false)
  let o := { o with c := { o.c with whitespaceSplit := true } }
  if !comments then { o with c := { o.c with commenters := [] } } else o

/-- The fuel `split` runs with: enough for every read of the text, and for the stream's. -/
def splitFuel : StreamArg → Nat
  | .str x => x.length
  | .stream s => s.data.length + (match s.failAt with | some (k, _) => k | none => 0)

/-- `split`, `Lib/shlex.py:304-312`. `none` is `s=None`. `split` never reaches `sys.stdin` or a
`source`, so `stdin` and the hook are arbitrary. -/
def split (s : Option StreamArg) (comments posix : Bool) : Py (List (Option (List Nat))) :=
  match s with
  | none => .error (.valueError "s argument must not be None")
  | some a =>
    listAll (fun o _ => .ok (o, none)) (splitFuel a * 2 + 8) (splitFuel a + 2)
      (splitObj {data := []} a comments posix)

/-- `lineno` of `error_leader`: `None`, an `int`, an object that `%d` converts with `int()` (its
type name and what `int()` does), or one it rejects. -/
inductive LArg where
  | none
  | int (v : Int)
  | num (tname : String) (r : Py Int)
  | other (tname : String)
  deriving Repr, Inhabited

/-- `%d` in `"..." % (infile, lineno)`: `mainformatlong`, `Objects/unicode_format.c:322-394`, and
`FORMAT_ERROR` (`:81-93`), with `lineno` the second argument. `lim` is
`sys.get_int_max_str_digits()`. -/
def fmtD (lim : Nat) : LArg → Py (List Nat)
  | .int v => (LongObj.longToDecimalString lim (LongObj.Long.ofInt v)).map (·.map Char.toNat)
  | .num tn r =>
    match r with
    | .error (.typeError _) => .error (.typeError s!"format argument 2: %d requires a real number, not {tn}")
    | .error e => .error e
    | .ok v => (LongObj.longToDecimalString lim (LongObj.Long.ofInt v)).map (·.map Char.toNat)
  | .none => .error (.typeError "format argument 2: %d requires a real number, not NoneType")
  | .other tn => .error (.typeError s!"format argument 2: %d requires a real number, not {tn}")

/-- `%s` of an `infile`. -/
def fmtS : Inf → Py (List Nat)
  | .none => .ok (toCps "None")
  | .str s => .ok s
  | .obj r => r

/-- `error_leader`, `Lib/shlex.py:287-293`. -/
def errorLeader (lim : Nat) (o : Obj) (infile : Inf) (lineno : LArg) : Py (List Nat) := do
  let infile := match infile with | .none => o.infile | x => x
  let lineno := match lineno with | .none => LArg.int o.l.lineno | x => x
  let s ← fmtS infile
  let d ← fmtD lim lineno
  return [34] ++ s ++ toCps "\", line " ++ d ++ toCps ": "

/-- `_print_tokens`, `Lib/shlex.py:341-343`: the lines printed, and how the loop ended. `print`
writes `"Token: " + repr(tt)` and a newline; a token that is `None` or `''` ends the loop. -/
def printTokens (H : Hook) (n : Nat) : (calls : Nat) → Obj → List (List Nat) × Py Obj
  | 0, _ => ([], .error .modelFuel)
  | calls + 1, o =>
    match getTok H n o with
    | .error e => ([], .error e)
    | .ok (o, some (c :: cs)) =>
      let line := toCps "Token: " ++ UnicodeObj.unicodeRepr (c :: cs)
      let (ls, r) := printTokens H n calls o
      (line :: ls, r)
    | .ok (o, _) => ([], .ok o)

end PyLean.TextLibs.Shlex
