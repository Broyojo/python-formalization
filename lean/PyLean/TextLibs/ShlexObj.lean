import PyLean.TextLibs.ShlexModel
import PyLean.TextLibs.PathModel
import PyLean.UnicodeObj.Repr
import PyLean.LongObj.StrLimit

/-!
The `shlex` object, `Lib/shlex.py:15-302`, with `split` (`Lib/shlex.py:304-312`) and
`_print_tokens` (`Lib/shlex.py:341-343`), CPython 3.15.2.

`Obj` holds every attribute the methods read or write. `read_token` is `readToken` of
`ShlexModel.lean`, on the `Cfg` and `Lx` parts. Every method returns the object together with its
result, on an exception too; what `print` writes is `o.l.out`, in order.

Callbacks are explicit and fallible: a stream's `read(1)`, `readline()`, `close()` and `str()`
(`Src`), `sourcehook` (a `Hook`: the method `get_token` calls through `self`, so a subclass's
override, or the default `sourcehook` with `open` as `opn`), `str()` of an `infile` that is not a
`str`, `int()` of a `lineno` that is not an `int`, and the comparisons and truth of `debug`
(`Dbg`).

Scope limits, stated:
* Tokens, `source`, `eof` and the attributes `read_token` reads are `str` or `None`; `lineno` is a
  non-negative `int`; `instream` and `newstream` are a `str` or a stream; a stream is not on the
  stack twice (so `close()` of the popped one does not reach another).
* `punctuation_chars` is `False`, `True`, `None` or a `str`, the documented arguments.
* A hook does not re-enter the lexer; it gets the lexer and returns it, changed or not.
* `print` to `sys.stdout` succeeds.
-/

namespace PyLean.TextLibs.Shlex

open PyLean PyLean.TextLibs.Path

/-- An `infile`: `None`, a `str`, or another object, with what `str()` of it does. -/
inductive Inf where
  | none
  | str (s : List Nat)
  | obj (strv : Py (List Nat))
  deriving Inhabited

/-- `instream` of `__init__`. -/
inductive InArg where
  | none
  | str (s : List Nat)
  | stream (s : Src)
  deriving Inhabited

/-- `newstream` of `push_source`. -/
inductive StreamArg where
  | str (s : List Nat)
  | stream (s : Src)
  deriving Inhabited

/-- `punctuation_chars` of `__init__`. -/
inductive PArg where
  | none
  | bool (b : Bool)
  | str (s : List Nat)
  deriving Repr, Inhabited

/-- The attributes of a `shlex`. `l.src` is `instream`, `c.debug` is `debug`. `intLim` is
`sys.get_int_max_str_digits()`, which `%d` of `lineno` obeys. -/
structure Obj where
  c : Cfg
  l : Lx
  infile : Inf
  eof : Option (List Nat)
  /-- `self.filestack`, left end first: `(infile, instream, lineno)`. -/
  filestack : List (Inf × Src × Nat) := []
  source : Option (List Nat) := none
  intLim : Nat := 4300
  deriving Inhabited

/-- `print(line)`. -/
def Obj.print (o : Obj) (line : List Nat) : Obj := { o with l := o.l.print line }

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
`:57-64` (with `debug = 0`, `:48`); `Lx`'s defaults are `state = ' '`, `token = ''`, `lineno = 1`
and empty `pushback` and `_pushback_chars` (`:45-49`, `:59`). -/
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

/-- `lineno` of `error_leader`: `None`, an `int`, an object that `%d` converts with `int()` (its
type name and what `int()` does), or one it rejects. -/
inductive LArg where
  | none
  | int (v : Int)
  | num (tname : String) (r : Py Int)
  | other (tname : String)
  deriving Inhabited

/-- `%d` in `"..." % (infile, lineno)`: `mainformatlong`, `Objects/unicode_format.c:322-394`, and
its wrong-type block (`:396-412`), with `lineno` the second argument. `lim` is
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

/-- `push_token`, `Lib/shlex.py:70-74`: the `debug >= 1` test (its error raised before the
push), the print, then `self.pushback.appendleft(tok)`. -/
def pushToken (o : Obj) (tok : List Nat) : Obj × Py Unit :=
  match o.c.debug.ge 1 with
  | .error e => (o, .error e)
  | .ok b =>
    let o := if b then o.print (toCps "shlex: pushing token " ++ UnicodeObj.unicodeRepr tok) else o
    ({ o with l := { o.l with pushback := tok :: o.l.pushback } }, .ok ())

/-- `push_source`, `Lib/shlex.py:76-88`: the state changes first (`:78-83`), then `if self.debug:`
prints `self.infile` when `newfile is not None`, `self.instream` otherwise; the error of the truth
test or of `str()` is raised after the push. -/
def pushSource (o : Obj) (newstream : StreamArg) (newfile : Inf) : Obj × Py Unit :=
  let s := srcOf newstream
  let o := { o with filestack := (o.infile, o.l.src, o.l.lineno) :: o.filestack, infile := newfile,
                    l := { o.l with src := s, lineno := 1 } }
  match o.c.debug.truth with
  | .error e => (o, .error e)
  | .ok false => (o, .ok ())
  | .ok true =>
    let msg : Py (List Nat) := match newfile with
      | .none => s.strv.map (toCps "shlex: pushing to stream " ++ ·)
      | _ => (fmtS o.infile).map (toCps "shlex: pushing to file " ++ ·)
    match msg with
    | .error e => (o, .error e)
    | .ok m => (o.print m, .ok ())

/-- `pop_source`, `Lib/shlex.py:90-97`: `close()` first (its error raised; when it succeeds the
stream is closed, so an empty stack leaves the lexer on a closed stream), then `popleft()` into
`infile`, `instream` and `lineno`, then `if self.debug:` prints `%s` of the stream and `%d` of the
line (errors raised after the pop, with the state not yet `' '`), then `state = ' '`. -/
def popSource (o : Obj) : Obj × Py Unit :=
  match o.l.src.closeErr with
  | some e => (o, .error e)
  | none =>
    let o := { o with l := { o.l with src := { o.l.src with closed := true } } }
    match o.filestack with
    | [] => (o, .error (.indexError "pop from an empty deque"))
    | (inf, s, n) :: r =>
      let o := { o with infile := inf, filestack := r, l := { o.l with src := s, lineno := n } }
      match o.c.debug.truth with
      | .error e => (o, .error e)
      | .ok b =>
        let p : Py Obj :=
          if b then
            match s.strv with
            | .error e => .error e
            | .ok t =>
              match fmtD o.intLim (.int n) with
              | .error e => .error e
              | .ok d => .ok (o.print (toCps "shlex: popping to " ++ t ++ toCps ", line " ++ d))
          else .ok o
        match p with
        | .error e => (o, .error e)
        | .ok o => ({ o with l := { o.l with state := some 32 } }, .ok ())

/-- `self.read_token()` on the object. -/
def readTokO (fuel : Nat) (o : Obj) : Obj × Py (Option (List Nat)) :=
  let r := readToken o.c fuel false 32 o.l
  ({ o with l := r.1 }, r.2)

/-- `self.sourcehook(tok)`: its result, a false value or `(newfile, newstream)`, and the lexer as
the hook leaves it. -/
abbrev Hook := Obj → Option (List Nat) → Obj × Py (Option (Inf × StreamArg))

/-- The body of `sourcehook`, `Lib/shlex.py:277-285`. `opn` is `open(newfile, "r")`. `os.path`
is `posixpath`. -/
def hookRes (opn : List Nat → Py Src) (o : Obj) (tok : Option (List Nat)) : Py (Option (Inf × StreamArg)) :=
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
      return some (.str nf, .stream s)

/-- `sourcehook`, `Lib/shlex.py:277-285`: it leaves the lexer alone. -/
def sourcehook (opn : List Nat → Py Src) : Hook := fun o tok => (o, hookRes opn o tok)

/-- `Lib/shlex.py:123-129`: `if self.debug >= 1:` prints the token (or `EOF` when it equals
`eof`), and the token is returned. -/
def tokTail (o : Obj) (raw : Option (List Nat)) : Obj × Py (Option (List Nat)) :=
  match o.c.debug.ge 1 with
  | .error e => (o, .error e)
  | .ok false => (o, .ok raw)
  | .ok true =>
    (o.print (if raw != o.eof then toCps "shlex: token=" ++ reprTok raw else toCps "shlex: token=EOF"),
      .ok raw)

mutual
  /-- `get_token`, `Lib/shlex.py:99-129`. -/
  def getTok (H : Hook) : Nat → Obj → Obj × Py (Option (List Nat))
    | 0, o => (o, .error .modelFuel)
    | n + 1, o =>
      match o.l.pushback with
      -- `:101-105`
      | t :: r =>
        let o := { o with l := { o.l with pushback := r } }
        match o.c.debug.ge 1 with
        | .error e => (o, .error e)
        | .ok false => (o, .ok (some t))
        | .ok true => (o.print (toCps "shlex: popping token " ++ UnicodeObj.unicodeRepr t), .ok (some t))
      | [] =>
        -- `:107`
        match readTokO n o with
        | (o, .error e) => (o, .error e)
        | (o, .ok raw) =>
          -- `:109-115`
          match (if o.source.isSome then srcLoop H n o raw else (o, .ok raw)) with
          | (o, .error e) => (o, .error e)
          -- `:117-129`
          | (o, .ok raw) => eofLoop H n o raw
  termination_by structural n _ => n

  /-- `while raw == self.source:`, `Lib/shlex.py:110-115`. -/
  def srcLoop (H : Hook) : Nat → Obj → Option (List Nat) → Obj × Py (Option (List Nat))
    | 0, o, raw => if raw == o.source then (o, .error .modelFuel) else (o, .ok raw)
    | n + 1, o, raw =>
      if raw == o.source then
        match readTokO n o with
        | (o, .error e) => (o, .error e)
        | (o, .ok tok) =>
          match H o tok with
          | (o, .error e) => (o, .error e)
          | (o, .ok spec) =>
            match (match spec with
              | some (newfile, newstream) => pushSource o newstream newfile
              | none => (o, .ok ())) with
            | (o, .error e) => (o, .error e)
            | (o, .ok ()) =>
              match getTok H n o with
              | (o, .error e) => (o, .error e)
              | (o, .ok raw) => srcLoop H n o raw
      else (o, .ok raw)
  termination_by structural n _ _ => n

  /-- `while raw == self.eof:`, `Lib/shlex.py:117-122`, and the rest of `get_token` (`tokTail`,
  `:123-129`) once it ends. -/
  def eofLoop (H : Hook) : Nat → Obj → Option (List Nat) → Obj × Py (Option (List Nat))
    | 0, o, raw =>
      if raw == o.eof then (if o.filestack.isEmpty then (o, .ok o.eof) else (o, .error .modelFuel))
      else tokTail o raw
    | n + 1, o, raw =>
      if raw == o.eof then
        match o.filestack with
        | [] => (o, .ok o.eof)
        | _ :: _ =>
          match popSource o with
          | (o, .error e) => (o, .error e)
          | (o, .ok ()) =>
            match getTok H n o with
            | (o, .error e) => (o, .error e)
            | (o, .ok raw) => eofLoop H n o raw
      else tokTail o raw
  termination_by structural n _ _ => n
end

/-- `__next__`, `Lib/shlex.py:298-302`: `StopIteration` at `self.eof`. -/
def nextTok (H : Hook) (n : Nat) (o : Obj) : Obj × Py (Option (List Nat)) :=
  match getTok H n o with
  | (o, .error e) => (o, .error e)
  | (o, .ok t) => if t == o.eof then (o, .error .stopIteration) else (o, .ok t)

/-- `list(lex)`: `__iter__` (`Lib/shlex.py:295-296`) is the lexer itself, and `list` calls
`__next__` until `StopIteration`. `calls` bounds the number of calls. -/
def listAll (H : Hook) (n : Nat) : (calls : Nat) → Obj → Py (List (Option (List Nat)))
  | 0, _ => .error .modelFuel
  | calls + 1, o =>
    match nextTok H n o with
    | (_, .error .stopIteration) => .ok []
    | (_, .error e) => .error e
    | (o, .ok t) =>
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
    listAll (fun o _ => (o, .ok none)) (splitFuel a * 2 + 8) (splitFuel a + 2)
      (splitObj {data := []} a comments posix)

/-- `error_leader`, `Lib/shlex.py:287-293`. -/
def errorLeader (lim : Nat) (o : Obj) (infile : Inf) (lineno : LArg) : Py (List Nat) := do
  let infile := match infile with | .none => o.infile | x => x
  let lineno := match lineno with | .none => LArg.int o.l.lineno | x => x
  let s ← fmtS infile
  let d ← fmtD lim lineno
  return [34] ++ s ++ toCps "\", line " ++ d ++ toCps ": "

/-- `_print_tokens`, `Lib/shlex.py:341-343`: `print` writes `"Token: " + repr(tt)`; a token that
is `None` or `''` ends the loop; `get_token`'s error ends it with what was printed kept. -/
def printTokens (H : Hook) (n : Nat) : (calls : Nat) → Obj → Obj × Py Unit
  | 0, o => (o, .error .modelFuel)
  | calls + 1, o =>
    match getTok H n o with
    | (o, .error e) => (o, .error e)
    | (o, .ok (some (c :: cs))) =>
      printTokens H n calls (o.print (toCps "Token: " ++ UnicodeObj.unicodeRepr (c :: cs)))
    | (o, .ok _) => (o, .ok ())

end PyLean.TextLibs.Shlex
