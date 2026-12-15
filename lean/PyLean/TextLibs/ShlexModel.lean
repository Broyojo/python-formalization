import PyLean.Core
import PyLean.UnicodeObj.Repr

/-!
Model of `Lib/shlex.py`, CPython 3.15.2: `read_token`, `join` and `quote`. The object around
`read_token` (`__init__`, `get_token`, the source stack, `__next__`, `split`) is in `ShlexObj.lean`.

The stream is fallible: `failAt` is the number of calls of `read` and `readline` that succeed before
one raises. `read_token` keeps its attributes in `Cfg`, so that a caller's settings reach every
branch.

`self.debug` is any object (`Dbg`): the source compares it with an `int` (`>=` or `>`, then
`bool()` of the result) or tests its truth, and each of those may raise. What `print` writes is
kept in order in `Lx.out`, one entry per `print` call (the text without its newline); `print` to
`sys.stdout` is assumed to succeed. Every function returns the lexer's state together with its
result, so the state at the moment an exception propagates is part of the model (the docs:
`shlex.token` is useful to examine when catching exceptions).

Scope: the attributes `read_token` reads (`state`, `token`, the character sets) are strings or
`None`, and `lineno` is a non-negative `int`.
-/

namespace PyLean.TextLibs.Shlex

open PyLean

def toCps (s : String) : List Nat := s.toList.map Char.toNat

/-- `self.debug`: any object. `ge k` is `bool(self.debug >= k)`, `gt k` is `bool(self.debug > k)`
and `truth` is `bool(self.debug)`, for the `int` `k`; each may raise. -/
structure Dbg where
  ge : Nat → Py Bool
  gt : Nat → Py Bool
  truth : Py Bool

/-- An `int` (or `bool`) `debug`; `__init__` sets `0` (`Lib/shlex.py:48`). -/
def Dbg.ofInt (v : Int) : Dbg :=
  { ge := fun k => .ok (decide ((k : Int) ≤ v)), gt := fun k => .ok (decide ((k : Int) < v)),
    truth := .ok (decide (v ≠ 0)) }

instance : Inhabited Dbg := ⟨Dbg.ofInt 0⟩

/-- A `float` `debug` that is a multiple of `0.5`: `h / 2`. -/
def Dbg.ofHalf (h : Int) : Dbg :=
  { ge := fun k => .ok (decide (2 * (k : Int) ≤ h)), gt := fun k => .ok (decide (2 * (k : Int) < h)),
    truth := .ok (decide (h ≠ 0)) }

/-- A `debug` that does not compare with an `int` (`str`, `None`): `type(debug).__name__` and
its truth. -/
def Dbg.noCmp (tn : String) (truth : Bool) : Dbg :=
  { ge := fun _ => .error (.typeError s!"'>=' not supported between instances of '{tn}' and 'int'"),
    gt := fun _ => .error (.typeError s!"'>' not supported between instances of '{tn}' and 'int'"),
    truth := .ok truth }

/-- The attributes `read_token` reads. -/
structure Cfg where
  posix : Bool
  commenters : List Nat
  wordchars : List Nat
  whitespace : List Nat
  whitespaceSplit : Bool
  quotes : List Nat
  escape : List Nat
  escapedquotes : List Nat
  punct : List Nat
  debug : Dbg := Dbg.ofInt 0
  deriving Inhabited

/-- `str()` of an `io.StringIO`: `<_io.StringIO object at 0x...>`. The address is not modelled;
the difftest writes it as here. -/
def sioStr : List Nat := toCps "<_io.StringIO object>"

/-- `self.instream`: a stream whose `read(1)` gives `data` one character at a time and then `''`
forever. `failAt` is the number of calls of `read` and `readline` that succeed before one raises;
`closeErr` is what its `close()` raises, if anything; `strv` is what `str()` of it gives or raises.
`sio` marks an `io.StringIO`, whose `read` and `readline` raise once it is `closed`
(`Modules/_io/stringio.c:64-69`); another stream's `close()` has no effect here. A `StringIO` is
`{ data := s }`. -/
structure Src where
  data : List Nat
  failAt : Option (Nat × PyExc) := none
  closeErr : Option PyExc := none
  strv : Py (List Nat) := .ok sioStr
  sio : Bool := true
  closed : Bool := false
  deriving Inhabited

/-- `CHECK_CLOSED` of a `StringIO`, `Modules/_io/stringio.c:64-69`. -/
def closedErr : PyExc := .valueError "I/O operation on closed file"

/-- `read(1)`: the character, `none` at end of file. A raising call reads nothing. -/
def Src.read1 (s : Src) : Py (Src × Option Nat) :=
  if s.sio && s.closed then .error closedErr else
  match s.failAt with
  | some (0, e) => .error e
  | f =>
    let f := f.map fun x => (x.1 - 1, x.2)
    match s.data with
    | [] => .ok ({ s with failAt := f }, none)
    | c :: r => .ok ({ s with data := r, failAt := f }, some c)

/-- `readline()`, for its effect. -/
def Src.readline (s : Src) : Py Src :=
  if s.sio && s.closed then .error closedErr else
  match s.failAt with
  | some (0, e) => .error e
  | f =>
    let f := f.map fun x => (x.1 - 1, x.2)
    let rest := s.data.dropWhile (· != 10)
    .ok { s with data := rest.drop 1, failAt := f }

/-- The lexer's state. `state` is `self.state`, a character or `None`. `out` is what has been
printed to `sys.stdout`, one entry per `print` call. -/
structure Lx where
  src : Src
  state : Option Nat := some 32
  token : List Nat := []
  lineno : Nat := 1
  /-- `self.pushback`, left end first. -/
  pushback : List (List Nat) := []
  /-- `self._pushback_chars`, whose `pop` takes the most recent. -/
  chars : List Nat := []
  out : List (List Nat) := []
  deriving Inhabited

/-- `print(line)`. -/
def Lx.print (l : Lx) (line : List Nat) : Lx := { l with out := l.out ++ [line] }

/-- `if <t>: print(line)`, then `k`: `t` is the truth of a comparison of `self.debug`, whose
error is raised with the lexer as it is. -/
def dbg {α : Type} (t : Py Bool) (line : List Nat) (l : Lx) (k : Lx → Lx × Py α) : Lx × Py α :=
  match t with
  | .error e => (l, .error e)
  | .ok true => k (l.print line)
  | .ok false => k l

/-- `repr()` of a `str` or `None`. -/
def reprTok : Option (List Nat) → List Nat
  | none => toCps "None"
  | some s => UnicodeObj.unicodeRepr s

/-- `"shlex: in state %r I see character: %r" % (self.state, nextchar)`, `Lib/shlex.py:142-143`;
`nextchar` is `''` at end of file. -/
def traceLine (st : Option Nat) (n : Option Nat) : List Nat :=
  toCps "shlex: in state " ++ reprTok (st.map ([·])) ++ toCps " I see character: " ++
    UnicodeObj.unicodeRepr n.toList

/-- `print("shlex: raw token=" + repr(result))` or `print("shlex: raw token=EOF")`,
`Lib/shlex.py:271-274`: `if result:` is false for `None` and `''`. -/
def rawLine : Option (List Nat) → List Nat
  | some (x :: xs) => toCps "shlex: raw token=" ++ UnicodeObj.unicodeRepr (x :: xs)
  | _ => toCps "shlex: raw token=EOF"

/-- The end of `read_token`, `Lib/shlex.py:266-275`: `self.token = ''` comes before the debug
test, whose error is raised with the token already cleared. -/
def finish (c : Cfg) (l : Lx) (quoted : Bool) : Lx × Py (Option (List Nat)) :=
  let r := l.token
  let l := { l with token := [] }
  let res := if c.posix && !quoted && r.isEmpty then none else some r
  match c.debug.gt 1 with
  | .error e => (l, .error e)
  | .ok true => (l.print (rawLine res), .ok res)
  | .ok false => (l, .ok res)

/-- The dispatch on `self.state` in the `while True` of `read_token`, `Lib/shlex.py:144-265`, with
`nextchar` read and the trace of `:141-143` done. `again quoted escapedstate l` is the next turn of
the loop. -/
def disp (c : Cfg) (again : Bool → Nat → Lx → Lx × Py (Option (List Nat))) (quoted : Bool) (esc : Nat)
    (n : Option Nat) (l : Lx) : Lx × Py (Option (List Nat)) :=
      let emit (l : Lx) : Lx × Py (Option (List Nat)) := finish c l quoted
      let emitOr (l : Lx) : Lx × Py (Option (List Nat)) :=
        if !l.token.isEmpty || (c.posix && quoted) then emit l
        else again quoted esc l
      match l.state with
      -- `:144-146`
      | none => emit { l with token := [] }
      -- `:147-182`
      | some 32 =>
        match n with
        | none => emit { l with state := none }
        | some x =>
          if c.whitespace.contains x then
            dbg (c.debug.ge 2) (toCps "shlex: I see whitespace in whitespace state") l emitOr
          else if c.commenters.contains x then
            match l.src.readline with
            | .error e => (l, .error e)
            | .ok s => again quoted esc { l with src := s, lineno := l.lineno + 1 }
          else if c.posix && c.escape.contains x then again quoted 97 { l with state := some x }
          else if c.wordchars.contains x then again quoted esc { l with token := [x], state := some 97 }
          else if c.punct.contains x then again quoted esc { l with token := [x], state := some 99 }
          else if c.quotes.contains x then
            again quoted esc { l with token := if c.posix then l.token else [x], state := some x }
          else if c.whitespaceSplit then again quoted esc { l with token := [x], state := some 97 }
          else emitOr { l with token := [x] }
      | some st =>
        -- `:183-202`
        if c.quotes.contains st then
          match n with
          | none =>
            dbg (c.debug.ge 2) (toCps "shlex: I see EOF in quotes state") l
              fun l => (l, .error (.valueError "No closing quotation"))
          | some x =>
            if x == st then
              if !c.posix then finish c { l with token := l.token ++ [x], state := some 32 } true
              else again true esc { l with state := some 97 }
            else if c.posix && c.escape.contains x && c.escapedquotes.contains st then
              again true st { l with state := some x }
            else again true esc { l with token := l.token ++ [x] }
        -- `:203-215`
        else if c.escape.contains st then
          match n with
          | none =>
            dbg (c.debug.ge 2) (toCps "shlex: I see EOF in escape state") l
              fun l => (l, .error (.valueError "No escaped character"))
          | some x =>
            let t := if c.quotes.contains esc && x != st && x != esc then l.token ++ [st] else l.token
            again quoted esc { l with token := t ++ [x], state := some esc }
        -- `:216-265`
        else if st == 97 || st == 99 then
          match n with
          | none => emit { l with state := none }
          | some x =>
            if c.whitespace.contains x then
              dbg (c.debug.ge 2) (toCps "shlex: I see whitespace in word state") l
                fun l => emitOr { l with state := some 32 }
            else if c.commenters.contains x then
              match l.src.readline with
              | .error e => (l, .error e)
              | .ok s =>
                let l := { l with src := s, lineno := l.lineno + 1 }
                if c.posix then emitOr { l with state := some 32 } else again quoted esc l
            else if st == 99 then
              if c.punct.contains x then again quoted esc { l with token := l.token ++ [x] }
              else
                let l := if c.whitespace.contains x then l else { l with chars := l.chars ++ [x] }
                emit { l with state := some 32 }
            else if c.posix && c.quotes.contains x then again quoted esc { l with state := some x }
            else if c.posix && c.escape.contains x then again quoted 97 { l with state := some x }
            else if c.wordchars.contains x || c.quotes.contains x ||
                (c.whitespaceSplit && !c.punct.contains x) then
              again quoted esc { l with token := l.token ++ [x] }
            else
              let l := if !c.punct.isEmpty then { l with chars := l.chars ++ [x] }
                else { l with pushback := [x] :: l.pushback }
              dbg (c.debug.ge 2) (toCps "shlex: I see punctuation in word state") l
                fun l => emitOr { l with state := some 32 }
        else again quoted esc l

/-- One turn of the `while True` of `read_token`, `Lib/shlex.py:139-265`, with `nextchar` read:
`lineno += 1` for a newline (`:139-140`), the trace at `debug >= 3` (`:141-143`), then `disp`. -/
def step (c : Cfg) (again : Bool → Nat → Lx → Lx × Py (Option (List Nat))) (quoted : Bool) (esc : Nat)
    (l0 : Lx) (n : Option Nat) : Lx × Py (Option (List Nat)) :=
  let l := if n == some 10 then { l0 with lineno := l0.lineno + 1 } else l0
  dbg (c.debug.ge 3) (traceLine l.state n) l (disp c again quoted esc n)

/-- `read_token`, `Lib/shlex.py:131-275`, from the top of the `while True` (`:135-138` read
`nextchar`). The lexer comes back with the result, on an exception too. -/
def readToken (c : Cfg) : (fuel : Nat) → (quoted : Bool) → (esc : Nat) → Lx → Lx × Py (Option (List Nat))
  | 0, _, _, l => (l, .error .modelFuel)
  | fuel + 1, quoted, esc, l =>
    if !c.punct.isEmpty && !l.chars.isEmpty then
      step c (readToken c fuel) quoted esc { l with chars := l.chars.dropLast } l.chars.getLast?
    else
      match l.src.read1 with
      | .error e => (l, .error e)
      | .ok (s, n) => step c (readToken c fuel) quoted esc { l with src := s } n

/-- `wordchars` by mode. -/
def wordcharsOf (posix : Bool) : List Nat :=
  toCps "abcdfeghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_" ++
    (if posix then toCps "ßàáâãäåæçèéêëìíîïðñòóôõöøùúûüýþÿÀÁÂÃÄÅÆÇÈÉÊËÌÍÎÏÐÑÒÓÔÕÖØÙÚÛÜÝÞ" else [])

/-- What `shlex.__init__` sets, `Lib/shlex.py:29-64`, with `punctuation_chars` already reduced to a string by `Lib/shlex.py:52-56`. -/
def defaults (posix : Bool) (punct : List Nat) : Cfg :=
  let w := wordcharsOf posix
  let w := if punct.isEmpty then w else (w ++ toCps "~-./*?=").filter (!punct.contains ·)
  { posix, commenters := [35], wordchars := w, whitespace := [32, 9, 13, 10], whitespaceSplit := false,
    quotes := [39, 34], escape := [92], escapedquotes := [34], punct }

/-- The bytes `quote` leaves unquoted, `Lib/shlex.py:329-333`: `s.isascii()` and every character in `safe_chars`. -/
def safeChar (c : Nat) : Bool :=
  (48 ≤ c && c ≤ 58) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) ||
    c == 37 || c == 43 || c == 44 || c == 45 || c == 46 || c == 47 || c == 61 || c == 64 || c == 95

/-- What `quote` is given. -/
inductive QArg where
  | str (s : List Nat)
  /-- Another object: its class, and what `__bool__` does. -/
  | other (cls : String) (truth : Py Bool)
  deriving Repr, Inhabited

/-- `s.replace("'", "'\"'\"'")`. -/
def quoteBody (s : List Nat) : List Nat :=
  s.flatMap fun c => if c == 39 then [39, 34, 39, 34, 39] else [c]

/-- `quote`, `Lib/shlex.py:320-338`, on a `str`: `''` for the empty string (`:322-323`), the string
itself when it is ASCII and every character is in `safe_chars` (`:329-334`), and otherwise the string
in single quotes with each `'` written `'"'"'` (`:338`). -/
def quoteS (s : List Nat) : List Nat :=
  if s.isEmpty then [39, 39]
  else if s.all safeChar then s
  else 39 :: quoteBody s ++ [39]

/-- `quote`: `if not s` comes before the type check, so any false object is `''`. -/
def quote : QArg → Py (List Nat)
  | .str s => .ok (quoteS s)
  | .other cls t =>
    match t with
    | .error e => .error e
    | .ok false => .ok [39, 39]
    | .ok true => .error (.typeError s!"expected string object, got '{cls}'")

/-- `join` of a list of `str`, `Lib/shlex.py:315-317`. -/
def joinS (args : List (List Nat)) : List Nat := List.intercalate [32] (args.map quoteS)

/-- `join(split_command)`, `Lib/shlex.py:315-317`: `split_command` is an iterable that yields
`items` and then stops, or raises `stop`. `str.join` makes a list of the generator first, so each
item is quoted in order (`quote`'s error raised), then the iteration's own error is raised, and
then the quoted items are joined with `' '`. -/
def join (items : List QArg) (stop : Option PyExc) : Py (List Nat) :=
  match items.mapM quote with
  | .error e => .error e
  | .ok qs =>
    match stop with
    | some e => .error e
    | none => .ok (List.intercalate [32] qs)

end PyLean.TextLibs.Shlex
