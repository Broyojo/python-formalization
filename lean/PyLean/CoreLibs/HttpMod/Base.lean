import PyLean.CoreLibs.Cli.Steps
import PyLean.UnicodeObj.TextCase

/-!
Lib/http/client.py, CPython 3.15.2: the outside, and texts.

A socket, its file, an SSL context, a body, a parsed header block are objects of any type `U`. What they do is any function of the state outside: it may
raise, give less or more than was asked for, end early, and answer differently the next time. They do not change the response or the connection themselves.
-/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli

/-- `bytes`; the module never looks at the size of an item. -/
abbrev Bytes := List Nat

/-- An exception: IncompleteRead(partial, expected); BadStatusLine(line); the RemoteDisconnected of `_read_status`; another one by its class and text; one of the outside. -/
inductive Exc (U : Type) where
  | incomplete (part : Bytes) (expected : Option Int)
  | badStatus (line : PStr)
  | remote
  | py (cls : String) (msg : PStr)
  | user (u : U)
  deriving DecidableEq, Repr

/-- A value of a caller: None, bytes, a str, an int, or another object. -/
inductive V (U : Type) where
  | none | bytes (b : Bytes) | str (s : PStr) | int (n : Int) | other (u : U)
  deriving DecidableEq, Repr, Inhabited

abbrev Op (ω U α : Type) := ω → Except (Exc U) α × ω

/-- Everything outside, and the constants of the module. -/
structure World (ω U : Type) where
  /-- `_MAXLINE`, `_MAXHEADERS`, `_MAXINTERIMRESPONSES`, `_MIN_READ_BUF_SIZE`: 65536, 100, 100, 1 << 20. -/
  maxLine : Nat := 65536
  maxHeaders : Nat := 100
  maxInterim : Nat := 100
  minBuf : Nat := 1048576
  /-- The bound of the loops of the model that the source does not bound. -/
  fuel : Nat
  /-- `isinstance(e, C)` for an exception of the outside; `e.errno == errno.ENOPROTOOPT`. -/
  isA : U → String → Bool
  noProto : Exc U → Bool
  /-- `print(text)`; `sys.audit(event, self, ...)`. -/
  print : PStr → Op ω U Unit
  auditConnect : PStr → Int → Op ω U Unit
  auditSend : V U → Op ω U Unit
  /-- The file: `f.readline(n)`, `f.read(n)` with none for `f.read()`, `f.read1(n)`, `f.peek(n)`, `f.flush()`, `f.close()`, `f.fileno()`; `f.readinto(b)` for a `b` of this length: the bytes that it writes from the start of `b`, and the number it gives. -/
  readline : U → Int → Op ω U Bytes
  read : U → Option Int → Op ω U Bytes
  read1 : U → Int → Op ω U Bytes
  peek : U → Int → Op ω U Bytes
  readinto : U → Nat → Op ω U (Bytes × Int)
  flush : U → Op ω U Unit
  close : U → Op ω U Unit
  fileno : U → Op ω U Int
  /-- `email.parser.Parser(_class=_class).parsestr(text)`; `h.get(name)`, `h.get_all(name)`, `h.items()` of what it gives. -/
  parse : PStr → Op ω U U
  hget : U → PStr → Op ω U (Option PStr)
  hall : U → PStr → Op ω U (Option (List PStr))
  hitems : U → Op ω U (List (PStr × PStr))
  /-- The socket: `socket.create_connection((host, port), timeout, source_address)`, `s.setsockopt(IPPROTO_TCP, TCP_NODELAY, 1)`, `s.makefile("rb")`, `s.sendall(data)`. -/
  create : PStr → Int → V U → V U → Op ω U U
  nodelay : U → Op ω U Unit
  makefile : U → Op ω U U
  sendall : U → V U → Op ω U Unit
  /-- `ssl._create_default_https_context()`, `c.set_alpn_protocols(['http/1.1'])`, `c.post_handshake_auth is not None`, `c.post_handshake_auth = True`, `c.wrap_socket(s, server_hostname=name)`. -/
  context : Op ω U U
  alpn : U → Op ω U Unit
  hasPha : U → Op ω U Bool
  setPha : U → Op ω U Unit
  wrap : U → U → PStr → Op ω U U
  /-- `s.encode("idna")`, `urlsplit(url)[1]`, `b.decode()`. -/
  idna : PStr → Op ω U Bytes
  netloc : PStr → Op ω U PStr
  utf8 : Bytes → Op ω U PStr
  /-- An object that is no None, bytes, str or int: `hasattr(o, 'read')`, `isinstance(o, io.TextIOBase)`, `memoryview(o).nbytes` with none for a TypeError, `isinstance(o, Iterable)`, `hasattr(o, 'encode')`; its items if it is a tuple. -/
  hasRead : U → Bool
  isText : U → Bool
  nbytes : U → Option Nat
  iterable : U → Bool
  hasEncode : U → Bool
  tuple : U → Option (List (V U))
  /-- `bool(o)`, `len(o)`, `b'' + o`, `o.encode(codec)`, `o.read(n)`, `repr(o)`, `str(o)`, `repr(type(o))`. -/
  truth : U → Op ω U Bool
  len : U → Op ω U Nat
  raw : U → Op ω U Bytes
  encode : U → String → Op ω U (V U)
  readBody : U → V U → Op ω U (V U)
  repr : U → Op ω U PStr
  str : U → Op ω U PStr
  typeRepr : U → PStr
  /-- `iter(v)`, and `next(it)`, with none at the end. -/
  iter : V U → Op ω U U
  next : U → Op ω U (Option (V U))

section
variable {ω U : Type} (W : World ω U)

/-- The classes above a class of exceptions that this module makes or names. -/
def above : String → List String
  | "UnicodeEncodeError" | "UnicodeDecodeError" => ["ValueError"]
  | "ConnectionResetError" | "ConnectionRefusedError" | "BrokenPipeError" | "ConnectionAbortedError" => ["ConnectionError", "OSError"]
  | "ConnectionError" | "TimeoutError" => ["OSError"]
  | _ => []
/-- `isinstance(e, C)`. -/
def isExc (e : Exc U) (c : String) : Bool := match e with
  | .incomplete .. => c = "IncompleteRead"
  | .badStatus _ => false
  | .remote => c = "ConnectionError" || c = "OSError"
  | .py k _ => k = c || (above k).contains c
  | .user u => W.isA u c
end

/-! ### Texts -/

/-- `repr(b)`. -/
def brepr (b : Bytes) : PStr :=
  let q : Nat := if 39 ∈ b ∧ 34 ∉ b then 34 else 39
  let hex (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
  let one (c : Nat) : List Nat :=
    if c = q ∨ c = 92 then [92, c] else if c = 9 then [92, 116] else if c = 10 then [92, 110] else if c = 13 then [92, 114]
    else if c < 32 ∨ 127 ≤ c then [92, 120, hex (c / 16), hex (c % 16)] else [c]
  98 :: q :: b.flatMap one ++ [q]
def repr (s : PStr) : PStr := UnicodeObj.unicodeRepr s
def lower (s : PStr) : PStr := (UnicodeObj.doLower s).res
def upper (s : PStr) : PStr := (UnicodeObj.doUpper s).res
def intText (n : Int) : PStr := cs (toString n)
/-- `'%X' % n`. -/
def hexText (n : Nat) : PStr := (Nat.toDigits 16 n).map fun c => c.toUpper.toNat
def join (sep : PStr) : List PStr → PStr
  | [] => [] | [x] => x | x :: l => x ++ sep ++ join sep l
/-- White space of a str of Latin-1, as `split` and `strip` take it. -/
def isWs (c : Nat) : Bool := (9 ≤ c && c ≤ 13) || (28 ≤ c && c ≤ 32) || c = 133 || c = 160
def stripBy (p : Nat → Bool) (s : PStr) : PStr := ((s.dropWhile p).reverse.dropWhile p).reverse
/-- `s in t`. -/
def isIn (s : PStr) : PStr → Bool
  | [] => s.isEmpty
  | c :: t => s.isPrefixOf (c :: t) || isIn s t
/-- `line.split(None, k)`: at most `k` words, and the rest without the white space before it. -/
def words : Nat → PStr → List PStr
  | 0, s => let r := s.dropWhile isWs; if r = [] then [] else [r]
  | k + 1, s => let r := s.dropWhile isWs; if r = [] then [] else r.takeWhile (fun c => !isWs c) :: words k (r.dropWhile fun c => !isWs c)

/-- White space of ASCII, as `int()` takes it. -/
def asciiWs (c : Nat) : Bool := (9 ≤ c && c ≤ 13) || c = 32
def digitVal (c : Nat) : Nat := if 48 ≤ c ∧ c ≤ 57 then c - 48 else if 97 ≤ c ∧ c ≤ 122 then c - 87 else if 65 ≤ c ∧ c ≤ 90 then c - 55 else 99
/-- The digits of a number, with single `_` between them; `last` says that a digit was the last character. -/
def digits (base : Nat) : Bool → Nat → PStr → Option Nat
  | last, n, [] => if last then some n else none
  | last, n, c :: l => if c = 95 then (if last then digits base false n l else none) else if digitVal c < base then digits base true (n * base + digitVal c) l else none
/-- `0x` in front, with at most one `_` after it. -/
def noPrefix (base : Nat) (s : PStr) : PStr := match s with
  | 48 :: x :: l => if base = 16 ∧ (x = 120 ∨ x = 88) then (match l with | 95 :: l => l | l => l) else s
  | s => s
/-- Whether there is a '-', and what follows the sign. -/
def signOf (s : PStr) : Bool × PStr := match s with | 43 :: l => (false, l) | 45 :: l => (true, l) | l => (false, l)
/-- `int(s, base)` for ASCII, with none for the ValueError. More than 4300 digits are one, for base 10. -/
def intOf (base : Nat) (s : PStr) : Option Int :=
  let s := stripBy asciiWs s
  let q := signOf s
  let s := noPrefix base q.2
  if base = 10 ∧ 4300 < (s.filter (· ≠ 95)).length then none else (digits base false 0 s).map fun n => if q.1 then -(n : Int) else n
/-- `int(s)` of a str: a character beyond ASCII counts as its decimal digit or as white space. -/
def intOfStr (s : PStr) : Option Int := intOf 10 (if s.all (· < 128) then s else UnicodeObj.transformDecimalAndSpace s)

/-- The text of the UnicodeEncodeError for the characters `i` to `j - 1` of `s`. -/
def encText (codec : String) (s : PStr) (i j : Nat) (reason : PStr) : PStr :=
  let hex (w n : Nat) : PStr := (List.range w).reverse.map fun k => let d := n / 16 ^ k % 16; if d < 10 then 48 + d else 87 + d
  let c := s.getD i 0
  if j = i + 1 then cs "'" ++ cs codec ++ cs "' codec can't encode character '" ++ (if c ≤ 255 then cs "\\x" ++ hex 2 c else if c ≤ 65535 then cs "\\u" ++ hex 4 c else cs "\\U" ++ hex 8 c) ++ cs "' in position " ++ intText i ++ cs ": " ++ reason
  else cs "'" ++ cs codec ++ cs "' codec can't encode characters in position " ++ intText i ++ cs "-" ++ intText (j - 1) ++ cs ": " ++ reason
/-- The first run of characters that `codec` with this many characters cannot encode: its start and end. -/
def badRun (limit : Nat) (s : PStr) : Option (Nat × Nat) :=
  let r := s.dropWhile (· < limit)
  if r = [] then none else some (s.length - r.length, s.length - r.length + (r.takeWhile fun c => !(c < limit)).length)
/-- `s.encode('ascii')` and `s.encode('latin-1')`, as an exception or bytes. -/
def encodeAs {U : Type} (codec : String) (limit : Nat) (s : PStr) : Except (Exc U) Bytes := match badRun limit s with
  | none => .ok s
  | some (i, j) => .error (.py "UnicodeEncodeError" (encText codec s i j (cs "ordinal not in range(" ++ intText limit ++ cs ")")))
def ascii {U : Type} : PStr → Except (Exc U) Bytes := encodeAs "ascii" 128
def latin1 {U : Type} : PStr → Except (Exc U) Bytes := encodeAs "latin-1" 256

/-! ### Steps -/

/-- What `_encode` and the methods of a connection or a response run on: a state that has the outside in it. -/
class HasExt (σ : Type) (ω : outParam Type) where
  ext : σ → ω
  setExt : ω → σ → σ

section
variable {ω U σ α β : Type}

def errH (c : String) (t : PStr) : XM (Exc U) σ α := raise (.py c t)
def getH : XM (Exc U) σ σ := fun s => (.ok s, s)
def setH (f : σ → σ) : XM (Exc U) σ Unit := fun s => (.ok (), f s)
/-- A call of something outside. -/
def call [HasExt σ ω] (f : Op ω U α) : XM (Exc U) σ α := fun s => ((f (HasExt.ext s)).1, HasExt.setExt (f (HasExt.ext s)).2 s)
/-- A computation without the outside. -/
def lift (r : Except (Exc U) α) : XM (Exc U) σ α := fun s => (r, s)

theorem then_getH (s : σ) (R : Out (Exc U) σ β) (k : σ → σ → Prop) : Then ((getH : XM (Exc U) σ σ) s) R k ↔ k s s := then_ok s s R k
theorem then_setH (f : σ → σ) (s : σ) (R : Out (Exc U) σ β) (k : Unit → σ → Prop) : Then ((setH f : XM (Exc U) σ Unit) s) R k ↔ k () (f s) := then_ok () (f s) R k
theorem then_errH (c : String) (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : α → σ → Prop) : Then ((errH c t : XM (Exc U) σ α) s) R k ↔ R = (.error (.py c t), s) := then_raise _ s R k
theorem then_lift_ok (a : α) (s : σ) (R : Out (Exc U) σ β) (k : α → σ → Prop) : Then ((lift (.ok a) : XM (Exc U) σ α) s) R k ↔ k a s := then_ok a s R k
theorem then_lift_error (e : Exc U) (s : σ) (R : Out (Exc U) σ β) (k : α → σ → Prop) : Then ((lift (.error e) : XM (Exc U) σ α) s) R k ↔ R = (.error e, s) := then_error e s R k
end
macro "stepsH" : tactic => `(tactic| simp only [then_bind, then_ite, then_pure, then_getH, then_setH, then_raise, then_errH, then_lift_ok, then_lift_error])

/-! ### Rows -/

/-- For every argument and state, the statement holds of the outcome of `m` and of no other. -/
def ValH {E σ ι α : Type} (S : ι → σ → Out E σ α → (α → σ → Prop) → Prop) (m : ι → XM E σ α) : Prop := ∀ i s R, (S i s R fun v s => R = (.ok v, s)) ↔ R = m i s
theorem valH {E σ ι α : Type} {S : ι → σ → Out E σ α → (α → σ → Prop) → Prop} {m : ι → XM E σ α} (h : ∀ i s R k, S i s R k ↔ Then (m i s) R k) : ValH S m := fun i s R => (h i s R _).trans (then_last ..)
/-- A function with another outcome somewhere does not satisfy the statement. -/
theorem noH {E σ ι α τ : Type} {S : ι → σ → Out E σ α → (α → σ → Prop) → Prop} {m m' : ι → XM E σ α} (h : ValH S m) (i : ι) (s : σ) (f : Out E σ α → τ) (hn : f (m' i s) ≠ f (m i s)) : ¬ ValH S m' :=
  fun g => hn (congrArg f (((h i s (m' i s)).1 ((g i s (m' i s)).2 rfl))))

end PyLean.CoreLibs.HttpMod
