import PyLean.TextLibs.Em.DecHeadW

/-! `Header.encode` (Lib/email/header.py:318-396) on actual chunks, with `_normalize` (:398-414), `_ValueFormatter` (:417-542), `_Accumulator` (:545-582) and `Charset.header_encode_lines` (Lib/email/charset.py:337-396) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Enc

open PyLean PyLean.TextLibs.Em PyLean.TextLibs.Em.Dec
open PyLean.UnicodeObj (isSpace isLinebreak)

/-! ### The body -/
/-- What the function reads of a Charset: `str(c)`, `get_output_charset()`, `output_codec or 'us-ascii'`, header_encoding (None, QP = 1, BASE64 = 2, SHORTEST = 3), the exception of `_encode` for a text and the codec, the bytes that it gives, and the bytes for the output charset. A text that can be encoded has no part that cannot, so an exception comes from the first `_encode`, that of the whole line, or not at all. -/
structure Cset where
  name : Str
  out : Str
  codec : Str
  henc : Option Nat
  bad : Str → Option PyExc
  enc : Str → List Nat
  encOut : Str → List Nat
def ascii : Str := [117, 115, 45, 97, 115, 99, 105, 105]
abbrev Chunk := Str × Cset
/-- `SPACE.join(l)` -/
def spaced : List Str → Str
  | [] => []
  | [a] => a
  | a :: l => a ++ 32 :: spaced l
/-- `_normalize`: last_chunk, last_charset, and the chunks to come -/
def normGo (part : List Str) (last : Cset) : List Chunk → List Chunk
  | [] => [(spaced part, last)]
  | (s, c) :: r => if c.name = last.name then normGo (part ++ [s]) last r else (spaced part, last) :: normGo [s] c r
def normalize : List Chunk → List Chunk
  | [] => []
  | (s, c) :: r => normGo [s] c r
/-- `_ValueFormatter`: _lines, _current_line and its _initial_size -/
structure Fmt where
  lines : List Str := []
  cur : List (Str × Str) := []
  init : Nat := 0
  deriving DecidableEq, Repr
/-- _maxlen, _continuation_ws, _splitchars -/
structure Conf where
  maxlen : Int
  ws : Str
  splits : Str
def curT (c : List (Str × Str)) : Str := c.flatMap fun p => p.1 ++ p.2
def Fmt.len (s : Fmt) : Nat := s.init + (curT s.cur).length
/-- `newline()` -/
def Fmt.newline (s : Fmt) : Fmt :=
  let cur := if s.cur.getLast? = some ([32], []) then s.cur.dropLast else s.cur
  let t := curT cur
  if s.init + t.length > 0 then
    if s.init = 0 ∧ (cur = [] ∨ isSpaceT t = true) ∧ s.lines ≠ [] then ⟨s.lines.dropLast ++ [s.lines.getLast?.getD [] ++ t], [], 0⟩
    else ⟨s.lines ++ [t], [], 0⟩
  else ⟨s.lines, [], 0⟩
def Fmt.push (s : Fmt) (w t : Str) : Fmt := { s with cur := s.cur ++ [(w, t)] }
/-- The two tests of the inner loop (:519-526) -/
def isPoint (cur : List (Str × Str)) (ch i : Nat) : Bool :=
  (isSpace ch && ((cur.getD i ([], [])).1.head? == some ch)) || ((cur.getD (i - 1) ([], [])).2.getLast? == some ch)
/-- `for i in range(n, 0, -1)` -/
def lastPoint (cur : List (Str × Str)) (ch : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if isPoint cur ch (n + 1) then some (n + 1) else lastPoint cur ch n
def splitAt? (cur : List (Str × Str)) : Str → Option Nat
  | [] => none
  | ch :: r => match lastPoint cur ch (cur.length - 1) with
    | some i => some i
    | none => splitAt? cur r
/-- `_append_chunk` -/
def append (k : Conf) (s : Fmt) (w t : Str) : Fmt :=
  let s1 := s.push w t
  if (s1.len : Int) > k.maxlen then
    match splitAt? s1.cur k.splits with
    | some i => ⟨s1.lines ++ [curT (s1.cur.take i)], s1.cur.drop i, 0⟩
    | none => if s.init > 0 then s.newline.push (if w = [] then [32] else w) t else s.push w t
  else s1
def isF (c : Nat) : Bool := c == 32 || c == 9
/-- `re.split("([ \t]+)", t)` as pairs, without an empty first text (:505-509); n is above the length -/
def pieces : Nat → Str → List (Str × Str)
  | 0, _ => []
  | n + 1, t => if t = [] then [] else
    let w := t.takeWhile isF
    let r := t.drop w.length
    let p := r.takeWhile (!isF ·)
    (w, p) :: pieces n (r.drop p.length)
def asciiSplit (k : Conf) (s : Fmt) (w t : Str) : Fmt := (pieces ((w ++ t).length + 1) (w ++ t)).foldl (fun s q => append k s q.1 q.2) s
/-- `_get_encoder(b)`: True for quoprimime -/
def useQ (c : Cset) (b : List Nat) : Bool := if c.henc = some 2 then false else if c.henc = some 1 then true else !((b.length + 2) / 3 * 4 < (transT headCh b).length)
def hLen (q : Bool) (b : List Nat) : Nat := if q then (transT headCh b).length else (b.length + 2) / 3 * 4
/-- The loop over the characters: the texts of the lines; line j may have `room j` -/
def fill (size : Str → Nat) (room : Nat → Int) : Nat → Str → Str → List Str
  | _, cur, [] => [cur]
  | j, cur, c :: r => if (size (cur ++ [c]) : Int) > room j then cur :: fill size room (j + 1) [c] r else fill size room j (cur ++ [c]) r
/-- `header_encode`, which has no chrome for no bytes -/
def word (q : Bool) (codec : Str) (b : List Nat) : Str := if b = [] then [] else wordOf q codec b
/-- None for a first line that takes nothing (:383-384) -/
def wordsOf (mk : Str → Str) : List Str → List (Option Str)
  | [] :: a :: r => none :: (a :: r).map fun x => some (mk x)
  | l => l.map fun x => some (mk x)
def roomOf (k : Conf) (s : Fmt) (c : Cset) (j : Nat) : Int := k.maxlen - (if j = 0 then s.len else k.ws.length : Nat) - (c.out.length + 7 : Nat)
/-- `header_encode_lines(t, _maxlengths())` -/
def encodeLines (k : Conf) (s : Fmt) (c : Cset) (t : Str) : List (Option Str) :=
  let q := useQ c (c.enc t)
  wordsOf (fun x => word q c.codec (c.enc x)) (fill (fun x => hLen q (c.encOut x)) (roomOf k s c) 0 [] t)
/-- `feed` -/
def feed (k : Conf) (s : Fmt) (w t : Str) (c : Cset) : Except PyExc Fmt :=
  if c.henc = none then .ok (asciiSplit k s w t) else
  match c.bad t with
  | some e => .error e
  | none => .ok <| match encodeLines k s c t with
  | [] => s
  | first :: rest =>
    let s := match first with | some x => append k s w x | none => s
    match rest.getLast? with
    | none => s
    | some last => let s := s.newline.push k.ws (last.getD [])
                   { s with lines := s.lines ++ rest.dropLast.map fun x => k.ws ++ x.getD [] }
def nonctext (c : Nat) : Bool := isSpace c || c == 40 || c == 41 || c == 92
def begins (t : Str) : Bool := (t.head?.map nonctext).getD false
def ends (t : Str) : Bool := (t.getLast?.map nonctext).getD false
def laterLine (k : Conf) (c : Cset) (s : Fmt) (line : Str) : Except PyExc Fmt :=
  let s := s.newline
  if c.henc.isSome then feed k s k.ws (32 :: Email.lstrip line) c
  else let sl := Email.lstrip line; feed k s (line.take (line.length - sl.length)) sl c
/-- One turn of the loop over the chunks; `last` is lastcs and lastspace, None on the first turn, when hasspace is None -/
def chunkStep (k : Conf) (last : Option (Str × Bool)) (s : Fmt) (q : Chunk) : Except PyExc Fmt := do
  let s := match last with
    | none => s
    | some (cs, sp) =>
      if cs ≠ ascii then (if begins q.1 = false ∨ q.2.name ≠ ascii then s.push [32] [] else s)
      else if q.2.name ≠ ascii ∧ sp = false then s.push [32] [] else s
  let ls := linesT q.1
  let s ← feed k s [] (ls.headD []) q.2
  let s ← ls.tail.foldlM (laterLine k q.2) s
  return if ls.length > 1 then s.newline else s
def chunkLoop (k : Conf) : Option (Str × Bool) → Fmt → List Chunk → Except PyExc Fmt
  | _, s, [] => .ok s
  | last, s, q :: r => do chunkLoop k (some (q.2.name, ends q.1)) (← chunkStep k last s q) r
/-- `linesep.join(l)` -/
def joinT (sep : Str) : List Str → Str
  | [] => []
  | [a] => a
  | a :: l => a ++ sep ++ joinT sep l
/-- `_embedded_header.search(v)`, the pattern `\n[^ \t]+:` -/
def nameAt : Str → Bool
  | [] => false
  | d :: u => !isF d && (u.takeWhile (!isF ·)).contains 58
def embedded : Str → Bool
  | [] => false
  | c :: t => (c == 10 && nameAt t) || embedded t
structure Args where
  chunks : List Chunk
  headerlen : Nat
  ownMax : Int
  ws : Str
  splits : Str
  maxlinelen : Option Int
  linesep : Str
/-- The HeaderParseError with the text that it shows, or the exception of `_encode` -/
inductive Err | embedded (v : Str) | codec (e : PyExc)
/-- The chunks that the header has afterwards, and the value or the exception -/
abbrev Res := List Chunk × Except Err Str
def confOf (a : Args) : Conf := ⟨(let m := a.maxlinelen.getD a.ownMax; if m = 0 then 1000000 else m), a.ws, a.splits⟩
def headerEncode (a : Args) : Res :=
  let cs := normalize a.chunks
  (cs, match chunkLoop (confOf a) none ⟨[], [], a.headerlen⟩ cs with
    | .error e => .error (.codec e)
    | .ok s =>
      let s := if cs = [] then s else s.push [32] []
      let v := joinT a.linesep s.newline.lines
      if embedded v = true then .error (.embedded v) else .ok v)
end PyLean.TextLibs.Em.Enc
