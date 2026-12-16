import PyLean.TextLibs.DifflibText
import PyLean.Binary64.Float

/-!
The rest of `Lib/difflib.py` (CPython 3.15.2): `_calculate_ratio` on ints, `IS_CHARACTER_JUNK` with
any `ws`, the range formatters on ints, `_mdiff`, and `HtmlDiff`.

A `str` is its code points (`Str`). Generators are run to their end: a `Gen` is what they yield, in
order, and how they end. The callbacks (`linejunk`, `charjunk`) are functions of their argument that
may raise, so nothing but the yielded values and the exception is observable, and running a chain of
generators to the end in sequence gives the same values and the same exception as Python's lazy
interleaving.

`HtmlDiff` is the record `HD` of the attributes its methods read: `_tabsize`, `_wrapcolumn`,
`_linejunk`, `_charjunk` and `_prefix` (absent until `_make_prefix`). The class attribute
`HtmlDiff._default_prefix` is the int `dp` that `_make_prefix` reads and bumps, threaded through.

Scope limits: `tabsize` an int or an object with no `__index__` (`TabArg`); `wrapcolumn` `None` or an
int; line lists of `str`; `fromdesc`/`todesc`/`charset` of type `str`; the codec of `make_file` is
taken to decode what it encoded (true of every text codec of the standard library);
memory exhaustion; and the depth at which Python's recursion limit stops `_split_line` (the model
raises `RecursionError` at the first repeated call, whose arguments repeat forever).
-/

namespace PyLean.TextLibs.Difflib

open PyLean PyLean.Binary64

/-! ### Generators and `str` helpers -/

/-- What a generator yields, and how it ends. -/
abbrev Gen (α : Type) := List α × Py Unit

/-- `x` then, if it ended normally, `y`. -/
def Gen.and {α : Type} (x y : Gen α) : Gen α :=
  match x.2 with
  | .error e => (x.1, .error e)
  | .ok () => (x.1 ++ y.1, y.2)

/-- `_MAX_STR_DIGITS_ERROR_FMT_TO_STR`, Objects/longobject.c:33, with the default limit 4300. -/
def strLimitMsg : String :=
  "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"

/-- The decimal digits of an int, with its sign. -/
def decS (n : Int) : Str := (if n < 0 then [45] else []) ++ (Nat.toDigits 10 n.natAbs).map Char.toNat

/-- `str(n)`, `'{}'.format(n)`, `'%d' % n` and `%r` on an int: `long_to_decimal_string_internal`
refuses more digits than `sys.get_int_max_str_digits()` (4300), the sign not counted
(Objects/longobject.c:2207-2216). -/
def intStr (n : Int) : Py Str :=
  if (Nat.toDigits 10 n.natAbs).length > 4300 then .error (.valueError strLimitMsg) else .ok (decS n)

/-- `s.replace(c, new)` for a one-character `c`. -/
def replace1 (c : Nat) (new : Str) (s : Str) : Str := s.flatMap fun x => if x = c then new else [x]

/-- `s.replace(o + p, new)` for a two-character `o + p`: left to right, without overlaps. -/
def replace2 (o p : Nat) (new : Str) : Str → Str
  | [] => []
  | [c] => [c]
  | c :: d :: r => if c = o ∧ d = p then new ++ replace2 o p new r else c :: replace2 o p new (d :: r)

/-- `s.rstrip('\n')`. -/
def rstripNL (s : Str) : Str := (s.reverse.dropWhile (· = 10)).reverse

/-! ### `_calculate_ratio` -/

/-- `_calculate_ratio(matches, length)`, `Lib/difflib.py:40-43`, on ints, which is what its callers
pass. `2.0 * matches` and `/ length` convert each int with `PyLong_AsDouble` (`float_mul`,
`float_div`), which raises `OverflowError` past `DBL_MAX`. -/
def calcRatioPy (m0 length : Int) : Py F64 :=
  if length ≠ 0 then do
    let m ← PyLong_AsDouble m0
    let x := F64.mul two m
    let l ← PyLong_AsDouble length
    return F64.div x l
  else .ok F64.one

/-! ### `IS_CHARACTER_JUNK` -/

/-- The left operand of `in`: a `str`, or an object of another type, by its `tp_name`. -/
inductive ChArg where
  | str (s : Str)
  | other (ty : String)

/-- The `ws` of `IS_CHARACTER_JUNK`: a `str`, or any other container, by its `in` test (its
`__contains__`, or the iteration `in` falls back to), which may raise. -/
inductive WsArg where
  | str (s : Str)
  | other (contains : ChArg → Py Bool)

/-- The longest prefix of `l` whose UTF-8 encoding fits in `n` bytes. -/
def cutUtf8 : Nat → List Char → List Char
  | _, [] => []
  | n, c :: r => if c.utf8Size ≤ n then c :: cutUtf8 (n - c.utf8Size) r else []

/-- `IS_CHARACTER_JUNK(ch, ws)`, `Lib/difflib.py:1067-1083`: `ch in ws`. On a `str`, `in` is
`PyUnicode_Contains` (Objects/unicodeobject.c:11298-11310): a substring test, after a type check
whose message is `%.100s` of the type's `tp_name` (:11306-11308): `unicode_fromformat_write_utf8`
(:2623-2661) reads at most 100 bytes and drops a UTF-8 sequence cut at byte 100, so the name shown
is the longest prefix of whole characters whose UTF-8 fits in 100 bytes. -/
def isCharJunkPy (ch : ChArg) (ws : WsArg) : Py Bool :=
  match ws, ch with
  | .str w, .str c => .ok (decide (c <:+: w))
  | .str _, .other ty => .error (.typeError s!"'in <string>' requires string as left operand, not {String.ofList (cutUtf8 100 ty.toList)}")
  | .other f, c => f c

/-- The default `ws`, `" \t"`. -/
def wsDefault : WsArg := .str [32, 9]

/-! ### The range formatters -/

/-- `_format_range_unified(start, stop)`, `Lib/difflib.py:1090-1099`, on ints. -/
def fmtRangeUPy (start stop : Int) : Py Str :=
  let beginning := start + 1
  let length := stop - start
  if length = 1 then intStr beginning
  else
    let beginning := if length = 0 then beginning - 1 else beginning
    match intStr beginning with
    | .error e => .error e
    | .ok b =>
      match intStr length with
      | .error e => .error e
      | .ok l => .ok (b ++ [44] ++ l)

/-- `_format_range_context(start, stop)`, `Lib/difflib.py:1183-1192`, on ints. -/
def fmtRangeCPy (start stop : Int) : Py Str :=
  let beginning := start + 1
  let length := stop - start
  let beginning := if length = 0 then beginning - 1 else beginning
  if length ≤ 1 then intStr beginning
  else
    match intStr beginning with
    | .error e => .error e
    | .ok b =>
      match intStr (beginning + length - 1) with
      | .error e => .error e
      | .ok l => .ok (b ++ [44] ++ l)

/-! ### `_mdiff` -/

/-- A line number of `_mdiff` and `HtmlDiff`: an int, a `str` (`''` for a blank line, `'>'` for a
wrapped one), or `None`. -/
inductive LN where
  | int (n : Int)
  | str (s : Str)
  | none
  deriving DecidableEq, Repr

/-- `bool(line_num)`. -/
def LN.truthy : LN → Bool
  | .int n => n != 0
  | .str s => !s.isEmpty
  | .none => false

/-- `(line num, line text)`. -/
abbrev Side := LN × Str

/-- A triple `_mdiff` and `_line_wrapper` yield: from, to and the flag, each possibly `None`. -/
abbrev Item := Option Side × Option Side × Option Bool

/-- A `+`, `-` or `^`. -/
def isMk (c : Nat) : Bool := c == 43 || c == 45 || c == 94

/-- The matches of `change_re = re.compile(r'(\++|\-+|\^+)')` in the markers from position `pos` on, left
to right, as `(key, begin, end)`: a run of one of the three characters, as long as it goes; `cur` is the
run being read. -/
def runsGo : Str → Nat → Option (Nat × Nat) → List (Nat × Nat × Nat)
  | [], _, none => []
  | [], pos, some (k, b) => [(k, b, pos)]
  | c :: r, pos, some (k, b) =>
    if c = k then runsGo r (pos + 1) (some (k, b))
    else (k, b, pos) :: (if isMk c then runsGo r (pos + 1) (some (c, pos)) else runsGo r (pos + 1) none)
  | c :: r, pos, none => if isMk c then runsGo r (pos + 1) (some (c, pos)) else runsGo r (pos + 1) none

/-- `text = text[0:begin]+'\0'+key+text[begin:end]+'\1'+text[end:]`, `Lib/difflib.py:1443`. -/
def markOne (text : Str) (r : Nat × Nat × Nat) : Str :=
  text.take r.2.1 ++ [0, r.1] ++ sliceL text r.2.1 r.2.2 ++ [1] ++ text.drop r.2.2

/-- `num_lines[side] += 1`. -/
def bump (nl : Nat × Nat) (side : Bool) : Nat × Nat :=
  if side then (nl.1, nl.2 + 1) else (nl.1 + 1, nl.2)

def numOf (nl : Nat × Nat) (side : Bool) : Nat := if side then nl.2 else nl.1

/-- `_make_line(lines, format_key, side)`, `Lib/difflib.py:1403-1457`: the line, what is left of
`lines`, and the counters `num_lines`, the default list shared by the calls of one `_mdiff`. Every
call has at least as many lines as it pops (the look-ahead holds four). -/
def makeLine (lines : List Str) (key : Option Nat) (side : Bool) (nl : Nat × Nat) :
    Side × List Str × (Nat × Nat) :=
  let nl := bump nl side
  let num : LN := .int (numOf nl side)
  match key with
  | none => ((num, (lines.headD []).drop 2), lines.tail, nl)
  | some k =>
    if k = 63 then
      let text := lines.headD []
      let markers := lines.tail.headD []
      let text := (runsGo markers 0 none).reverse.foldl markOne text
      ((num, text.drop 2), lines.tail.tail, nl)
    else
      let text := (lines.headD []).drop 2
      let text := if text.isEmpty then [32] else text
      ((num, [0, k] ++ text ++ [1]), lines.tail, nl)

/-- `next(diff_lines_iterator, 'X')` over what `ndiff` yields, `rest`, and how it ends, `fin`. -/
def pull (rest : List Str) (fin : Py Unit) : Py (Str × List Str) :=
  match rest with
  | x :: r => .ok (x, r)
  | [] =>
    match fin with
    | .error e => .error e
    | .ok () => .ok ([88], [])

/-- `while len(lines) < 4: lines.append(next(diff_lines_iterator, 'X'))`, `Lib/difflib.py:1479-1480`. -/
def fill (fin : Py Unit) : Nat → List Str → List Str → Py (List Str × List Str)
  | 0, lines, rest => .ok (lines, rest)
  | k + 1, lines, rest =>
    if lines.length < 4 then
      match pull rest fin with
      | .error e => .error e
      | .ok (x, rest) => fill fin k (lines ++ [x]) rest
    else .ok (lines, rest)

/-- `s.startswith(p)`. -/
def sw (s : Str) (p : String) : Bool := (toStr p).isPrefixOf s

/-- A triple of `_line_iterator`. -/
abbrev LItem := Option Side × Option Side × Bool

/-- The catch-up loops, `Lib/difflib.py:1536-1541`. -/
def blanks (toy : Int) : List LItem :=
  if toy < 0 then List.replicate toy.natAbs (none, some (.str [], [10]), true)
  else List.replicate toy.toNat (some (.str [], [10]), none, true)

/-- `_line_iterator`, `Lib/difflib.py:1459-1545`: `lines` is the look-ahead, `rest` and `fin` what is
left of `ndiff`, `pend` and `toy` the two blank counts, `nl` the line counters, and `prev` the last
`from_line, to_line` the branches at :1500 and :1523 bound (an unmatched first character would
reuse them, or raise `UnboundLocalError` if there are none; `ndiff` never yields such a line). -/
def lineIter (fin : Py Unit) : (fuel : Nat) → (lines rest : List Str) → (pend toy : Int) → (nl : Nat × Nat) →
    Option (Option Side × Option Side) → Gen LItem
  | 0, _, _, _, _, _, _ => ([], .error .modelFuel)
  | fuel + 1, lines, rest, pend, toy, nl, prev =>
    match fill fin 4 lines rest with
    | .error e => ([], .error e)
    | .ok (lines, rest) =>
      let s := lines.map (·.headD 0)
      -- the catch-up of :1536-1545, then `yield from_line, to_line, True` and on
      let catchUp (toy : Int) (p : Option Side × Option Side) (lines : List Str) (pend : Int) (nl : Nat × Nat) : Gen LItem :=
        Gen.and (blanks toy ++ [(p.1, p.2, true)], .ok ()) (lineIter fin fuel lines rest pend 0 nl (some p))
      if sw s "X" then (blanks pend, .ok ())
      else if sw s "-?+?" then
        let (a, lines, nl) := makeLine lines (some 63) false nl
        let (b, lines, nl) := makeLine lines (some 63) true nl
        Gen.and ([(some a, some b, true)], .ok ()) (lineIter fin fuel lines rest pend toy nl prev)
      else if sw s "--++" then
        let (a, lines, nl) := makeLine lines (some 45) false nl
        Gen.and ([(some a, none, true)], .ok ()) (lineIter fin fuel lines rest (pend - 1) toy nl prev)
      else if sw s "--?+" || sw s "--+" || sw s "- " then
        let (a, lines, nl) := makeLine lines (some 45) false nl
        catchUp (pend - 1) (some a, none) lines 0 nl
      else if sw s "-+?" then
        let (a, lines, nl) := makeLine lines none false nl
        let (b, lines, nl) := makeLine lines (some 63) true nl
        Gen.and ([(some a, some b, true)], .ok ()) (lineIter fin fuel lines rest pend toy nl prev)
      else if sw s "-?+" then
        let (a, lines, nl) := makeLine lines (some 63) false nl
        let (b, lines, nl) := makeLine lines none true nl
        Gen.and ([(some a, some b, true)], .ok ()) (lineIter fin fuel lines rest pend toy nl prev)
      else if sw s "-" then
        let (a, lines, nl) := makeLine lines (some 45) false nl
        Gen.and ([(some a, none, true)], .ok ()) (lineIter fin fuel lines rest (pend - 1) toy nl prev)
      else if sw s "+--" then
        let (b, lines, nl) := makeLine lines (some 43) true nl
        Gen.and ([(none, some b, true)], .ok ()) (lineIter fin fuel lines rest (pend + 1) toy nl prev)
      else if sw s "+ " || sw s "+-" then
        let (b, lines, nl) := makeLine lines (some 43) true nl
        catchUp (pend + 1) (none, some b) lines 0 nl
      else if sw s "+" then
        let (b, lines, nl) := makeLine lines (some 43) true nl
        Gen.and ([(none, some b, true)], .ok ()) (lineIter fin fuel lines rest (pend + 1) toy nl prev)
      else if sw s " " then
        let (a, _, nl) := makeLine lines none false nl
        let (b, lines, nl) := makeLine lines none true nl
        Gen.and ([(some a, some b, false)], .ok ()) (lineIter fin fuel lines rest pend toy nl prev)
      else
        match prev with
        | none => (blanks toy, .error (.named "UnboundLocalError"
            "cannot access local variable 'from_line' where it is not associated with a value"))
        | some p => catchUp toy p lines pend nl

/-- A pair of `_line_pair_iterator`. -/
abbrev PItem := Side × Side × Bool

/-- `_line_pair_iterator`, `Lib/difflib.py:1547-1576`, after each `next(line_iterator)`: the queues
`fromlines`, `tolines`, and the pairs that leave them. -/
def pairDrain : List (Side × Bool) → List (Side × Bool) → List PItem × List (Side × Bool) × List (Side × Bool)
  | f :: fs, t :: ts =>
    let r := pairDrain fs ts
    ((f.1, t.1, f.2 || t.2) :: r.1, r.2)
  | fs, ts => ([], fs, ts)

def pairGo : List LItem → List (Side × Bool) → List (Side × Bool) → List PItem
  | [], _, _ => []
  | (f, t, d) :: r, fq, tq =>
    let fq := match f with | some x => fq ++ [(x, d)] | none => fq
    let tq := match t with | some x => tq ++ [(x, d)] | none => tq
    let x := pairDrain fq tq
    x.1 ++ pairGo r x.2.1 x.2.2

/-- `_line_pair_iterator` on the run of `_line_iterator`: lines left unpaired at the end are dropped. -/
def pairIter (g : Gen LItem) : Gen PItem := (pairGo g.1 [] [], g.2)

/-- `next(line_pair_iterator)` in the context loop. -/
def pullP (ps : List PItem) (fin : Py Unit) : Py (Option (PItem × List PItem)) :=
  match ps with
  | p :: r => .ok (some (p, r))
  | [] =>
    match fin with
    | .error e => .error e
    | .ok () => .ok none

def ofP (p : PItem) : Item := (some p.1, some p.2.1, some p.2.2)

/-- `contextLines[i] = ...` for `i = index % context`: `ZeroDivisionError` for `context == 0`, and an
`IndexError` for `context < 0`, whose list `[None]*context` is empty. -/
def ctxStore (ctx : Int) (buf : List (Option PItem)) (index : Nat) (p : PItem) : Py (List (Option PItem)) :=
  if ctx = 0 then .error (.zeroDivisionError "division by zero")
  else if ctx < 0 then .error (.indexError "list assignment index out of range")
  else .ok (buf.set (index % ctx.toNat) (some p))

/-- The tail of the context loop, `Lib/difflib.py:1616-1625`: `ltw` lines still to write. -/
def ctxAfter (ctx : Int) (fin : Py Unit) : (fuel : Nat) → List PItem → Int → Gen Item × Option (List PItem)
  | 0, _, _ => (([], .error .modelFuel), none)
  | fuel + 1, ps, ltw =>
    if ltw = 0 then (([], .ok ()), some ps)
    else
      match pullP ps fin with
      | .error e => (([], .error e), none)
      | .ok none => (([], .ok ()), none)
      | .ok (some (p, ps)) =>
        let ltw := if p.2.2 then ctx - 1 else ltw - 1
        let r := ctxAfter ctx fin fuel ps ltw
        ((ofP p :: r.1.1, r.1.2), r.2)

/-- `while(lines_to_write)` of `Lib/difflib.py:1610-1614`. -/
def ctxWrite (ctx : Int) (buf : List (Option PItem)) : Nat → Nat → Gen Item
  | 0, _ => ([], .ok ())
  | k + 1, index =>
    match buf[index % ctx.toNat]? with
    | some (some p) => Gen.and ([ofP p], .ok ()) (ctxWrite ctx buf k (index + 1))
    | _ => ([], .error .modelFuel)

/-- The collecting loop of `Lib/difflib.py:1594-1601`: the buffer, `index`, and what is left. -/
def ctxCollect (ctx : Int) (fin : Py Unit) : List PItem → List (Option PItem) → Nat →
    Py (Option (List (Option PItem) × Nat × List PItem))
  | ps, buf, index =>
    match ps with
    | [] =>
      match fin with
      | .error e => .error e
      | .ok () => .ok none
    | p :: r =>
      match ctxStore ctx buf index p with
      | .error e => .error e
      | .ok buf =>
        if p.2.2 then .ok (some (buf, index + 1, r))
        else ctxCollect ctx fin r buf (index + 1)

/-- The `else` of `Lib/difflib.py:1585-1628`, with `ctx` the incremented `context`. -/
def ctxLoop (ctx : Int) (fin : Py Unit) : (fuel : Nat) → List PItem → Gen Item
  | 0, _ => ([], .error .modelFuel)
  | fuel + 1, ps =>
    match ctxCollect ctx fin ps (List.replicate ctx.toNat none) 0 with
    | .error e => ([], .error e)
    | .ok none => ([], .ok ())
    | .ok (some (buf, index, ps)) =>
      let head : Gen Item :=
        if (index : Int) > ctx then Gen.and ([(none, none, none)], .ok ()) (ctxWrite ctx buf ctx.toNat index)
        else ctxWrite ctx buf index 0
      match head.2 with
      | .error e => (head.1, .error e)
      | .ok () =>
        let r := ctxAfter ctx fin (ps.length + 1) ps (ctx - 1)
        match r.2 with
        | none => (head.1 ++ r.1.1, r.1.2)
        | some ps => Gen.and (head.1 ++ r.1.1, r.1.2) (ctxLoop ctx fin fuel ps)

/-- `[None]*(context)`, `Lib/difflib.py:1593`, before anything is pulled: `sequence_repeat`
(Objects/abstract.c:1157-1173) refuses a count outside `Py_ssize_t` (`PyNumber_AsSsize_t` with
`OverflowError`), and `list_repeat_lock_held` (Objects/listobject.c:841-880) gives `MemoryError` for a
count past `PY_SSIZE_T_MAX / sizeof(PyObject *)`, which `list_new_prealloc` (:303-327) cannot allocate
(`PyMem_New`, Include/pymem.h:63-65). A count `<= 0` is the empty list. -/
def ctxAlloc (ctx : Int) : Py Unit :=
  if ctx > 9223372036854775807 ∨ ctx < -9223372036854775808 then
    .error (.overflowError "cannot fit 'int' into an index-sized integer")
  else if ctx > 1152921504606846975 then .error (.named "MemoryError" "")
  else .ok ()

/-- `_mdiff(fromlines, tolines, context, linejunk, charjunk)`, `Lib/difflib.py:1361-1628`, on top of
`ndiff` (`compareO`), for an int or `None` `context`. -/
def mdiff (fromlines tolines : List Str) (context : Option Int) (lj : Option (Str → Py Bool))
    (cj : Option (Nat → Py Bool)) : Gen Item :=
  let nd := compareO lj cj fromlines tolines
  let li := lineIter nd.2 (nd.1.length + 2) [] nd.1 0 0 (0, 0) none
  let pi := pairIter li
  match context with
  | none => (pi.1.map ofP, pi.2)
  | some c =>
    match ctxAlloc (c + 1) with
    | .error e => ([], .error e)
    | .ok () => ctxLoop (c + 1) pi.2 (pi.1.length + 1) pi.1

/-! ### `HtmlDiff` -/

/-- `tabsize`: an int, or an object of another type with no `__index__`, by its type name. -/
inductive TabArg where
  | int (n : Int)
  | other (ty : String)

/-- An `HtmlDiff` object: the attributes its methods read. -/
structure HD where
  tabsize : TabArg
  wrapcolumn : Option Int
  linejunk : Option (Str → Py Bool)
  charjunk : Option (Nat → Py Bool)
  /-- `self._prefix`, `[fromprefix, toprefix]`, set by `_make_prefix`. -/
  pfx : Option (Str × Str)

/-- `IS_CHARACTER_JUNK`, the default `charjunk`, on the one-character strings `ndiff` passes. -/
def charJunkDefault : Nat → Py Bool := fun c => .ok (isCharJunk c)

/-- `HtmlDiff.__init__`, `Lib/difflib.py:1740-1755`: the four arguments, stored as they are. -/
def hdInit (tabsize : TabArg) (wrapcolumn : Option Int) (linejunk : Option (Str → Py Bool))
    (charjunk : Option (Nat → Py Bool)) : HD :=
  { tabsize, wrapcolumn, linejunk, charjunk, pfx := none }

/-- `AttributeError` for `self._prefix` before `_make_prefix`. -/
def noPrefix : PyExc := .named "AttributeError" "'HtmlDiff' object has no attribute '_prefix'"

/-- `str.expandtabs(tabsize)` once `tabsize` is a C int, `Objects/unicodeobject.c:11609-11681`. -/
def expandGo (ts : Int) : Nat → Str → Str
  | _, [] => []
  | col, c :: r =>
    if c = 9 then
      if ts > 0 then
        let incr := ts.toNat - col % ts.toNat
        List.replicate incr 32 ++ expandGo ts (col + incr) r
      else expandGo ts col r
    else if c = 10 ∨ c = 13 then c :: expandGo ts 0 r
    else c :: expandGo ts (col + 1) r

/-- `'%.200s'` of a type's `tp_name` in `PyErr_Format`: `unicode_fromformat_write_utf8`
(Objects/unicodeobject.c:2623-2661) reads at most 200 bytes and drops an incomplete UTF-8 sequence at the
cut. -/
def tpName200 (ty : String) : String := String.ofList (cutUtf8 200 ty.toList)

/-- `str.expandtabs(tabsize)`: the argument goes through `PyLong_AsInt`
(Objects/clinic/unicodeobject.c.h:356-359), whose `_PyNumber_Index` refuses a non-integer with the type
name cut at 200 bytes (Objects/abstract.c:1419-1423). -/
def expandtabsPy (s : Str) : TabArg → Py Str
  | .other ty => .error (.typeError s!"'{tpName200 ty}' object cannot be interpreted as an integer")
  | .int n =>
    if n < -2147483648 ∨ n > 2147483647 then .error (.overflowError "Python int too large to convert to C int")
    else .ok (expandGo n 0 s)

/-- `expand_tabs`, `Lib/difflib.py:1794-1802`. -/
def expandTabsLine (ts : TabArg) (line : Str) : Py Str :=
  match expandtabsPy (replace1 32 [0] line) ts with
  | .error e => .error e
  | .ok l => .ok (rstripNL (replace1 0 [32] (replace1 32 [9] l)))

/-- `_tab_newline_replace`, `Lib/difflib.py:1784-1805`. -/
def tabNewlineReplace (h : HD) (fromlines tolines : List Str) : Py (List Str × List Str) :=
  match fromlines.mapM (expandTabsLine h.tabsize) with
  | .error e => .error e
  | .ok f =>
    match tolines.mapM (expandTabsLine h.tabsize) with
    | .error e => .error e
    | .ok t => .ok (f, t)

/-- The scan of `Lib/difflib.py:1830-1843`, from where it is: the characters it moves past, and
`mark` (`''` is `none`). -/
def scanL (max : Int) : Str → Nat → Option Nat → Py (Nat × Option Nat)
  | [], _, mark => .ok (0, mark)
  | c :: r, n, mark =>
    if (n : Int) < max then
      if c = 0 then
        match r with
        | [] => .error (.indexError "string index out of range")
        | m :: r' =>
          match scanL max r' n (some m) with
          | .error e => .error e
          | .ok p => .ok (p.1 + 2, p.2)
      else if c = 1 then
        match scanL max r n none with
        | .error e => .error e
        | .ok p => .ok (p.1 + 1, p.2)
      else
        match scanL max r (n + 1) mark with
        | .error e => .error e
        | .ok p => .ok (p.1 + 1, p.2)
    else .ok (0, mark)

def recursionErr : PyExc := .named "RecursionError" "maximum recursion depth exceeded"

/-- `_split_line(data_list, line_num, text)`, `Lib/difflib.py:1807-1860`: what it appends to
`data_list`, and how it ends. With no progress (`i == 0` and no mark, so `max <= 0`) the next call
has the same arguments forever: Python appends one more `('>', '')` per level until its recursion
limit, which the model replaces by the `RecursionError` at once. -/
def splitLine (wc : Option Int) : Nat → LN → Str → Gen Side
  | 0, _, _ => ([], .error .modelFuel)
  | fuel + 1, ln, text =>
    if !ln.truthy then ([(ln, text)], .ok ())
    else
      let size := text.length
      match wc with
      | none => ([], .error (.typeError "'<=' not supported between instances of 'int' and 'NoneType'"))
      | some max =>
        if (size : Int) ≤ max ∨ (size : Int) - (text.count 0 : Int) * 3 ≤ max then ([(ln, text)], .ok ())
        else
          match scanL max text 0 none with
          | .error e => ([], .error e)
          | .ok (i, mark) =>
            let line1 := text.take i
            let line2 := text.drop i
            let line1 := match mark with | some _ => line1 ++ [1] | none => line1
            let line2 := match mark with | some m => 0 :: m :: line2 | none => line2
            if i = 0 ∧ mark = none then ([(ln, line1)], .error recursionErr)
            else Gen.and ([(ln, line1)], .ok ()) (splitLine wc fuel (.str [62]) line2)

/-- `_split_line` as `_line_wrapper` calls it. -/
def splitTop (wc : Option Int) (ln : LN) (text : Str) : Gen Side := splitLine wc (text.length + 2) ln text

/-- The pairing loop of `Lib/difflib.py:1879-1888`. -/
def wrapPairs (flag : Option Bool) : List Side → List Side → List Item
  | f :: fs, t :: ts => (some f, some t, flag) :: wrapPairs flag fs ts
  | f :: fs, [] => (some f, some (.str [], [32]), flag) :: wrapPairs flag fs []
  | [], t :: ts => (some (.str [], [32]), some t, flag) :: wrapPairs flag [] ts
  | [], [] => []

/-- One triple of `_line_wrapper`, `Lib/difflib.py:1866-1888`. -/
def wrapItem (h : HD) (it : Item) : Gen Item :=
  match it with
  | (f, t, none) => ([(f, t, none)], .ok ())
  | (some (fl, ft), some (tl, tt), some flag) =>
    let a := splitTop h.wrapcolumn fl ft
    match a.2 with
    | .error e => ([], .error e)
    | .ok () =>
      let b := splitTop h.wrapcolumn tl tt
      match b.2 with
      | .error e => ([], .error e)
      | .ok () => (wrapPairs (some flag) a.1 b.1, .ok ())
  | (_, _, some _) => ([], .error (.typeError "cannot unpack non-iterable NoneType object"))

/-- `_line_wrapper(diffs)`, `Lib/difflib.py:1862-1888`, on the run of `diffs`. -/
def lineWrapper (h : HD) (g : Gen Item) : Gen Item :=
  let rec go : List Item → Gen Item
    | [] => ([], g.2)
    | it :: r => Gen.and (wrapItem h it) (go r)
  go g.1

/-- `self._prefix[side]` (a list of two). -/
def prefixAt (p : Str × Str) (side : Int) : Py Str :=
  if side = 0 ∨ side = -2 then .ok p.1
  else if side = 1 ∨ side = -1 then .ok p.2
  else .error (.indexError "list index out of range")

/-- `text.replace("&","&amp;").replace(">","&gt;").replace("<","&lt;")`. -/
def escapeHtml (t : Str) : Str :=
  replace1 60 (toStr "&lt;") (replace1 62 (toStr "&gt;") (replace1 38 (toStr "&amp;") t))

/-- `_format_line(side, flag, linenum, text)`, `Lib/difflib.py:1911-1935`. `'%d' % linenum` raises
`TypeError` for a `str` and for `None`, which the `except` turns into `id = ''`, and `linenum` stays
what it was. -/
def formatLine (h : HD) (side : Int) (flag : Option Bool) (linenum : LN) (text : Str) : Py Str :=
  let idl : Py (Str × Str) :=
    match linenum with
    | .int n =>
      match intStr n with
      | .error e => .error e
      | .ok s =>
        match h.pfx with
        | none => .error noPrefix
        | some p =>
          match prefixAt p side with
          | .error e => .error e
          | .ok q => .ok (toStr " id=\"" ++ q ++ s ++ toStr "\"", s)
    | .str s => .ok ([], s)
    | .none => .ok ([], toStr "None")
  match idl with
  | .error e => .error e
  | .ok (id, ln) =>
    let text := rstripS (replace1 32 (toStr "&nbsp;") (escapeHtml text))
    let css := if flag = some true then toStr " class=\"diff_changed\" " else toStr " "
    .ok (toStr "<td class=\"diff_header\"" ++ id ++ toStr ">" ++ ln ++ toStr "</td>" ++
      (toStr "<td" ++ css ++ toStr "nowrap=\"nowrap\">" ++ text ++ toStr "</td>"))

/-- `_collect_lines(diffs)`, `Lib/difflib.py:1890-1909`, item by item: `*None` raises the
`TypeError` the `except` catches, after a `from` line that was already appended. -/
def collectItem (h : HD) (acc : List (Option Str) × List (Option Str) × List (Option Bool)) (it : Item) :
    Py (List (Option Str) × List (Option Str) × List (Option Bool)) :=
  let (fl, tl, gl) := acc
  let (fd, td, flag) := it
  match fd with
  | none => .ok (fl ++ [none], tl ++ [none], gl ++ [flag])
  | some (ln, tx) =>
    match formatLine h 0 flag ln tx with
    | .error e => .error e
    | .ok s =>
      match td with
      | none => .ok (fl ++ [some s, none], tl ++ [none], gl ++ [flag])
      | some (ln2, tx2) =>
        match formatLine h 1 flag ln2 tx2 with
        | .error e => .error e
        | .ok s2 => .ok (fl ++ [some s], tl ++ [some s2], gl ++ [flag])

def collectGo (h : HD) (fin : Py Unit) :
    List (Option Str) × List (Option Str) × List (Option Bool) → List Item →
    Py (List (Option Str) × List (Option Str) × List (Option Bool))
  | acc, [] =>
    match fin with
    | .error e => .error e
    | .ok () => .ok acc
  | acc, it :: r =>
    match collectItem h acc it with
    | .error e => .error e
    | .ok acc => collectGo h fin acc r

def collectLines (h : HD) (g : Gen Item) : Py (List (Option Str) × List (Option Str) × List (Option Bool)) :=
  collectGo h g.2 ([], [], []) g.1

/-- `_make_prefix`, `Lib/difflib.py:1937-1946`, with `dp` the class attribute
`HtmlDiff._default_prefix`. -/
def makePrefix (h : HD) (dp : Int) : Py (HD × Int) :=
  match intStr dp with
  | .error e => .error e
  | .ok f =>
    match intStr dp with
    | .error e => .error e
    | .ok t => .ok ({ h with pfx := some (toStr "from" ++ f ++ [95], toStr "to" ++ t ++ [95]) }, dp + 1)

/-- `lst[i] = v` for an `i >= 0`. -/
def setIdx {β : Type} (l : List β) (i : Nat) (v : β) : Py (List β) :=
  if i < l.length then .ok (l.set i v) else .error (.indexError "list assignment index out of range")

/-- The `numlines` that `_convert_flags` subtracts from an index: an int or a float. -/
inductive NumL where
  | int (n : Int)
  | float (x : PyLean.Binary64.F64)

/-- `_mdiff` with the `numlines` of `make_table` as `context`: a float passes `context += 1` and is
refused by `[None]*(context)` (`sequence_repeat`, Objects/abstract.c:1166-1169) at the first `next()`,
before anything is pulled. -/
def mdiffN (fromlines tolines : List Str) (context : Option NumL) (lj : Option (Str → Py Bool))
    (cj : Option (Nat → Py Bool)) : Gen Item :=
  match context with
  | none => mdiff fromlines tolines none lj cj
  | some (.int c) => mdiff fromlines tolines (some c) lj cj
  | some (.float _) => ([], .error (.typeError "can't multiply sequence by non-int of type 'float'"))

/-- `i = max([0, i - numlines]); next_id[i] = v`, `Lib/difflib.py:1967-1968`. For an int the index is
`max(0, i - numlines)`; `list_ass_subscript_lock_held` (Objects/listobject.c:3758-3764) refuses one past
`sys.maxsize` through `PyNumber_AsSsize_t` and `list_ass_item_lock_held` (Objects/listobject.c:1161-1165)
one past the end. For a float, `i - numlines` is the float difference, `max` (`min_max`,
Python/bltinmodule.c:2046) keeps it only when it is `> 0`, and a float index is refused
(Objects/listobject.c:3911-3913); else the index is the int `0`. -/
def anchorSet (numlines : NumL) (l : List Str) (i : Nat) (v : Str) : Py (List Str) :=
  match numlines with
  | .int n =>
    let j := max 0 ((i : Int) - n)
    if j > 9223372036854775807 then .error (.indexError "cannot fit 'int' into an index-sized integer")
    else setIdx l j.toNat v
  | .float x =>
    if PyLean.Binary64.F64.lt (PyLean.Binary64.F64.ofInt 0) (PyLean.Binary64.F64.sub (PyLean.Binary64.F64.ofInt i) x) then
      .error (.typeError "list indices must be integers or slices, not float")
    else setIdx l 0 v

/-- The `for` of `_convert_flags`, `Lib/difflib.py:1959-1975`: `next_id`, `next_href`, `num_chg`,
`in_change`, `last`. -/
def flagsLoop (tp : Str) (numlines : NumL) :
    List (Option Bool) → Nat → List Str × List Str × Nat × Bool × Nat → Py (List Str × List Str × Nat × Bool × Nat)
  | [], _, st => .ok st
  | f :: r, i, (nid, nh, nc, inch, last) =>
    if f = some true then
      if !inch then
        match anchorSet numlines nid i (toStr " id=\"difflib_chg_" ++ tp ++ [95] ++ num nc ++ toStr "\"") with
        | .error e => .error e
        | .ok nid =>
          let nh := nh.set i (toStr "<a href=\"#difflib_chg_" ++ tp ++ [95] ++ num (nc + 1) ++ toStr "\">n</a>")
          flagsLoop tp numlines r (i + 1) (nid, nh, nc + 1, true, i)
      else flagsLoop tp numlines r (i + 1) (nid, nh, nc, inch, last)
    else flagsLoop tp numlines r (i + 1) (nid, nh, nc, false, last)

/-- `_convert_flags`, `Lib/difflib.py:1948-1993`: `fromlist, tolist, flaglist, next_href, next_id`. -/
def convertFlags (h : HD) (fromlist tolist : List (Option Str)) (flaglist : List (Option Bool))
    (context : Bool) (numlines : NumL) :
    Py (List (Option Str) × List (Option Str) × List (Option Bool) × List Str × List Str) :=
  match h.pfx with
  | none => .error noPrefix
  | some (_, tp) =>
    let n := flaglist.length
    match flagsLoop tp numlines flaglist 0 (List.replicate n [], List.replicate n [], 0, false, 0) with
    | .error e => .error e
    | .ok (nid, nh, _, _, last) =>
      let (flaglist, nid, nh, last, fromlist, tolist) :=
        if flaglist.isEmpty then
          let l : List (Option Str) :=
            if context then [some (toStr "<td></td><td>&nbsp;No Differences Found&nbsp;</td>")]
            else [some (toStr "<td></td><td>&nbsp;Empty File&nbsp;</td>")]
          ([some false], [[]], [[]], 0, l, l)
        else (flaglist, nid, nh, last, fromlist, tolist)
      let nh := if flaglist.headD none = some true then nh
        else nh.set 0 (toStr "<a href=\"#difflib_chg_" ++ tp ++ toStr "_0\">f</a>")
      let nh := nh.set last (toStr "<a href=\"#difflib_chg_" ++ tp ++ toStr "_top\">t</a>")
      .ok (fromlist, tolist, flaglist, nh, nid)

/-- `l[i]`. -/
def getIdx {β : Type} (l : List β) (i : Nat) : Py β :=
  match l[i]? with
  | some x => .ok x
  | none => .error (.indexError "list index out of range")

/-- `'%s' % x` for a formatted line or `None`. -/
def optS : Option Str → Str
  | some s => s
  | none => toStr "None"

/-- The rows of `make_table`, `Lib/difflib.py:2042-2053`, from row `i` on. -/
def rowsGo (fl tl : List (Option Str)) (gl : List (Option Bool)) (nh nid : List Str) : Nat → List Nat → Py (List Str)
  | _, [] => .ok []
  | k, i :: r =>
    let rest := rowsGo fl tl gl nh nid k r
    match gl[i]? with
    | some none => if i > 0 then (rest.map (toStr "        </tbody>        \n        <tbody>\n" :: ·)) else rest
    | _ =>
      match getIdx nid i, getIdx nh i, getIdx fl i, getIdx tl i with
      | .ok a, .ok b, .ok c, .ok d =>
        rest.map ((toStr "            <tr><td class=\"diff_next\"" ++ a ++ toStr ">" ++ b ++ toStr "</td>" ++ optS c ++
          toStr "<td class=\"diff_next\">" ++ b ++ toStr "</td>" ++ optS d ++ toStr "</tr>\n") :: ·)
      | .error e, _, _, _ => .error e
      | _, .error e, _, _ => .error e
      | _, _, .error e, _ => .error e
      | _, _, _, .error e => .error e

/-- `_table_template`, `Lib/difflib.py:1691-1699`, cut at its three fields. -/
def tblT0 : String := "\n    <table class=\"diff\" id=\"difflib_chg_"
def tblT1 : String := "_top\"\n           cellspacing=\"0\" cellpadding=\"0\" rules=\"groups\" >\n        <colgroup></colgroup> <colgroup></colgroup> <colgroup></colgroup>\n        <colgroup></colgroup> <colgroup></colgroup> <colgroup></colgroup>\n        "
def tblT2 : String := "\n        <tbody>\n"
def tblT3 : String := "        </tbody>\n    </table>"

/-- The last statement of `make_table`, `Lib/difflib.py:2068-2072`. -/
def spanChain (t : Str) : Str :=
  replace1 9 (toStr "&nbsp;") (replace1 1 (toStr "</span>")
    (replace2 0 94 (toStr "<span class=\"diff_chg\">")
      (replace2 0 45 (toStr "<span class=\"diff_sub\">")
        (replace2 0 43 (toStr "<span class=\"diff_add\">") t))))

/-- `header_row`, `Lib/difflib.py:2054-2061`. -/
def headerRow (fromdesc todesc : Str) : Str :=
  if fromdesc.isEmpty && todesc.isEmpty then []
  else toStr "<thead><tr>" ++ toStr "<th class=\"diff_next\"><br /></th>" ++
    (toStr "<th colspan=\"2\" class=\"diff_header\">" ++ fromdesc ++ toStr "</th>") ++
    toStr "<th class=\"diff_next\"><br /></th>" ++
    (toStr "<th colspan=\"2\" class=\"diff_header\">" ++ todesc ++ toStr "</th>") ++ toStr "</tr></thead>"

/-- `if self._wrapcolumn:`. -/
def wcTruthy : Option Int → Bool
  | some w => w != 0
  | none => false

/-- What `make_table` does once the prefix is made, `Lib/difflib.py:2021-2072`. -/
def tableBody (h : HD) (tp : Str) (fromlines tolines : List Str) (fromdesc todesc : Str) (context : Bool)
    (numlines : NumL) : Py Str :=
  match tabNewlineReplace h fromlines tolines with
  | .error e => .error e
  | .ok (fl, tl) =>
    let diffs := mdiffN fl tl (if context then some numlines else none) h.linejunk h.charjunk
    let diffs := if wcTruthy h.wrapcolumn then lineWrapper h diffs else diffs
    match collectLines h diffs with
    | .error e => .error e
    | .ok (a, b, c) =>
      match convertFlags h a b c context numlines with
      | .error e => .error e
      | .ok (a, b, c, nh, nid) =>
        match rowsGo a b c nh nid 0 (List.range c.length) with
        | .error e => .error e
        | .ok rows =>
          .ok (spanChain (toStr tblT0 ++ tp ++ toStr tblT1 ++ headerRow fromdesc todesc ++ toStr tblT2 ++
            rows.flatten ++ toStr tblT3))

/-- `make_table`, `Lib/difflib.py:1995-2072`: the object and `HtmlDiff._default_prefix` after it,
which keep what `_make_prefix` did whatever happens next, and the table. -/
def makeTable (h : HD) (dp : Int) (fromlines tolines : List Str) (fromdesc todesc : Str) (context : Bool)
    (numlines : NumL) : (HD × Int) × Py Str :=
  match makePrefix h dp with
  | .error e => ((h, dp), .error e)
  | .ok (h', dp') =>
    ((h', dp'), match h'.pfx with
      | some (_, tp) => tableBody h' tp fromlines tolines fromdesc todesc context numlines
      | none => .error noPrefix)

/-- `_file_template`, `Lib/difflib.py:1631-1646`, cut at its fields. -/
def fileT0 : String := "\n<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n    <meta charset=\""
def fileT1 : String := "\">\n    <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n    <title>Diff comparison</title>\n    <style>"
def fileT2 : String := "\n    </style>\n</head>\n\n<body>\n    "
def fileT3 : String := "\n</body>\n\n</html>"

/-- `_styles`, `Lib/difflib.py:1648-1689`, and `_legend`, `Lib/difflib.py:1701-1716`. -/
def stylesT : String := "\n        :root {color-scheme: light dark}\n        table.diff {\n            font-family: Menlo, Consolas, Monaco, Liberation Mono, Lucida Console, monospace;\n            border: medium;\n        }\n        .diff_header {\n            background-color: #e0e0e0;\n            font-weight: bold;\n        }\n        td.diff_header {\n            text-align: right;\n            padding: 0 8px;\n        }\n        .diff_next {\n            background-color: #c0c0c0;\n            padding: 4px 0;\n        }\n        .diff_add {background-color:palegreen}\n        .diff_chg {background-color:#ffff77}\n        .diff_sub {background-color:#ffaaaa}\n        table.diff[summary=\"Legends\"] {\n            margin-top: 20px;\n            border: 1px solid #ccc;\n        }\n        table.diff[summary=\"Legends\"] th {\n            background-color: #e0e0e0;\n            padding: 4px 8px;\n        }\n        table.diff[summary=\"Legends\"] td {\n            padding: 4px 8px;\n        }\n\n        @media (prefers-color-scheme: dark) {\n            .diff_header {background-color:#666}\n            .diff_next {background-color:#393939}\n            .diff_add {background-color:darkgreen}\n            .diff_chg {background-color:#847415}\n            .diff_sub {background-color:darkred}\n            table.diff[summary=\"Legends\"] {border-color:#555}\n            table.diff[summary=\"Legends\"] th{background-color:#666}\n        }"

def legendT : String := "\n    <table class=\"diff\" summary=\"Legends\">\n        <tr> <th colspan=\"2\"> Legends </th> </tr>\n        <tr> <td> <table border=\"\" summary=\"Colors\">\n                      <tr><th> Colors </th> </tr>\n                      <tr><td class=\"diff_add\">&nbsp;Added&nbsp;</td></tr>\n                      <tr><td class=\"diff_chg\">Changed</td> </tr>\n                      <tr><td class=\"diff_sub\">Deleted</td> </tr>\n                  </table></td>\n             <td> <table border=\"\" summary=\"Links\">\n                      <tr><th colspan=\"2\"> Links </th> </tr>\n                      <tr><td>(f)irst change</td> </tr>\n                      <tr><td>(n)ext change</td> </tr>\n                      <tr><td>(t)op</td> </tr>\n                  </table></td> </tr>\n    </table>"

/-! ### The codec of `make_file`

`.encode(charset, 'xmlcharrefreplace')` is `unicode_encode` (`Objects/clinic/unicodeobject.c.h:217-297`, the
argument checks) and `PyUnicode_AsEncodedString` (`Objects/unicodeobject.c:3828-3925`); `.decode(charset)` is
`bytes_decode` (`Objects/clinic/bytesobject.c.h:1091-1170`), `PyUnicode_FromEncodedObject`
(`Objects/unicodeobject.c:3467-3517`) and `PyUnicode_Decode` (`Objects/unicodeobject.c:3570-3657`), through
`_PyCodec_LookupTextEncoding`, `_PyCodec_EncodeInternal` and `_PyCodec_DecodeInternal`
(`Python/codecs.c:399-480`, `Python/codecs.c:510-609`). The codec is arbitrary: what the registry gives for
the name (`_PyCodec_Lookup` caches it, so the decode finds what the encode found), and two callbacks that may
raise or return anything. The built-in shortcuts (`utf-8`, `ascii`, `latin-1`, ...) skip the registry but
run the codec the registry would give. Scope: release mode (the `-X dev` checks of
`unicode_check_encoding_errors` are off), callbacks that do not change the registry, exception notes
(`encoding with '<name>' codec failed`) dropped, and a `str` subclass from the decoder read as its value. -/

/-- What the encoder callback returns: a 2-tuple whose item 0 is bytes, a bytearray or another type (its
name), or something that is not a 2-tuple. -/
inductive EncRes where
  | bytes (b : List Nat)
  | bytearray (b : List Nat)
  | other (ty : String)
  | notPair

/-- What the decoder callback returns. -/
inductive DecRes where
  | str (s : Str)
  | other (ty : String)
  | notPair

/-- A text codec: `encoder(input, errors)` and `decoder(memoryview)` (called with no `errors`, since
`.decode(charset)` passes none). -/
structure TextCodec where
  enc : Str → Str → Py EncRes
  dec : List Nat → Py DecRes

/-- What the codec registry does with the name: no codec, a codec that is not a text encoding (`rot13`,
`base64`), a search function that raises, or a text codec. -/
inductive Lookup where
  | unknown
  | nonText
  | fails (e : PyExc)
  | text (c : TextCodec)

/-- The `charset` argument: its name, what the registry gives for it, and whether the warnings filter turns
`RuntimeWarning` into an error. -/
structure Charset where
  name : Str
  look : Lookup
  warnRaises : Bool

def isSur (c : Nat) : Bool := 0xD800 ≤ c && c ≤ 0xDFFF

def hexL (d : Nat) : Nat := if d < 10 then 48 + d else 87 + d

/-- `'\udXXX'`, the `repr` of a lone surrogate. -/
def surRepr (c : Nat) : String :=
  String.ofList ([92, 117, hexL (c / 4096 % 16), hexL (c / 256 % 16), hexL (c / 16 % 16), hexL (c % 16)].map
    Char.ofNat)

/-- `PyUnicode_AsUTF8AndSize` on the name, then the `strlen` test (`Objects/clinic/unicodeobject.c.h:266-274`):
the first run of lone surrogates is the strict UTF-8 `UnicodeEncodeError`, else a NUL the `ValueError`. -/
def nameCheck (n : Str) : Py Unit :=
  match n.findIdx? isSur with
  | some i =>
    let run := ((n.drop i).takeWhile isSur).length
    .error (.named "UnicodeEncodeError" (if run = 1
      then s!"'utf-8' codec can't encode character '{surRepr n[i]!}' in position {i}: surrogates not allowed"
      else s!"'utf-8' codec can't encode characters in position {i}-{i + run - 1}: surrogates not allowed"))
  | none => if n.contains 0 then .error (.valueError "embedded null character") else .ok ()

def nameS (n : Str) : String := String.ofList (n.map Char.ofNat)
def name400 (n : Str) : String := String.ofList (cutUtf8 400 (n.map Char.ofNat))
def ty400 (ty : String) : String := String.ofList (cutUtf8 400 ty.toList)

/-- `str.encode(cs.name, 'xmlcharrefreplace')` after the argument checks: the lookup
(`_PyCodec_LookupTextEncoding` with `codecs.encode()`), the encoder call with the error handler's name, the
2-tuple check of `_PyCodec_EncodeInternal`, then bytes, a bytearray with its `RuntimeWarning`, or the
`TypeError` (`Objects/unicodeobject.c:3889-3925`). -/
def csEncode (cs : Charset) (doc : Str) : Py (List Nat) :=
  match cs.look with
  | .unknown => .error (.named "LookupError" s!"unknown encoding: {nameS cs.name}")
  | .nonText => .error (.named "LookupError"
      s!"'{name400 cs.name}' is not a text encoding; use codecs.encode() to handle arbitrary codecs")
  | .fails e => .error e
  | .text c =>
    match c.enc doc (toStr "xmlcharrefreplace") with
    | .error e => .error e
    | .ok .notPair => .error (.typeError "encoder must return a tuple (object, integer)")
    | .ok (.bytes b) => .ok b
    | .ok (.bytearray b) =>
      if cs.warnRaises then .error (.named "RuntimeWarning"
        s!"encoder {nameS cs.name} returned bytearray instead of bytes; use codecs.encode() to encode to arbitrary types")
      else .ok b
    | .ok (.other ty) => .error (.typeError
        s!"'{name400 cs.name}' encoder returned '{ty400 ty}' instead of 'bytes'; use codecs.encode() to encode to arbitrary types")

/-- `bytes.decode(cs.name)`: empty bytes give `''` without the codec (`Objects/unicodeobject.c:3480-3485`);
else the lookup with `codecs.decode()`, the decoder on the bytes, the 2-tuple check of
`_PyCodec_DecodeInternal`, and the `str` check of `PyUnicode_Decode`. -/
def csDecode (cs : Charset) (b : List Nat) : Py Str :=
  if b = [] then .ok []
  else
    match cs.look with
    | .unknown => .error (.named "LookupError" s!"unknown encoding: {nameS cs.name}")
    | .nonText => .error (.named "LookupError"
        s!"'{name400 cs.name}' is not a text encoding; use codecs.decode() to handle arbitrary codecs")
    | .fails e => .error e
    | .text c =>
      match c.dec b with
      | .error e => .error e
      | .ok .notPair => .error (.typeError "decoder must return a tuple (object,integer)")
      | .ok (.str s) => .ok s
      | .ok (.other ty) => .error (.typeError
          s!"'{name400 cs.name}' decoder returned '{ty400 ty}' instead of 'str'; use codecs.decode() to decode to arbitrary types")

/-- `make_file`, `Lib/difflib.py:1757-1782`: the template filled (`make_table` first), then
`.encode(charset, 'xmlcharrefreplace').decode(charset)`. -/
def makeFile (h : HD) (dp : Int) (fromlines tolines : List Str) (fromdesc todesc : Str) (context : Bool)
    (numlines : NumL) (charset : Charset) : (HD × Int) × Py Str :=
  let r := makeTable h dp fromlines tolines fromdesc todesc context numlines
  (r.1, match r.2 with
    | .error e => .error e
    | .ok t =>
      let doc := toStr fileT0 ++ charset.name ++ toStr fileT1 ++ toStr stylesT ++ toStr fileT2 ++ t ++
        toStr legendT ++ toStr fileT3
      match nameCheck charset.name with
      | .error e => .error e
      | .ok () =>
        match csEncode charset doc with
        | .error e => .error e
        | .ok b => csDecode charset b)

end PyLean.TextLibs.Difflib
