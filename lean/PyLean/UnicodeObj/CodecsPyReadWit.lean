import PyLean.UnicodeObj.CodecsPyReadJoin

/-! Concrete runs of `StreamReader.read`/`readline` (Lib/codecs.py:457-610), each checked on CPython
3.15.2 with `class R(codecs.StreamReader): decode = codecs.ascii_decode` over a stream whose
`read(*args)` logs its arguments and answers the next chunk (then `b''`), and the refutation of the
`firstline` promise of `read`'s docstring.

The world: the stream is `Val.obj 7 "Stream"`, its chunks and the log of `read` arguments (`-1` for
`read()`) are the state; `decode` is `codecs.ascii_decode`: `(text, len(data))`, or an error at the
first byte `>= 0x80` (the message is abbreviated; the member `start` is that index), raised as the
world's class `cls`: `UnicodeDecodeError` itself, or a subclass that overrides `start` (checked on
3.15.2 with `codecs.ascii_decode`'s error re-raised as that subclass):
* `UDE_none`: `start = None`; `UDE_str`: `start = "x"`; `UDE_idx`: `start = Idx()` whose `__index__`
  answers 4; `UDE_idxr`: `start = IdxR()` whose `__index__` raises `ValueError("idx")`;
* `UDE_raise`: a property raising `ValueError("prop")`; `UDE_mut`: a property that sets the
  reader's `errors` to `'ignore'` and answers 4.
Each `decode` call is logged with its data and `errors`. -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

structure WW where
  chunks : List Bytes
  reads : List Int
  cls : String := "UnicodeDecodeError"
  decs : List (Bytes × Option (List Nat)) := []
  /-- `self.decode` rebound in the instance `__dict__` to `alt`. -/
  alt : Bool := false
  /-- `alt`'s calls (data, errors). -/
  alts : List (Bytes × Option (List Nat)) := []
  /-- `decode` is a class property whose getter sets `self.errors = 'ignore'`. -/
  propErr : Bool := false
  /-- The arguments of each `endswith` call on a `str`-subclass instance. -/
  ends : List Val := []
  /-- `decode` is the identity bytes decoder `(bytes(data), len(data))` (logged in `decs`). -/
  ident : Bool := false
  /-- `decode` answers this object (logged in `decs`). -/
  fixed : Option Val := none
  /-- How many items the iterator over the world's `list`/`dict` has given. -/
  pos : Nat := 0

abbrev WS := RS WW

def wStream : Val := .obj 7 "Stream"

def witRH : Hooks WS where
  add _ _ := PyS.raise' (.named "W" "add")
  index v := match v with
    | .obj 1 "bool" => PyS.pure' 1
    | .obj 0 "bool" => PyS.pure' 0
    | .obj 50 "Idx" => PyS.pure' 4
    | .obj 51 "IdxR" => PyS.raise' (.valueError "idx")
    | .obj 53 "IdxRb" => fun s => ((s.1, { s.2 with alt := true }), .ok 4)
    | _ => PyS.raise' (.named "W" "index")
  truth v := match v with
    | .obj 1 "bool" => PyS.pure' true
    | .obj 0 "bool" => PyS.pure' false
    | .obj 71 "E" | .obj 72 "E2" => PyS.pure' true
    | .obj 73 "Sz" => fun s => (({ s.1 with linebuffer := some [.obj 0 "BA", .obj 60 "M"] }, s.2), .ok false)
    | .obj 74 "Sz" => fun s => (({ s.1 with linebuffer := some [.obj 0 "BA", .obj 61 "M"] }, s.2), .ok false)
    | _ => PyS.raise' (.named "W" "truth")
  str _ := PyS.raise' (.named "W" "str")
  slice _ _ := PyS.raise' (.named "W" "slice")
  item0 _ := PyS.raise' (.named "W" "item0")
  iter v := match v with
    | .obj 80 "list" | .obj 82 "dict" => fun s => ((s.1, { s.2 with pos := 0 }), .ok (.obj 81 "iterator"))
    | _ => PyS.raise' (.typeError s!"'{v.tpName}' object is not iterable")
  ownIter _ := false
  noIter v := match v with
    | .obj 80 "list" | .obj 82 "dict" => false
    | _ => true
  next v := match v with
    | .obj 81 "iterator" => fun s =>
      let items : List Val := [.str (lit "a"), .int 1, .int 2]
      ((s.1, { s.2 with pos := s.2.pos + 1 }), .ok items[s.2.pos]?)
    | _ => PyS.raise' (.named "W" "next")
  method v name as := fun s =>
    match v, name, as with
    | .obj 7 "Stream", "read", args =>
      let arg : Int := match args with
        | [.int n] => n
        | _ => -1
      let w := s.2
      match w.chunks with
      | [] => ((s.1, { w with reads := w.reads ++ [arg] }), .ok (.bytes []))
      | c :: rest => ((s.1, { w with chunks := rest, reads := w.reads ++ [arg] }), .ok (.bytes c))
    | .obj 71 "E", "endswith", [a] => ((s.1, { s.2 with ends := s.2.ends ++ [a] }), .ok (.int 0))
    | .obj 72 "E2", "endswith", [a] => ((s.1, { s.2 with ends := s.2.ends ++ [a] }), .ok (.int 1))
    | _, _, _ => (s, .error (.named "W" "method"))
  call _ _ _ := PyS.raise' (.named "W" "call")

/-- The message of the model's `ascii_decode` error at `k`. -/
def asciiMsg (k : Nat) : String := s!"'ascii' codec can't decode at position {k}"

def strV0? : Val → Option (List Nat)
  | .str t => some t
  | _ => none

/-- `codecs.ascii_decode(data, errors)` with `'strict'` or `'ignore'`, logged, its error raised as
the world's class. -/
def asciiDecode (data errors : Val) : PyS WS Val := fun s =>
  match data with
  | .bytes b =>
    let s : WS := (s.1, { s.2 with decs := s.2.decs ++ [(b, strV0? errors)] })
    if strV0? errors == some (lit "ignore") then
      let t := b.filter (fun x => decide (x < 128))
      (s, .ok (.tuple 0 [.str t, .int b.length] true))
    else
    match b.findIdx? (fun x => decide (128 ≤ x)) with
    | none => (s, .ok (.tuple 0 [.str b, .int b.length] true))
    | some k => (s, .error (.named s.2.cls (asciiMsg k)))
  | _ => (s, .error (.typeError "a bytes-like object is required"))

/-- `alt(data, errors)`: logged, `("Z", len(data))`. -/
def altDecode (data errors : Val) : PyS WS Val := fun s =>
  match data with
  | .bytes b =>
    ((s.1, { s.2 with alts := s.2.alts ++ [(b, strV0? errors)] }),
     .ok (.tuple 0 [.str (lit "Z"), .int b.length] true))
  | _ => (s, .error (.typeError "alt"))

/-- The identity bytes decoder: `(bytes(data), len(data))` for `bytes` data. -/
def identDecode (data errors : Val) : PyS WS Val := fun s =>
  match data with
  | .bytes b =>
    ((s.1, { s.2 with decs := s.2.decs ++ [(b, strV0? errors)] }),
     .ok (.tuple 0 [.bytes b, .int b.length] true))
  | _ => (s, .error (.typeError "ident"))

/-- A decoder answering `v` whatever the data. -/
def fixedDecode (v : Val) (data errors : Val) : PyS WS Val := fun s =>
  match data with
  | .bytes b => ((s.1, { s.2 with decs := s.2.decs ++ [(b, strV0? errors)] }), .ok v)
  | _ => (s, .ok v)

/-- The load of `self.decode`: the property (it sets `self.errors = 'ignore'` and answers
`ascii_decode`), else `alt` once rebound, else the world's fixed or identity decoder, else the
class's `ascii_decode`. -/
def witDecode : PyS WS (Val → Val → PyS WS Val) := fun s =>
  match s.2.fixed with
  | some v => (s, .ok (fixedDecode v))
  | none =>
  if s.2.ident then (s, .ok identDecode) else
  if s.2.propErr then (({ s.1 with errors := .str (lit "ignore") }, s.2), .ok asciiDecode)
  else (s, .ok (if s.2.alt then altDecode else asciiDecode))

/-- `exc.start` on the world's classes. -/
def witStart : PyExc → StartAttr WS
  | .named "UDE_none" _ => .user (PyS.pure' .none)
  | .named "UDE_str" _ => .user (PyS.pure' (.str (lit "x")))
  | .named "UDE_idx" _ => .user (PyS.pure' (.obj 50 "Idx"))
  | .named "UDE_idxr" _ => .user (PyS.pure' (.obj 51 "IdxR"))
  | .named "UDE_raise" _ => .user (PyS.raise' (.valueError "prop"))
  | .named "UDE_rb" _ => .user (PyS.pure' (.obj 53 "IdxRb"))
  | .named "UDE_mut" _ => .user (fun s => (({ s.1 with errors := .str (lit "ignore") }, s.2), .ok (.int 4)))
  | .named _ m => .member ((((List.range 16).find? (fun k => asciiMsg k == m)).map Int.ofNat).getD 0)
  | _ => .member 0

def witClasses : List String :=
  ["UnicodeDecodeError", "UDE_none", "UDE_str", "UDE_idx", "UDE_idxr", "UDE_raise", "UDE_mut", "UDE_rb"]

/-- `a = st["a"]; a[0] = 120; a.append(1)` on the `BA` object at address 0: the store is allowed
while `a` is exported, the append raises `BufferError` then. -/
def wRelA : PyS WS Unit := fun s =>
  match s.1.heap[0]? with
  | some z =>
    let s := baMod 0 (fun z => { z with data := z.data.set 0 120 }) s
    if 0 < z.exports then (s, .error bufErr)
    else (baMod 0 (fun z => { z with data := z.data ++ [1] }) s, .ok ())
  | none => (s, .ok ())

def witRX : RX WS where
  decode := witDecode
  ude e := match e with
    | .named c _ => witClasses.contains c
    | _ => false
  start := witStart
  cmp _ _ _ := PyS.raise' (.named "W" "cmp")
  len _ := PyS.raise' (.named "W" "len")
  sliceTo _ _ := PyS.raise' (.named "W" "sliceTo")
  iadd a b := match a, b with
    | .str x, .obj 71 "E" | .str x, .obj 72 "E2" => PyS.pure' (.str (x ++ lit "ab\r"))
    | .obj 72 "E2", .str y => PyS.pure' (.str (lit "ab\r" ++ y))
    | _, _ => PyS.raise' (.named "W" "iadd")
  imul _ _ := PyS.raise' (.named "W" "imul")
  splitlines _ _ := PyS.raise' (.named "W" "splitlines")
  join _ := PyS.raise' (.named "W" "join")
  buffer v := match v with
    | .obj 0 "BA" => fun s => (s, .ok (some (.view 0 0 (baData s.1 0).length)))
    | .obj 60 "M" => fun s =>
      (baMod 0 (fun z => { z with data := z.data.set 0 120 }) s, .ok (some (.bytes (lit "def"))))
    | .obj 61 "M" => fun s =>
      match s.1.heap[0]? with
      | some z =>
        if 0 < z.exports then (s, .error bufErr)
        else (baMod 0 (fun z => { z with data := z.data ++ [1] }) s, .ok (some (.bytes (lit "def"))))
      | none => (s, .ok none)
    | .obj 62 "MR" | .obj 63 "M2" | .obj 64 "M3" | .obj 65 "M4" => PyS.pure' (some (.bytes (lit "def")))
    | .obj 66 "M5" => fun s => (s, .ok (some (.view 0 0 (baData s.1 0).length)))
    | _ => PyS.pure' none
  release v _ := match v with
    | .obj 62 "MR" => fun s => (({ s.1 with bytebuffer := .bytes (lit "z") }, s.2), .ok ())
    | .obj 63 "M2" | .obj 66 "M5" => wRelA
    | .obj 64 "M3" => PyS.raise' (.valueError "rb")
    | .obj 65 "M4" => fun s => (({ s.1 with bytebuffer := .bytes (lit "q") }, s.2), .error (.valueError "rb4"))
    | _ => PyS.pure' ()
  unraisable e msg := fun s =>
    (({ s.1 with errors := .str (lit (msg ++ ":" ++ e.className)) }, s.2), .ok ())
  strSub v := match v with
    | .obj 70 "MyStr" => some (lit "ab")
    | .obj 71 "E" | .obj 72 "E2" => some (lit "ab\r")
    | _ => none
  bytesSub _ := false
  seqSize v _ := match v with
    | .obj 80 "list" | .obj 82 "dict" => some 3
    | _ => none

/-- A fresh reader (`__init__` with `errors='strict'`) over these chunks. -/
def wInit (chunks : List Bytes) (cls : String := "UnicodeDecodeError") : WS :=
  ({ stream := wStream, errors := .str (lit "strict"), bytebuffer := .bytes [], empty := .str [],
     charbuffer := .str [], linebuffer := none }, { chunks, reads := [], cls })

def wRead (size chars firstline : Val) (s : WS) : WS × Py Val := srRead witRH witRX 20 size chars firstline s
def wReadline (size keepends : Val) (s : WS) : WS × Py Val :=
  srReadline witRH witRX (srReadCall witRH witRX 20) 20 size keepends s

/-- What a run shows: the `str` result or the exception class, `charbuffer` as a `str` (`none` for
another value), `bytebuffer` as bytes, the cached lines, the `read` arguments. -/
def okStr : Py Val → Option (List Nat)
  | .ok (.str t) => some t
  | _ => none
def errCls : Py Val → Option String
  | .error e => some e.className
  | _ => none
def strV? : Val → Option (List Nat)
  | .str t => some t
  | _ => none
def bytesV? : Val → Option (List Nat)
  | .bytes t => some t
  | _ => none
def lbV (lb : Option (List Val)) : Option (List (Option (List Nat))) := lb.map (·.map strV?)
def isNoneV : Val → Bool
  | .none => true
  | _ => false

/-- `read(chars=2)` over `[b"abc", b"de"]`: `stream.read()` once, `'ab'`, `'c'` left. -/
theorem wit_read_chars :
    (fun r : WS × Py Val => (okStr r.2, strV? r.1.1.charbuffer, r.1.2.reads))
      (wRead (.int (-1)) (.int 2) vFalse (wInit [lit "abc", lit "de"])) =
      (some (lit "ab"), some (lit "c"), [-1]) := by
  decide +kernel

/-- `read(2)` over `[b"abcd"]`: `chars` takes `size`, so `'ab'` with `'cd'` left after
`stream.read(2)`. -/
theorem wit_read_size :
    (fun r : WS × Py Val => (okStr r.2, strV? r.1.1.charbuffer, r.1.2.reads))
      (wRead (.int 2) (.int (-1)) vFalse (wInit [lit "abcd"])) =
      (some (lit "ab"), some (lit "cd"), [2]) := by
  decide +kernel

/-- `readline(2)` over `[b"a\r", b"\nb"]`: the data ends in `\r`, so one more character is read
(`stream.read(1)`): `'a\r\n'`, `'b'` left. -/
theorem wit_readline_cr :
    (fun r : WS × Py Val => (okStr r.2, strV? r.1.1.charbuffer, r.1.2.reads))
      (wReadline (.int 2) vTrue (wInit [[97, 13], [10, 98]])) =
      (some [97, 13, 10], some [98], [2, 1]) := by
  decide +kernel

/-- `readline()` over `[b"a\nb\nc\n"]` returns `'a\n'` and caches `['b\n', 'c\n']` with
`charbuffer = None`; then `readline(keepends=False)` returns `'b'` and, one line being left, moves
`'c\n'` back into `charbuffer` with `linebuffer = None`. -/
theorem wit_readline_cache :
    (fun r : WS × Py Val => (okStr r.2, isNoneV r.1.1.charbuffer, lbV r.1.1.linebuffer, r.1.2.reads))
      (wReadline .none vTrue (wInit [[97, 10, 98, 10, 99, 10]])) =
      (some [97, 10], true, some [some [98, 10], some [99, 10]], [72, 72]) ∧
    (fun r : WS × Py Val => (okStr r.2, strV? r.1.1.charbuffer, lbV r.1.1.linebuffer))
      (wReadline .none vFalse (wReadline .none vTrue (wInit [[97, 10, 98, 10, 99, 10]])).1) =
      (some [98], some [99, 10], none) := by
  decide +kernel

/-- `readline(keepends=False)` over `[b"x\r\n"]`: `'x'` after `stream.read(72)` twice. -/
theorem wit_readline_noends :
    (fun r : WS × Py Val => (okStr r.2, strV? r.1.1.charbuffer, r.1.2.reads))
      (wReadline .none vFalse (wInit [[120, 13, 10]])) =
      (some [120], some [], [72, 72]) := by
  decide +kernel

/-- `read(4, firstline=True)` over `[b"a\nbc\xff"]`: the error after the first line break is
recovered: `'a\nbc'` decoded up to `exc.start`, `b'\xff'` kept, and the buffer already holds 4
characters, so the call returns `'a\nbc'`. -/
theorem wit_read_firstline_ok :
    (fun r : WS × Py Val => (okStr r.2, bytesV? r.1.1.bytebuffer))
      (wRead (.int 4) (.int (-1)) vTrue (wInit [[97, 10, 98, 99, 255]])) =
      (some [97, 10, 98, 99], some [255]) := by
  decide +kernel

/-! ## `exc.start` overridden by a `UnicodeDecodeError` subclass

Each run is `read(4, firstline=True)` over `[b"a\nb\nc\xff"]`, the decoder raising the class named;
observed: the result or exception (class and message), `charbuffer`, `bytebuffer`, and the `decode`
calls (data, errors). With the member (`start` 5) the recovery decodes `b"a\nb\nc"`. -/

def wSub (cls : String) : WS × Py Val :=
  wRead (.int 4) (.int (-1)) vTrue (wInit [[97, 10, 98, 10, 99, 255]] cls)

/-- The exception's class and message. -/
def errOf : Py Val → Option (String × String)
  | .error e => some (e.className, e.message)
  | _ => none

def obsSub (r : WS × Py Val) :
    (Option (List Nat) × Option (String × String)) × (Option (List Nat) × Option (List Nat)) ×
      List (List Nat × Option (List Nat)) :=
  ((okStr r.2, errOf r.2), (strV? r.1.1.charbuffer, bytesV? r.1.1.bytebuffer), r.1.2.decs)

/-- The member: `start` 5, `b"a\nb\nc"` decoded, `'a\nb\n'` returned, `'c'` and `b'\xff'` kept. -/
theorem wit_start_member :
    obsSub (wSub "UnicodeDecodeError") =
      ((some (lit "a\nb\n"), none), (some (lit "c"), some [255]),
       [([97, 10, 98, 10, 99, 255], some (lit "strict")), ([97, 10, 98, 10, 99], some (lit "strict"))]) := by
  decide +kernel

/-- `start = None`: `data[:None]` is all of `data` (not `data[:0]`), so the second decode fails at
5 again and that new error propagates; nothing is stored. -/
theorem wit_start_none :
    obsSub (wSub "UDE_none") =
      ((none, some ("UDE_none", asciiMsg 5)), (some [], some []),
       [([97, 10, 98, 10, 99, 255], some (lit "strict")),
        ([97, 10, 98, 10, 99, 255], some (lit "strict"))]) := by
  decide +kernel

/-- `start = "x"`: the slice raises `TypeError("slice indices must be integers or have an __index__
method")` before any second decode. -/
theorem wit_start_str :
    obsSub (wSub "UDE_str") =
      ((none, some ("TypeError", "slice indices must be integers or have an __index__ method")), (some [], some []),
       [([97, 10, 98, 10, 99, 255], some (lit "strict"))]) := by
  decide +kernel

/-- `start = Idx()` with `__index__` answering 4: `data[:4]`, so `'a\nb\n'` is returned and
`b'c\xff'` kept. -/
theorem wit_start_index :
    obsSub (wSub "UDE_idx") =
      ((some (lit "a\nb\n"), none), (some [], some [99, 255]),
       [([97, 10, 98, 10, 99, 255], some (lit "strict")), ([97, 10, 98, 10], some (lit "strict"))]) := by
  decide +kernel

/-- `__index__` raising: its `ValueError` propagates, no second decode. -/
theorem wit_start_index_raises :
    obsSub (wSub "UDE_idxr") =
      ((none, some ("ValueError", "idx")), (some [], some []),
       [([97, 10, 98, 10, 99, 255], some (lit "strict"))]) := by
  decide +kernel

/-- A property raising: its `ValueError` propagates, no second decode. -/
theorem wit_start_raises :
    obsSub (wSub "UDE_raise") =
      ((none, some ("ValueError", "prop")), (some [], some []),
       [([97, 10, 98, 10, 99, 255], some (lit "strict"))]) := by
  decide +kernel

/-- A property that sets `self.errors = 'ignore'` and answers 4: `self.errors` is read after it, so
the second decode gets `'ignore'`. -/
theorem wit_start_mutates :
    obsSub (wSub "UDE_mut") =
      ((some (lit "a\nb\n"), none), (some [], some [99, 255]),
       [([97, 10, 98, 10, 99, 255], some (lit "strict")), ([97, 10, 98, 10], some (lit "ignore"))]) := by
  decide +kernel

/-! ## The callee `self.decode` is loaded before its arguments -/

/-- `read(firstline=True)` over `[b"a\nb\nc\xff"]`, the error raised as `UDE_rb`, whose `start` is
an object whose `__index__` rebinds `self.decode` (instance `__dict__`) to `alt` and answers 4.
At :513-514 `self.decode` was loaded before `data[:exc.start]` ran the hook, so the recovery
decode is still `ascii_decode` on `b"a\nb\n"` (two lines: kept); the next iteration's load at :510
finds `alt`, which decodes `b"c\xff"` to `'Z'`. Result `'a\nb\nZ'`. Resolving `self.decode` after
the arguments would run `alt` on `b"a\nb\n"`, get one line, and re-raise. Checked on 3.15.2. -/
theorem wit_decode_loaded_first :
    (fun r : WS × Py Val => ((okStr r.2, strV? r.1.1.charbuffer), (bytesV? r.1.1.bytebuffer, r.1.2.reads)))
      (wRead (.int (-1)) (.int (-1)) vTrue (wInit [[97, 10, 98, 10, 99, 255]] "UDE_rb")) =
      ((some (lit "a\nb\nZ"), some []), (some [], [-1, -1])) ∧
    (fun r : WS × Py Val => (r.1.2.decs, r.1.2.alts))
      (wRead (.int (-1)) (.int (-1)) vTrue (wInit [[97, 10, 98, 10, 99, 255]] "UDE_rb")) =
      ([([97, 10, 98, 10, 99, 255], some (lit "strict")), ([97, 10, 98, 10], some (lit "strict"))],
       [([99, 255], some (lit "strict"))]) := by
  decide +kernel

/-- A fresh reader whose class makes `decode` a property that sets `self.errors = 'ignore'`. -/
def wInitProp (chunks : List Bytes) : WS :=
  ((wInit chunks).1, { (wInit chunks).2 with propErr := true })

/-- `decode` a class property whose getter sets `self.errors = 'ignore'` and answers
`ascii_decode`: at :510 the load runs before `self.errors` is read, so `read()` over `[b"ab\xffc"]`
decodes with `'ignore'` and returns `'abc'` (reading `self.errors` first would pass `'strict'` and
raise). Checked on 3.15.2. -/
theorem wit_decode_load_before_errors :
    (fun r : WS × Py Val => ((okStr r.2, strV? r.1.1.errors), (bytesV? r.1.1.bytebuffer, r.1.2.reads),
        r.1.2.decs))
      (wRead (.int (-1)) (.int (-1)) vFalse (wInitProp [[97, 98, 255, 99]])) =
      ((some (lit "abc"), some (lit "ignore")), (some [], [-1, -1]),
       [([97, 98, 255, 99], some (lit "ignore"))]) := by
  decide +kernel

/-! ## `str`-subclass instances -/

/-- `''.join(self.linebuffer)` (:486) accepts an instance of a `str` subclass (`PyUnicode_Check`) and
copies its characters, without calling a method: with `class MyStr(str)` whose `__str__`, `__add__`
and `__radd__` raise, `linebuffer = [MyStr("ab"), "c"]` and an empty stream, `read()` returns
`'abc'` and leaves `linebuffer = None`, `charbuffer = ''`; `["a", MyStr("b"), 3]` raises "sequence
item 2: expected str instance, int found". Checked on 3.15.2. -/
theorem wit_read_join_sub :
    (fun r : WS × Py Val => (okStr r.2, strV? r.1.1.charbuffer, lbV r.1.1.linebuffer))
      (wRead (.int (-1)) (.int (-1)) vFalse
        ({ (wInit []).1 with linebuffer := some [.obj 70 "MyStr", .str (lit "c")] }, (wInit []).2)) =
      (some (lit "abc"), some [], none) ∧
    (fun r : WS × Py Val => errOf r.2)
      (wRead (.int (-1)) (.int (-1)) vFalse
        ({ (wInit []).1 with linebuffer := some [.str (lit "a"), .obj 70 "MyStr", .int 3] }, (wInit []).2)) =
      some ("TypeError", "sequence item 2: expected str instance, int found") := by
  decide +kernel

/-- `self.read` answering an instance of a `str` subclass: `readline(size=5)` with `self.read`
answering `E("ab\r")` (then `"\n"` for `read(size=1, chars=1)`): `isinstance(data, str)` holds, so
`data.endswith("\r")` is called (once, with `"\r"`); `E.endswith` answering `0` stops there and the
line is `'ab\r'`; `E2.endswith` answering `1` reads one more character and the line is `'ab\r\n'`.
Checked on 3.15.2. -/
def wSubRead (v : Val) : RCall → PyS WS Val
  | .line _ => PyS.pure' v
  | .one => PyS.pure' (.str (lit "\n"))

theorem wit_readline_endswith_sub :
    (fun r : WS × Py Val => (okStr r.2, r.1.2.ends.map strV?))
      (srReadline witRH witRX (wSubRead (.obj 71 "E")) 20 (.int 5) vTrue (wInit [])) =
      (some (lit "ab\r"), [some [13]]) ∧
    (fun r : WS × Py Val => (okStr r.2, r.1.2.ends.map strV?))
      (srReadline witRH witRX (wSubRead (.obj 72 "E2")) 20 (.int 5) vTrue (wInit [])) =
      (some (lit "ab\r\n"), [some [13]]) := by
  decide +kernel

/-! ## `charbuffertype = bytearray`: one mutable object behind three names -/

/-- A reader whose class sets `charbuffertype = bytearray` and decodes with the identity bytes
decoder: `__init__` (codecs.py:450-451) makes one empty `bytearray` object (address 0) and stores
it as both `_empty_charbuffer` and `charbuffer`. -/
def wInitBA (chunks : List Bytes) : WS :=
  ({ stream := wStream, errors := .str (lit "strict"), bytebuffer := .bytes [],
     empty := .obj 0 "bytearray", charbuffer := .obj 0 "bytearray", linebuffer := none,
     heap := [{ data := [] }] }, { chunks, reads := [], ident := true })

/-- The bytes of a `bytearray` object. -/
def baV (b : RB) (v : Val) : Option Bytes := (baAt b v).map (·.2.data)

/-- The bytes of the `bytearray` object a call returned. -/
def okBA (r : WS × Py Val) : Option Bytes :=
  match r.2 with
  | .ok v => baV r.1.1 v
  | .error _ => none

/-- `readline()` five times over `[b"ab\ncd\n"]` with `charbuffertype = bytearray`. The base
`read(72, firstline=True)` extends `self.charbuffer` in place (:523), which is
`self._empty_charbuffer`, and returns a copy (`charbuffer[:72]`, :533); `line =
self._empty_charbuffer` (:561) and `line += data` (:573) then extend that same object again, so
`line` is `b"ab\ncd\nab\ncd\n"`: the first call returns `b"ab\n"` and caches three lines
(`cd`, `ab`, `cd`), `_empty_charbuffer` itself now holding the doubled text, and the five calls
return `ab`, `cd`, `ab`, `ab`, `cd`. Checked on 3.15.2, where codecs.py mutants are rejected:
`self.charbuffer = self.charbuffer + newchars` at :523 or a separate `charbuffertype()` at :451
return `ab`, `ab`, `cd`, `ab`, `cd`; `line = line + data` at :573 leaves `_empty_charbuffer` as
`b"ab\ncd\n"`; `line = self.charbuffertype()` at :561 returns `ab`, `cd`, `b""`, `b""`, `b""`. -/
theorem wit_readline_bytearray_alias :
    let r1 := wReadline .none vTrue (wInitBA [[97, 10, 99, 100, 10]])
    let r2 := wReadline .none vTrue r1.1
    let r3 := wReadline .none vTrue r2.1
    let r4 := wReadline .none vTrue r3.1
    let r5 := wReadline .none vTrue r4.1
    (okBA r1, baV r1.1.1 r1.1.1.empty, (r1.1.1.linebuffer.getD []).map (baV r1.1.1),
      isNoneV r1.1.1.charbuffer) =
      (some [97, 10], some [97, 10, 99, 100, 10, 97, 10, 99, 100, 10],
       [some [99, 100, 10], some [97, 10], some [99, 100, 10]], true) ∧
    [okBA r2, okBA r3, okBA r4, okBA r5] =
      [some [99, 100, 10], some [97, 10], some [97, 10], some [99, 100, 10]] := by
  decide +kernel

/-- `read()` with `charbuffertype = bytearray` over `[b"hello world", b"", b"zz"]` returns the
object `self.charbuffer` holds, which is `_empty_charbuffer` (:529-530 rebinds `charbuffer` to the
same object), so the next `read()` extends the object the first call returned: it becomes
`b"hello worldzz"`. Checked on 3.15.2, where codecs.py mutants (a copy at :523, a fresh
`charbuffertype()` at :451 or at :530) return a separate object and leave it `b"hello world"`. -/
theorem wit_read_bytearray_alias :
    let r1 := wRead (.int (-1)) (.int (-1)) vFalse (wInitBA [lit "hello world", [], lit "zz"])
    let r2 := wRead (.int (-1)) (.int (-1)) vFalse r1.1
    (r1.2.toOption.map (fun v => v.is (.obj 0 "bytearray")), r1.1.1.charbuffer.is r1.1.1.empty,
      okBA r1) = (some true, true, some (lit "hello world")) ∧
    (okBA r2, baV r2.1.1 (.obj 0 "bytearray")) = (some (lit "hello worldzz"), some (lit "hello worldzz")) := by
  decide +kernel

/-! ## `b''.join(self.linebuffer)` through live buffers (:486) -/

/-- A reader with `charbuffertype = bytes` and the identity bytes decoder, over an empty stream,
with one `bytearray`-subclass instance `BA` (heap address 0, holding `data`) and `linebuffer`. -/
def wInitJ (data : Bytes) (lb : Option (List Val)) : WS :=
  ({ stream := wStream, errors := .str (lit "strict"), bytebuffer := .bytes [], empty := .bytes [],
     charbuffer := .bytes [], linebuffer := lb, heap := [{ data }] },
   { chunks := [], reads := [], ident := true })

def okBytes : Py Val → Option Bytes
  | .ok (.bytes b) => some b
  | _ => none

/-- `class BA(bytearray)`, `a = BA(b"ab")`, and `M` whose `__buffer__` runs `a[0] = 120` and
answers `memoryview(b"def")`: `read()` with `linebuffer = [a, M()]` returns `b"xbdef"` (the join
copies `a` through its buffer after `M`'s request changed it), leaves `linebuffer = None`,
`charbuffer = b""`, `a == b"xb"` with no export left. `readline(size)` with a `size` whose `__bool__`
stores that `linebuffer` and answers false (`readsize = size or 72`, :560, runs before `read`'s
merge) returns the same. With `M` running `a.append(1)` instead, on `a = BA(b"abc")`: the append
raises `BufferError` (`a` is exported), so the join raises "sequence item 1: expected a bytes-like
object, M found", `linebuffer` is kept, `a` stays `b"abc"` and its export is given back (a later
`a.append(7)` succeeds); `readline(size)` raises the same. Checked on 3.15.2, where three wrong
joins plugged into codecs.py at :486 are rejected: buffers snapshotted at the request give
`b"abdef"`; buffers released right after the request (no export held) let the append succeed and
return `b"abcdef"`; buffers not released on the error path leave `a` exported, so `a.append(7)`
raises `BufferError`. -/
theorem wit_read_join_live :
    (fun r : WS × Py Val =>
     (okBytes r.2, r.1.1.linebuffer.isNone, bytesV? r.1.1.charbuffer,
       r.1.1.heap.map (fun z => (z.data, z.exports))))
      (wRead (.int (-1)) (.int (-1)) vFalse (wInitJ (lit "ab") (some [.obj 0 "BA", .obj 60 "M"]))) =
      (some (lit "xbdef"), true, (some [] : Option (List Nat)), ([(lit "xb", 0)] : List (Bytes × Nat))) ∧
    (fun r : WS × Py Val =>
     (okBytes r.2, r.1.1.linebuffer.isNone, bytesV? r.1.1.charbuffer,
       r.1.1.heap.map (fun z => (z.data, z.exports))))
      (wReadline (.obj 73 "Sz") vTrue (wInitJ (lit "ab") none)) =
      (some (lit "xbdef"), true, (some [] : Option (List Nat)), ([(lit "xb", 0)] : List (Bytes × Nat))) ∧
    (fun r : WS × Py Val =>
     (errOf r.2, r.1.1.linebuffer.isSome, r.1.1.heap.map (fun z => (z.data, z.exports))))
      (wRead (.int (-1)) (.int (-1)) vFalse (wInitJ (lit "abc") (some [.obj 0 "BA", .obj 61 "M"]))) =
      (some ("TypeError", "sequence item 1: expected a bytes-like object, M found"), true,
       ([(lit "abc", 0)] : List (Bytes × Nat))) ∧
    (fun r : WS × Py Val =>
     (errOf r.2, r.1.1.linebuffer.isSome, r.1.1.heap.map (fun z => (z.data, z.exports))))
      (wReadline (.obj 74 "Sz") vTrue (wInitJ (lit "abc") none)) =
      (some ("TypeError", "sequence item 1: expected a bytes-like object, M found"), true,
       ([(lit "abc", 0)] : List (Bytes × Nat))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- What a join-release run shows: the `bytes` result, the exception, `bytebuffer`, `charbuffer`,
whether `linebuffer` is `None`, `errors`, and each `bytearray` object's bytes and exports. -/
structure RelObs where
  res : Option (List Nat)
  err : Option (String × String)
  bb : Option (List Nat)
  cb : Option (List Nat)
  lbNone : Bool
  errors : Option (List Nat)
  heap : List (List Nat × Nat)
  deriving DecidableEq

def obsRel (r : WS × Py Val) : RelObs :=
  ⟨okBytes r.2, errOf r.2, bytesV? r.1.1.bytebuffer, bytesV? r.1.1.charbuffer, r.1.1.linebuffer.isNone,
    strV? r.1.1.errors, r.1.1.heap.map (fun z => (z.data, z.exports))⟩

/-- **`__release_buffer__` runs at the :486 join's release, after the copy, in buffer order, its
exception passed to `sys.unraisablehook`.** The reader is a `StreamReader` subclass with
`charbuffertype = bytes`, the identity decoder `(bytes(data), len(data))` and an empty stream;
`a = BA(b"ab")` (a `bytearray` subclass); `sys.unraisablehook` sets
`reader.errors = err_msg + ":" + type(exc).__name__`; each `M*` class's `__buffer__` answers
`memoryview(b"def")` (`M5`: `memoryview(a)`):
1. `linebuffer = [MR()]`, `MR.__release_buffer__` setting `reader.bytebuffer = b"z"`: `read()`
   returns `b"defz"` (the join gives `b"def"`, the loop then decodes the `b"z"` the release left);
2. `[a, M2()]`, `M2.__release_buffer__` running `a[0] = 120; a.append(1)`: `b"abdef"`, and `a` is
   `b"xb\x01"` (the copy came first; `a`'s buffer was released before `M2`'s, so the append works);
3. `[M3()]`, raising `ValueError`: `b"def"`, and the hook got "Exception ignored in
   __release_buffer__ of M3";
4. `[M4(), 3]`, `M4.__release_buffer__` setting `reader.bytebuffer = b"q"` then raising: the join's
   `TypeError` "sequence item 1: expected a bytes-like object, int found", with `bytebuffer` `b"q"`,
   `linebuffer` kept, and the hook run;
5. `[M5()]` (a view of `a`), releasing as `M2`: `b"ab"`, `a` is `b"xb"` with no export left, and the
   hook got the `BufferError` of the append (`a` still exported while the method runs).
Checked on 3.15.2, where four wrong joins plugged into codecs.py at :486 (taking buffers with
`memoryview(item)`) are rejected: no release code at all (`b"def"` in 1), each `__release_buffer__`
run before the copy (`b"xbdef"` in 2, `b"xb"` in 5), its exception propagated (`ValueError` in 3),
and the buffers released in reverse order (the append of 2 fails while `a` is exported). -/
theorem wit_read_join_release :
    obsRel (wRead (.int (-1)) (.int (-1)) vFalse (wInitJ (lit "ab") (some [.obj 62 "MR"]))) =
      ⟨some (lit "defz"), none, some [], some [], true, some (lit "strict"), [(lit "ab", 0)]⟩ ∧
    obsRel (wRead (.int (-1)) (.int (-1)) vFalse (wInitJ (lit "ab") (some [.obj 0 "BA", .obj 63 "M2"]))) =
      ⟨some (lit "abdef"), none, some [], some [], true, some (lit "strict"), [([120, 98, 1], 0)]⟩ ∧
    obsRel (wRead (.int (-1)) (.int (-1)) vFalse (wInitJ (lit "ab") (some [.obj 64 "M3"]))) =
      ⟨some (lit "def"), none, some [], some [], true,
        some (lit "Exception ignored in __release_buffer__ of M3:ValueError"), [(lit "ab", 0)]⟩ ∧
    obsRel (wRead (.int (-1)) (.int (-1)) vFalse (wInitJ (lit "ab") (some [.obj 65 "M4", .int 3]))) =
      ⟨none, some ("TypeError", "sequence item 1: expected a bytes-like object, int found"),
        some (lit "q"), some [], false,
        some (lit "Exception ignored in __release_buffer__ of M4:ValueError"), [(lit "ab", 0)]⟩ ∧
    obsRel (wRead (.int (-1)) (.int (-1)) vFalse (wInitJ (lit "ab") (some [.obj 66 "M5"]))) =
      ⟨some (lit "ab"), none, some [], some [], true,
        some (lit "Exception ignored in __release_buffer__ of M5:BufferError"), [(lit "xb", 0)]⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The unpacking at :510 -/

/-- A decoder answering `['a', 1, 2]` (an exact `list`) or a 3-item exact `dict`: `read()` raises
`ValueError("too many values to unpack (expected 2, got 3)")` (Python/ceval.c:2414-2421); an
object of a class named with 250 `T`s (no `__iter__`) raises "cannot unpack non-iterable T…
object" with the name cut to 200 bytes, and with 150 `é`s (2 bytes each) to 100 characters.
Checked on 3.15.2. -/
theorem wit_read_unpack_messages :
    errOf (wRead (.int (-1)) (.int (-1)) vFalse
      ((wInit [lit "ab"]).1, { (wInit [lit "ab"]).2 with fixed := some (.obj 80 "list") })).2 =
      some ("ValueError", "too many values to unpack (expected 2, got 3)") ∧
    errOf (wRead (.int (-1)) (.int (-1)) vFalse
      ((wInit [lit "ab"]).1, { (wInit [lit "ab"]).2 with fixed := some (.obj 82 "dict") })).2 =
      some ("ValueError", "too many values to unpack (expected 2, got 3)") ∧
    errOf (wRead (.int (-1)) (.int (-1)) vFalse
      ((wInit [lit "ab"]).1, { (wInit [lit "ab"]).2 with
        fixed := some (.obj 90 (String.ofList (List.replicate 250 'T'))) })).2 =
      some ("TypeError", "cannot unpack non-iterable " ++ String.ofList (List.replicate 200 'T') ++ " object") ∧
    errOf (wRead (.int (-1)) (.int (-1)) vFalse
      ((wInit [lit "ab"]).1, { (wInit [lit "ab"]).2 with
        fixed := some (.obj 91 (String.ofList (List.replicate 150 'é'))) })).2 =
      some ("TypeError", "cannot unpack non-iterable " ++ String.ofList (List.replicate 100 'é') ++ " object") := by
  decide +kernel

/-! ## The `firstline` promise -/

/-- **`read(size, firstline=True)` returns the lines before a decoding error that follows the first
line break** (docstring, codecs.py:473-476: "If firstline is true, and a UnicodeDecodeError happens
after the first line terminator in the input only the first line will be returned, the rest of the
input will be kept until the next call to read()"). Stated for the ASCII reader of this file over a
single chunk `b` whose decoding fails at `k` with at least two lines in `b[:k]`, and any `size >= 1`:
the call does not raise. -/
def ReadFirstlinePromise : Prop :=
  ∀ (b : Bytes) (k : Nat) (size : Int), 1 ≤ size →
    b.findIdx? (fun x => decide (128 ≤ x)) = some k →
    2 ≤ (StrSearch.strSplitlines (b.take k) true).length →
    errCls (wRead (.int size) (.int (-1)) vTrue (wInit [b])).2 = none

/-- Refuted: `read(72, firstline=True)` over `b"a\nb\nc\xff"` raises `UnicodeDecodeError`. The first
decode fails at 5 and is recovered (`'a\nb\nc'`, `b'\xff'` kept), but the buffer is shorter than 72,
so the loop reads on, decodes `b'\xff'` again, fails at 0, and `b''` has fewer than two lines, so
the error is re-raised; `readline()` calls `read(72, firstline=True)` and raises the same way, every
time. Checked on 3.15.2 and main. -/
theorem readFirstlinePromise_refuted : ¬ ReadFirstlinePromise := by
  intro h
  have := h [97, 10, 98, 10, 99, 255] 5 72 (by decide) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

/-- The same run, observed: `UnicodeDecodeError`, with `'a\nb\nc'` left in `charbuffer` and `b'\xff'`
in `bytebuffer`; `readline()` raises it too. -/
theorem wit_read_firstline_raises :
    (fun r : WS × Py Val => (errCls r.2, strV? r.1.1.charbuffer, bytesV? r.1.1.bytebuffer, r.1.2.reads))
      (wRead (.int 72) (.int (-1)) vTrue (wInit [[97, 10, 98, 10, 99, 255]])) =
      (some "UnicodeDecodeError", some [97, 10, 98, 10, 99], some [255], [72, 72]) ∧
    (fun r : WS × Py Val => (errCls r.2, strV? r.1.1.charbuffer))
      (wReadline .none vTrue (wInit [[97, 10, 98, 10, 99, 255]])) =
      (some "UnicodeDecodeError", some [97, 10, 98, 10, 99]) := by
  decide +kernel

/-! ## Row-level conjunctions -/

/-- `StreamReader.read`: the operations, the whole body and the `chars` bound. -/
def StreamReaderReadAll : Prop :=
  ReadOpsSpec ∧ ReadBAOpsSpec ∧ BytesJoinSpec ∧ JoinLiveViewSpec ∧ JoinReleaseSpec ∧ ReadUnpackSpec ∧
    ReadBodySpec ∧ ReadCharsBound

theorem streamReaderReadAll_proven : StreamReaderReadAll :=
  ⟨readOpsSpec_proven, readBAOpsSpec_proven, bytesJoinSpec_proven, joinLiveViewSpec_proven,
    joinReleaseSpec_proven, readUnpackSpec_proven, readBodySpec_proven, readCharsBound_proven⟩

/-- `StreamReader.readline`: the operations and the whole body, with `self.read` any callable; the
base `read` it calls by default (`srReadCall`) is pinned by `ReadBodySpec`. -/
def StreamReaderReadlineAll : Prop :=
  ReadOpsSpec ∧ ReadBAOpsSpec ∧ BytesJoinSpec ∧ ReadUnpackSpec ∧ ReadlineBodySpec ∧ ReadBodySpec

theorem streamReaderReadlineAll_proven : StreamReaderReadlineAll :=
  ⟨readOpsSpec_proven, readBAOpsSpec_proven, bytesJoinSpec_proven, readUnpackSpec_proven,
    readlineBodySpec_proven, readBodySpec_proven⟩

end PyLean.UnicodeObj.CodecsPy
