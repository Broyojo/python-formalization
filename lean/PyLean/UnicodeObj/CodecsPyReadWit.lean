import PyLean.UnicodeObj.CodecsPyReadProps

/-! Concrete runs of `StreamReader.read`/`readline` (Lib/codecs.py:457-610), each checked on CPython
3.15.2 with `class R(codecs.StreamReader): decode = codecs.ascii_decode` over a stream whose
`read(*args)` logs its arguments and answers the next chunk (then `b''`), and the refutation of the
`firstline` promise of `read`'s docstring.

The world: the stream is `Val.obj 7 "Stream"`, its chunks and the log of `read` arguments (`-1` for
`read()`) are the state; `decode` is `codecs.ascii_decode`: `(text, len(data))`, or
`UnicodeDecodeError` at the first byte `>= 0x80` (the message is abbreviated; `start` is that
index). -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

structure WW where
  chunks : List Bytes
  reads : List Int

abbrev WS := RS WW

def wStream : Val := .obj 7 "Stream"

def witRH : Hooks WS where
  add _ _ := PyS.raise' (.named "W" "add")
  index v := match v with
    | .obj 1 "bool" => PyS.pure' 1
    | .obj 0 "bool" => PyS.pure' 0
    | _ => PyS.raise' (.named "W" "index")
  truth v := match v with
    | .obj 1 "bool" => PyS.pure' true
    | .obj 0 "bool" => PyS.pure' false
    | _ => PyS.raise' (.named "W" "truth")
  str _ := PyS.raise' (.named "W" "str")
  slice _ _ := PyS.raise' (.named "W" "slice")
  item0 _ := PyS.raise' (.named "W" "item0")
  iter _ := PyS.raise' (.named "W" "iter")
  ownIter _ := false
  noIter _ := true
  next _ := PyS.raise' (.named "W" "next")
  method v name as := fun s =>
    match v, name, as with
    | .obj 7 "Stream", "read", args =>
      let arg : Int := match args with
        | [.int n] => n
        | _ => -1
      let w := s.2
      match w.chunks with
      | [] => ((s.1, { w with reads := w.reads ++ [arg] }), .ok (.bytes []))
      | c :: rest => ((s.1, { chunks := rest, reads := w.reads ++ [arg] }), .ok (.bytes c))
    | _, _, _ => (s, .error (.named "W" "method"))
  call _ _ _ := PyS.raise' (.named "W" "call")

/-- The message of the model's `ascii_decode` error at `k`. -/
def asciiMsg (k : Nat) : String := s!"'ascii' codec can't decode at position {k}"

def asciiDecode (data : Val) : PyS WS Val := fun s =>
  match data with
  | .bytes b =>
    match b.findIdx? (fun x => decide (128 ≤ x)) with
    | none => (s, .ok (.tuple 0 [.str b, .int b.length] true))
    | some k => (s, .error (.named "UnicodeDecodeError" (asciiMsg k)))
  | _ => (s, .error (.typeError "a bytes-like object is required"))

def witRX : RX WS where
  decode data _ := asciiDecode data
  ude e := match e with
    | .named "UnicodeDecodeError" m => ((List.range 16).find? (fun k => asciiMsg k == m)).map Int.ofNat
    | _ => none
  cmp _ _ _ := PyS.raise' (.named "W" "cmp")
  len _ := PyS.raise' (.named "W" "len")
  sliceTo _ _ := PyS.raise' (.named "W" "sliceTo")
  iadd _ _ := PyS.raise' (.named "W" "iadd")
  imul _ _ := PyS.raise' (.named "W" "imul")
  splitlines _ _ := PyS.raise' (.named "W" "splitlines")
  join _ _ := PyS.raise' (.named "W" "join")
  buffer _ := PyS.pure' none

/-- A fresh reader (`__init__` with `errors='strict'`) over these chunks. -/
def wInit (chunks : List Bytes) : WS :=
  ({ stream := wStream, errors := .str (lit "strict"), bytebuffer := .bytes [], empty := .str [],
     charbuffer := .str [], linebuffer := none }, { chunks, reads := [] })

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

/-! ## The `firstline` promise -/

/-- **`read(size, firstline=True)` returns the lines before a decoding error that follows the first
line break** (docstring, codecs.py:472-475: "If firstline is true, and a UnicodeDecodeError happens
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
def StreamReaderReadAll : Prop := ReadOpsSpec ∧ ReadBodySpec ∧ ReadCharsBound

theorem streamReaderReadAll_proven : StreamReaderReadAll :=
  ⟨readOpsSpec_proven, readBodySpec_proven, readCharsBound_proven⟩

/-- `StreamReader.readline`: the operations and the whole body, with `self.read` any callable; the
base `read` it calls by default (`srReadCall`) is pinned by `ReadBodySpec`. -/
def StreamReaderReadlineAll : Prop := ReadOpsSpec ∧ ReadlineBodySpec ∧ ReadBodySpec

theorem streamReaderReadlineAll_proven : StreamReaderReadlineAll :=
  ⟨readOpsSpec_proven, readlineBodySpec_proven, readBodySpec_proven⟩

end PyLean.UnicodeObj.CodecsPy
