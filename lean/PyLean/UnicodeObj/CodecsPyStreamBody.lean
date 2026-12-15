import PyLean.UnicodeObj.CodecsPyStreamProps

/-! The bodies of the stream wrappers, `open` and `EncodedFile` (Lib/codecs.py:349-971, outside
`StreamReader.read`/`readline`), each as the exact sequence of its steps over every class, world,
argument and state. The steps are the primitives of `StreamAttrSpec` and `StreamOpsSpec`, the
reviewed `unpack2`/`truthV`/`addV`, and hooks called with exactly the source's arguments; `Step`
stops at the first exception with the state it left. -/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-- **StreamWriter's methods.** `__init__(stream, errors)` stores `stream` then `errors` and
returns `None`; `write(object)` looks up `self.encode`, reads `self.errors`, calls
`encode(object, errors)`, unpacks the answer into two, reads `self.stream` and calls its
`write` with the first item only, returning `None` whatever `write` answered; `writelines(list)`
looks up `self.write`, joins `list` with `''` and calls `write` on the result once; `seek(offset,
whence)` calls `self.stream.seek(offset, whence)` and then, only when `whence == 0` and then
`offset == 0` hold (in that order, `offset` not compared when `whence` is not 0), `self.reset()`.
Each returns `None` unless a step raises. -/
def StreamWriterSpec : Prop :=
  ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ),
    (∀ stream errors, swInit stream errors s =
      ((Codecs.dictSet (Codecs.dictSet s.1 "stream" stream) "errors" errors, s.2), .ok .none)) ∧
    (∀ object, swWrite C H X object s =
      Step (selfMeth C X "encode") s fun s1 enc =>
      Step (selfGet C X "errors") s1 fun s2 errs =>
      Step (callC H enc [object, errs]) s2 fun s3 r =>
      Step (unpack2 H r) s3 fun s4 p =>
      Step (selfGet C X "stream") s4 fun s5 st =>
      Step (H.method st "write" [p.1]) s5 fun s6 _ => Done s6 .none) ∧
    (∀ fuel lst, swWritelines C H X fuel lst s =
      Step (selfMeth C X "write") s fun s1 w =>
      Step (strJoin H fuel lst) s1 fun s2 j =>
      Step (callC H w [.str j]) s2 fun s3 _ => Done s3 .none) ∧
    (∀ offset whence, swSeek C H X offset whence s =
      Step (selfGet C X "stream") s fun s1 st =>
      Step (H.method st "seek" [offset, whence]) s1 fun s2 _ =>
      Step (eqZero X whence) s2 fun s3 z1 =>
      if z1 then
        Step (eqZero X offset) s3 fun s4 z2 =>
        if z2 then
          Step (selfMeth C X "reset") s4 fun s5 r =>
          Step (callC H r []) s5 fun s6 _ => Done s6 .none
        else Done s4 .none
      else Done s3 .none) ∧
    -- the common case: a class `encode` function, `errors` and `stream` in the `__dict__`
    (∀ object b f errs st i data n s1 s2,
      s.1.lookup "encode" = none → C.attr "encode" = some (.fn b f) →
      s.1.lookup "errors" = some errs → f [object, errs] s = (s1, .ok (.tuple i [data, n] true)) →
      s1.1.lookup "stream" = some st → H.method st "write" [data] s1 = (s2, .ok .none) →
      swWrite C H X object s = (s2, .ok .none))

theorem streamWriterSpec_proven : StreamWriterSpec := by
  intro σ C H X s
  refine ⟨fun stream errors => rfl, fun object => ?_, fun fuel lst => ?_, fun offset whence => ?_, ?_⟩
  · simp only [Step_eq_bind]; rfl
  · simp only [Step_eq_bind]; rfl
  · simp only [swSeek, Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases selfGet C X "stream" s with ⟨s1, _ | st⟩
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases H.method st "seek" [offset, whence] s1 with ⟨s2, _ | _⟩
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases eqZero X whence s2 with ⟨s3, _ | (_ | _)⟩
    · rfl
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases eqZero X offset s3 with ⟨s4, _ | (_ | _)⟩
    · rfl
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases selfMeth C X "reset" s4 with ⟨s5, _ | r⟩
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases callC H r [] s5 with ⟨s6, _ | _⟩ <;> rfl
  intro object b f errs st i data n s1 s2 h1 h2 h3 h4 h5 h6
  simp [swWrite, PyS.bind', selfMeth, selfGet, selfFind, h1, h2, h3, h4, h5, h6, callC, unpack2,
    PyS.pure']

/-- **`__exit__` and `__reduce_ex__` of all four wrappers.** `__exit__(type, value, tb)` reads
`self.stream`, calls its `close()` and returns `None` whatever `close` answered (so a true answer
does not swallow the exception of the `with` block); `__reduce_ex__(proto)` raises `TypeError`
"can't serialize C" with `C` the class's `__name__`, changing nothing. -/
def StreamExitReduceSpec : Prop :=
  ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ),
    wExit C H X s =
      Step (selfGet C X "stream") s (fun s1 st => Step (H.method st "close" []) s1 fun s2 _ => Done s2 .none) ∧
    (∀ s1 st s2 r, selfGet C X "stream" s = (s1, .ok st) → H.method st "close" [] s1 = (s2, .ok r) →
      wExit C H X s = (s2, .ok .none)) ∧
    wReduceEx C s = (s, .error (.typeError s!"can't serialize {C.name}"))

theorem streamExitReduceSpec_proven : StreamExitReduceSpec := by
  intro σ C H X s
  refine ⟨by simp only [Step_eq_bind]; rfl, fun s1 st s2 r h1 h2 => ?_, rfl⟩
  simp [wExit, PyS.bind', h1, h2, PyS.pure']

/-- **StreamReader outside read and readline.** `__init__(stream, errors)` stores `stream`,
`errors`, `bytebuffer = b''`, then calls `self.charbuffertype()` (`str()` is `''`), stores it as
`_empty_charbuffer`, reads it back into `charbuffer`, and stores `linebuffer = None`; `reset()`
stores `bytebuffer = b''`, `charbuffer = self._empty_charbuffer` (read at that point),
`linebuffer = None`; `seek(offset, whence)` calls `self.stream.seek(offset, whence)` and then
`self.reset()` always; `__next__()` calls `self.readline()` and returns a true line, raising
`StopIteration` for a false one; `readlines(sizehint, keepends)` calls `self.read()` with no
argument and returns `data.splitlines(keepends)` (`sizehint` unused). For the base class on a fresh
instance, `__init__` leaves exactly `stream, errors, bytebuffer=b'', _empty_charbuffer='',
charbuffer='', linebuffer=None`. -/
def StreamReaderMiscSpec : Prop :=
  ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ),
    (∀ stream errors, srInit C H X stream errors s =
      let d1 := Codecs.dictSet (Codecs.dictSet (Codecs.dictSet s.1 "stream" stream) "errors" errors)
        "bytebuffer" (.bytes [])
      Step (selfMeth C X "charbuffertype") (d1, s.2) fun s1 cbt =>
      Step (callC H cbt []) s1 fun s2 e =>
      Step (selfGet C X "_empty_charbuffer") (Codecs.dictSet s2.1 "_empty_charbuffer" e, s2.2) fun s3 e' =>
      Done (Codecs.dictSet (Codecs.dictSet s3.1 "charbuffer" e') "linebuffer" .none, s3.2) .none) ∧
    (∀ stream errors, s.1 = [] → C.attr "charbuffertype" = some .strType →
      srInit C H X stream errors s =
        (([("stream", stream), ("errors", errors), ("bytebuffer", .bytes []), ("_empty_charbuffer", .str []),
           ("charbuffer", .str []), ("linebuffer", .none)], s.2), .ok .none)) ∧
    (srReset C X s =
      Step (selfGet C X "_empty_charbuffer") (Codecs.dictSet s.1 "bytebuffer" (.bytes []), s.2) fun s1 e =>
      Done (Codecs.dictSet (Codecs.dictSet s1.1 "charbuffer" e) "linebuffer" .none, s1.2) .none) ∧
    (∀ offset whence, srSeek C H X offset whence s =
      Step (selfGet C X "stream") s fun s1 st =>
      Step (H.method st "seek" [offset, whence]) s1 fun s2 _ =>
      Step (selfMeth C X "reset") s2 fun s3 r =>
      Step (callC H r []) s3 fun s4 _ => Done s4 .none) ∧
    (srNext C H X s =
      Step (selfMeth C X "readline") s fun s1 rl =>
      Step (callC H rl []) s1 fun s2 line =>
      Step (truthV H line) s2 fun s3 t =>
      if t then Done s3 line else (s3, .error (.named "StopIteration" ""))) ∧
    (∀ keepends, srReadlines C H X keepends s =
      Step (selfMeth C X "read") s fun s1 rd =>
      Step (callC H rd []) s1 fun s2 data =>
      splitlinesV H X data keepends false s2)

theorem streamReaderMiscSpec_proven : StreamReaderMiscSpec := by
  intro σ C H X s
  refine ⟨fun stream errors => ?_, fun stream errors h0 hc => ?_, ?_, fun offset whence => ?_, ?_,
    fun keepends => ?_⟩
  · simp only [Step_eq_bind]; rfl
  · obtain ⟨d, w⟩ := s
    simp only at h0
    subst h0
    simp (config := { decide := true }) [srInit, PyS.bind', setA, Codecs.dictSet, selfMeth, selfFind, hc,
      callC, PyS.pure', selfGet, List.lookup]
  · simp only [Step_eq_bind]; rfl
  · simp only [Step_eq_bind]; rfl
  · simp only [srNext, Step, PyS.bind_eq, PyS.bind', Done]
    rcases selfMeth C X "readline" s with ⟨s1, _ | rl⟩
    · rfl
    · simp only
      rcases callC H rl [] s1 with ⟨s2, _ | line⟩
      · rfl
      · simp only
        rcases truthV H line s2 with ⟨s3, _ | (_ | _)⟩ <;> rfl
  · simp only [Step_eq_bind]; rfl

/-- **StreamReaderWriter.** `__init__(stream, Reader, Writer, errors)` stores `stream`, calls
`Reader(stream, errors)` and stores the result as `reader`, then the same for `Writer`/`writer`,
then stores `errors`; `__next__()` is `next(self.reader)`; `reset()` calls
`self.reader.reset()` then `self.writer.reset()`; `seek(offset, whence)` calls
`self.stream.seek(offset, whence)`, `self.reader.reset()`, and only when `whence == 0` and then
`offset == 0`, `self.writer.reset()`; `reset` and `seek` return `None`. -/
def StreamRWSpec : Prop :=
  ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ),
    (∀ stream reader writer errors, srwInit H stream reader writer errors s =
      Step (H.call reader [stream, errors] []) (Codecs.dictSet s.1 "stream" stream, s.2) fun s1 r =>
      Step (H.call writer [stream, errors] []) (Codecs.dictSet s1.1 "reader" r, s1.2) fun s2 w =>
      Done (Codecs.dictSet (Codecs.dictSet s2.1 "writer" w) "errors" errors, s2.2) .none) ∧
    (srwNext C H X s = Step (selfGet C X "reader") s fun s1 r => nextB H r s1) ∧
    (srwReset C H X s =
      Step (selfGet C X "reader") s fun s1 r =>
      Step (H.method r "reset" []) s1 fun s2 _ =>
      Step (selfGet C X "writer") s2 fun s3 w =>
      Step (H.method w "reset" []) s3 fun s4 _ => Done s4 .none) ∧
    (∀ offset whence, srwSeek C H X offset whence s =
      Step (selfGet C X "stream") s fun s1 st =>
      Step (H.method st "seek" [offset, whence]) s1 fun s2 _ =>
      Step (selfGet C X "reader") s2 fun s3 r =>
      Step (H.method r "reset" []) s3 fun s4 _ =>
      Step (eqZero X whence) s4 fun s5 z1 =>
      if z1 then
        Step (eqZero X offset) s5 fun s6 z2 =>
        if z2 then
          Step (selfGet C X "writer") s6 fun s7 w =>
          Step (H.method w "reset" []) s7 fun s8 _ => Done s8 .none
        else Done s6 .none
      else Done s5 .none) ∧
    -- `next()` of a builtin reader and of a user iterator
    (∀ r, s.1.lookup "reader" = some r →
      (match r with | .none | .int _ | .str _ | .bytes _ | .bytearray _ | .tuple _ _ true => true | _ => false) = true →
      srwNext C H X s = (s, .error (.typeError s!"'{r.tpName}' object is not an iterator"))) ∧
    (∀ r s1, s.1.lookup "reader" = some r → userV r = true →
      (H.next r s = (s1, .ok none) → srwNext C H X s = (s1, .error (.named "StopIteration" ""))) ∧
      (∀ v, H.next r s = (s1, .ok (some v)) → srwNext C H X s = (s1, .ok v)) ∧
      (∀ e, H.next r s = (s1, .error e) → srwNext C H X s = (s1, .error e)))

theorem streamRWSpec_proven : StreamRWSpec := by
  intro σ C H X s
  refine ⟨fun stream reader writer errors => ?_, ?_, ?_,
    fun offset whence => ?_, fun r h hb => ?_, fun r s1 h hu => ⟨fun hn => ?_, fun v hn => ?_, fun e hn => ?_⟩⟩
  · simp only [Step_eq_bind]; rfl
  · simp only [Step_eq_bind]; rfl
  · simp only [Step_eq_bind]; rfl
  · simp only [srwSeek, Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases selfGet C X "stream" s with ⟨s1, _ | st⟩
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases H.method st "seek" [offset, whence] s1 with ⟨s2, _ | _⟩
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases selfGet C X "reader" s2 with ⟨s2', _ | rd⟩
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases H.method rd "reset" [] s2' with ⟨s2'', _ | _⟩
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases eqZero X whence s2'' with ⟨s3, _ | (_ | _)⟩
    · rfl
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases eqZero X offset s3 with ⟨s4, _ | (_ | _)⟩
    · rfl
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases selfGet C X "writer" s4 with ⟨s5, _ | w⟩
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases H.method w "reset" [] s5 with ⟨s6, _ | _⟩ <;> rfl
  · have hg : selfGet C X "reader" s = (s, .ok r) := by simp [selfGet, selfFind, h]
    cases r with
    | tuple id items ex =>
      cases ex
      · simp at hb
      · simp [srwNext, PyS.bind', hg, nextB, PyS.raise']
    | obj id tp => simp at hb
    | _ => simp [srwNext, PyS.bind', hg, nextB, PyS.raise']
  all_goals
    have hg : selfGet C X "reader" s = (s, .ok r) := by simp [selfGet, selfFind, h]
    cases r with
    | obj id tp => simp [srwNext, PyS.bind', hg, nextB, hn, PyS.pure', PyS.raise']
    | tuple id items ex =>
      cases ex
      · simp [srwNext, PyS.bind', hg, nextB, hn, PyS.pure', PyS.raise']
      · simp [userV] at hu
    | _ => simp [userV] at hu

/-- **StreamRecoder.** `__init__(stream, encode, decode, Reader, Writer, errors)` stores `stream`,
`encode`, `decode`, then `reader = Reader(stream, errors)`, `writer = Writer(stream, errors)`,
`errors`; the recoding step `data, n = self.encode(data, self.errors)` (or `decode`) looks the
method up, reads `errors`, calls, unpacks into two and keeps the first; `read(size)` is
`self.reader.read(size)` then `encode`; `readline(size)` calls `self.reader.readline()` with no
argument when `size is None` and with `size` otherwise, then `encode`; `readlines(sizehint)` calls
`self.reader.read()` (no argument), `encode`, then `splitlines(keepends=True)` by keyword;
`__next__` is `next(self.reader)` then `encode`; `write(data)` is `decode` then
`self.writer.write(...)`, returning its answer; `writelines(list)` joins with `b''`, `decode`s and
writes the same way; `seek(offset, whence)` calls `self.reader.seek(offset, whence)` then
`self.writer.seek(offset, whence)` and returns `None`; `reset` is StreamReaderWriter's body. -/
def StreamRecoderSpec : Prop :=
  ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ),
    (∀ stream encode decode reader writer errors, recInit H stream encode decode reader writer errors s =
      Step (H.call reader [stream, errors] [])
        (Codecs.dictSet (Codecs.dictSet (Codecs.dictSet s.1 "stream" stream) "encode" encode) "decode" decode, s.2)
        fun s1 r =>
      Step (H.call writer [stream, errors] []) (Codecs.dictSet s1.1 "reader" r, s1.2) fun s2 w =>
      Done (Codecs.dictSet (Codecs.dictSet s2.1 "writer" w) "errors" errors, s2.2) .none) ∧
    (∀ meth data, recCode C H X meth data s =
      Step (selfMeth C X meth) s fun s1 f =>
      Step (selfGet C X "errors") s1 fun s2 errs =>
      Step (callC H f [data, errs]) s2 fun s3 r =>
      Step (unpack2 H r) s3 fun s4 p => Done s4 p.1) ∧
    (∀ size, recRead C H X size s =
      Step (selfGet C X "reader") s fun s1 rd =>
      Step (H.method rd "read" [size]) s1 fun s2 data => recCode C H X "encode" data s2) ∧
    (recReadline C H X .none s =
      Step (selfGet C X "reader") s fun s1 rd =>
      Step (H.method rd "readline" []) s1 fun s2 data => recCode C H X "encode" data s2) ∧
    (∀ size, size ≠ .none → recReadline C H X size s =
      Step (selfGet C X "reader") s fun s1 rd =>
      Step (H.method rd "readline" [size]) s1 fun s2 data => recCode C H X "encode" data s2) ∧
    (recReadlines C H X s =
      Step (selfGet C X "reader") s fun s1 rd =>
      Step (H.method rd "read" []) s1 fun s2 data =>
      Step (recCode C H X "encode" data) s2 fun s3 d => splitlinesV H X d vTrue true s3) ∧
    (recNext C H X s =
      Step (selfGet C X "reader") s fun s1 rd =>
      Step (nextB H rd) s1 fun s2 data => recCode C H X "encode" data s2) ∧
    (∀ data, recWrite C H X data s =
      Step (recCode C H X "decode" data) s fun s1 d =>
      Step (selfGet C X "writer") s1 fun s2 w => H.method w "write" [d] s2) ∧
    (∀ fuel lst, recWritelines C H X fuel lst s =
      Step (bytesJoin H X fuel lst) s fun s1 j =>
      Step (recCode C H X "decode" (.bytes j)) s1 fun s2 d =>
      Step (selfGet C X "writer") s2 fun s3 w => H.method w "write" [d] s3) ∧
    (∀ offset whence, recSeek C H X offset whence s =
      Step (selfGet C X "reader") s fun s1 r =>
      Step (H.method r "seek" [offset, whence]) s1 fun s2 _ =>
      Step (selfGet C X "writer") s2 fun s3 w =>
      Step (H.method w "seek" [offset, whence]) s3 fun s4 _ => Done s4 .none)

theorem streamRecoderSpec_proven : StreamRecoderSpec := by
  intro σ C H X s
  refine ⟨fun stream encode decode reader writer errors => ?_, fun meth data => ?_, fun size => ?_, ?_,
    fun size hs => ?_, ?_, ?_, fun data => ?_, fun fuel lst => ?_, fun offset whence => ?_⟩
  all_goals try (simp only [Step_eq_bind]; rfl)
  cases size with
  | none => exact absurd rfl hs
  | _ => simp only [Step_eq_bind]; rfl

/-- **codecs.open and codecs.EncodedFile.** `open(filename, mode, encoding, errors, buffering)`
first calls `warnings.warn(...)` (an "error" filter makes it raise, and nothing else happens);
with an `encoding` that is not `None` and `'b' not in mode` (`str` substring test; the `bytes`,
`None` and `int` `TypeError`s) the mode becomes `mode + 'b'`; then `builtins.open(filename, mode,
buffering)` is called with exactly those three arguments; with `encoding is None` its file is
returned as is; otherwise `lookup(encoding)`, `info.streamreader`, `info.streamwriter`,
`StreamReaderWriter(file, sr, sw, errors)` and `srw.encoding = encoding` run in order and `srw` is
returned, and an exception in any of them (of any class) calls `file.close()` and is raised again,
unless `close()` raises, whose exception then propagates. `EncodedFile(file, data_encoding,
file_encoding, errors)` takes `file_encoding = data_encoding` when it is `None`, looks up both
(data first), reads `encode`, `decode` of the first and `streamreader`, `streamwriter` of the
second, calls `StreamRecoder(file, encode, decode, streamreader, streamwriter, errors)`, sets
`data_encoding` then `file_encoding` on it and returns it; nothing is closed on failure. -/
def CodecsOpenSpec : Prop :=
  ∀ (σ : Type) (H : Hooks σ) (X : SX σ) (bopen srwCls recCls : Val) (s : σ),
    (∀ filename mode errors buffering, cOpen H X bopen srwCls filename mode .none errors buffering s =
      Step X.warnOpen s fun s1 _ => H.call bopen [filename, mode, buffering] [] s1) ∧
    (∀ filename mode encoding errors buffering, encoding ≠ .none →
      cOpen H X bopen srwCls filename mode encoding errors buffering s =
      Step X.warnOpen s fun s1 _ =>
      Step (hasB H X mode) s1 fun s2 hb =>
      Step (if hb then PyS.pure' mode else addV H mode (.str [98])) s2 fun s3 mode' =>
      Step (H.call bopen [filename, mode', buffering] []) s3 fun s4 file =>
      let body : σ × Py Val := Step (X.lookup encoding) s4 fun s5 info =>
        Step (X.getattr info (lit "streamreader")) s5 fun s6 sr =>
        Step (X.getattr info (lit "streamwriter")) s6 fun s7 sw =>
        Step (H.call srwCls [file, sr, sw, errors] []) s7 fun s8 srw =>
        Step (X.setattr srw "encoding" encoding) s8 fun s9 _ => Done s9 srw
      match body with
      | (s9, .ok srw) => (s9, .ok srw)
      | (s9, .error e) =>
        match H.method file "close" [] s9 with
        | (s10, .ok _) => (s10, .error e)
        | (s10, .error e2) => (s10, .error e2)) ∧
    (∀ m, hasB H X (.str m) s = (s, .ok (m.contains 98))) ∧
    (∀ m, (m = .bytes [] ∨ ∃ b, m = .bytes b ∨ m = .bytearray b) →
      hasB H X m s = (s, .error (.typeError "a bytes-like object is required, not 'str'"))) ∧
    (hasB H X .none s = (s, .error (.typeError "argument of type 'NoneType' is not a container or iterable"))) ∧
    (∀ n, hasB H X (.int n) s = (s, .error (.typeError "argument of type 'int' is not a container or iterable"))) ∧
    (∀ file dataEnc fileEnc errors, encodedFile H X recCls file dataEnc fileEnc errors s =
      let fe := match fileEnc with | .none => dataEnc | e => e
      Step (X.lookup dataEnc) s fun s1 di =>
      Step (X.lookup fe) s1 fun s2 fi =>
      Step (X.getattr di (lit "encode")) s2 fun s3 e =>
      Step (X.getattr di (lit "decode")) s3 fun s4 d =>
      Step (X.getattr fi (lit "streamreader")) s4 fun s5 r =>
      Step (X.getattr fi (lit "streamwriter")) s5 fun s6 w =>
      Step (H.call recCls [file, e, d, r, w, errors] []) s6 fun s7 sr =>
      Step (X.setattr sr "data_encoding" dataEnc) s7 fun s8 _ =>
      Step (X.setattr sr "file_encoding" fe) s8 fun s9 _ => Done s9 sr)

theorem codecsOpenSpec_proven : CodecsOpenSpec := by
  intro σ H X bopen srwCls recCls s
  refine ⟨fun filename mode errors buffering => ?_, fun filename mode encoding errors buffering he => ?_,
    fun m => rfl, fun m hm => ?_, rfl, fun n => rfl, fun file dataEnc fileEnc errors => ?_⟩
  · simp only [cOpen, Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases X.warnOpen s with ⟨s1, _ | _⟩
    · rfl
    simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
    rcases H.call bopen [filename, mode, buffering] [] s1 with ⟨s2, _ | _⟩ <;> rfl
  · cases encoding with
    | none => exact absurd rfl he
    | _ =>
      simp only [cOpen, Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
      rcases X.warnOpen s with ⟨s1, _ | _⟩
      · rfl
      simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
      rcases hasB H X mode s1 with ⟨s2, _ | (_ | _)⟩
      · rfl
      · simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
        rcases addV H mode (.str [98]) s2 with ⟨s3, _ | mode'⟩
        · rfl
        simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
        rcases H.call bopen [filename, mode', buffering] [] s3 with ⟨s4, _ | file⟩
        · rfl
        · rfl
      · simp only [Step, Done, PyS.bind_eq, PyS.bind', PyS.pure_eq, PyS.pure', ite_true, ite_false, Bool.false_eq_true]
        rcases H.call bopen [filename, mode, buffering] [] s2 with ⟨s4, _ | file⟩
        · rfl
        · rfl
  · rcases hm with h | ⟨b, h | h⟩ <;> subst h <;> rfl
  · simp only [Step_eq_bind]; rfl

/-! ## StreamReaderWriter's delegating methods and StreamRecoder.reset, one statement each -/

theorem selfGet_dict {σ : Type} (C : SCls σ) (X : SX (St σ)) (s : St σ) (n : String) (v : Val)
    (h : s.1.lookup n = some v) : selfGet C X n s = (s, .ok v) := by
  simp [selfGet, selfFind, h]

/-- **StreamReaderWriter.read** (codecs.py:708-710, `return self.reader.read(size)`). For every
class, world, `size` and state: `self.reader` is read (`StreamAttrSpec`: `__dict__`, class,
`__getattr__`), its exception the result; then that object's `read` is called with exactly the one
positional argument `size`, and its value or exception is the result, with the state it left. When
`reader` is in the instance `__dict__`, the result is exactly `reader.read(size)` from the start
state. -/
def SrwReadSpec : Prop :=
  StreamAttrSpec ∧
  ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ) (size : Val),
    srwRead C H X size s = Step (selfGet C X "reader") s (fun s1 r => H.method r "read" [size] s1) ∧
    (∀ r, s.1.lookup "reader" = some r → srwRead C H X size s = H.method r "read" [size] s)

theorem srwReadSpec_proven : SrwReadSpec := by
  refine ⟨streamAttrSpec_proven, fun σ C H X s size => ⟨?_, fun r h => ?_⟩⟩
  · simp only [Step_eq_bind]; rfl
  · show PyS.bind' _ _ s = _
    simp [PyS.bind', selfGet_dict C X s _ r h]

/-- **StreamReaderWriter.readline** (codecs.py:712-714,
`return self.reader.readline(size, keepends)`). For every class, world, `size`, `keepends` and
state: `self.reader` is read, its exception the result; then its `readline` is called with exactly
the two positional arguments `size, keepends` in that order, and its value or exception is the
result. With `reader` in the instance `__dict__` the result is `reader.readline(size, keepends)`. -/
def SrwReadlineSpec : Prop :=
  StreamAttrSpec ∧
  ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ) (size keepends : Val),
    srwReadline C H X size keepends s =
      Step (selfGet C X "reader") s (fun s1 r => H.method r "readline" [size, keepends] s1) ∧
    (∀ r, s.1.lookup "reader" = some r →
      srwReadline C H X size keepends s = H.method r "readline" [size, keepends] s)

theorem srwReadlineSpec_proven : SrwReadlineSpec := by
  refine ⟨streamAttrSpec_proven, fun σ C H X s size keepends => ⟨?_, fun r h => ?_⟩⟩
  · simp only [Step_eq_bind]; rfl
  · show PyS.bind' _ _ s = _
    simp [PyS.bind', selfGet_dict C X s _ r h]

/-- **StreamReaderWriter.readlines** (codecs.py:716-718,
`return self.reader.readlines(sizehint, keepends)`). For every class, world, `sizehint`, `keepends`
and state: `self.reader` is read, its exception the result; then its `readlines` is called with
exactly `sizehint, keepends` positionally, in that order, and its value or exception is the
result. With `reader` in the instance `__dict__` the result is
`reader.readlines(sizehint, keepends)`. -/
def SrwReadlinesSpec : Prop :=
  StreamAttrSpec ∧
  ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ) (sizehint keepends : Val),
    srwReadlines C H X sizehint keepends s =
      Step (selfGet C X "reader") s (fun s1 r => H.method r "readlines" [sizehint, keepends] s1) ∧
    (∀ r, s.1.lookup "reader" = some r →
      srwReadlines C H X sizehint keepends s = H.method r "readlines" [sizehint, keepends] s)

theorem srwReadlinesSpec_proven : SrwReadlinesSpec := by
  refine ⟨streamAttrSpec_proven, fun σ C H X s sizehint keepends => ⟨?_, fun r h => ?_⟩⟩
  · simp only [Step_eq_bind]; rfl
  · show PyS.bind' _ _ s = _
    simp [PyS.bind', selfGet_dict C X s _ r h]

/-- **StreamReaderWriter.write** (codecs.py:728-730, `return self.writer.write(data)`). For every
class, world, `data` and state: `self.writer` (not `self.reader`, not `self.stream`) is read, its
exception the result; then its `write` is called with exactly `data`, and its value (not `None`)
or exception is the result. With `writer` in the instance `__dict__` the result is
`writer.write(data)`. -/
def SrwWriteSpec : Prop :=
  StreamAttrSpec ∧
  ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ) (data : Val),
    srwWrite C H X data s = Step (selfGet C X "writer") s (fun s1 w => H.method w "write" [data] s1) ∧
    (∀ w, s.1.lookup "writer" = some w → srwWrite C H X data s = H.method w "write" [data] s)

theorem srwWriteSpec_proven : SrwWriteSpec := by
  refine ⟨streamAttrSpec_proven, fun σ C H X s data => ⟨?_, fun w h => ?_⟩⟩
  · simp only [Step_eq_bind]; rfl
  · show PyS.bind' _ _ s = _
    simp [PyS.bind', selfGet_dict C X s _ w h]

/-- **StreamReaderWriter.writelines** (codecs.py:732-734, `return self.writer.writelines(list)`).
For every class, world, `list` and state: `self.writer` is read, its exception the result; then its
`writelines` (not `write`, and no join here) is called with exactly `list`, and its value or
exception is the result. With `writer` in the instance `__dict__` the result is
`writer.writelines(list)`. -/
def SrwWritelinesSpec : Prop :=
  StreamAttrSpec ∧
  ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ) (lst : Val),
    srwWritelines C H X lst s =
      Step (selfGet C X "writer") s (fun s1 w => H.method w "writelines" [lst] s1) ∧
    (∀ w, s.1.lookup "writer" = some w → srwWritelines C H X lst s = H.method w "writelines" [lst] s)

theorem srwWritelinesSpec_proven : SrwWritelinesSpec := by
  refine ⟨streamAttrSpec_proven, fun σ C H X s lst => ⟨?_, fun w h => ?_⟩⟩
  · simp only [Step_eq_bind]; rfl
  · show PyS.bind' _ _ s = _
    simp [PyS.bind', selfGet_dict C X s _ w h]

/-- **StreamRecoder.reset** (codecs.py:857-860). For every class, world and state: `self.reader` is
read and its `reset()` called with no argument, then `self.writer` is read and its `reset()` called,
in that order, and the result is `None` whatever the two answered; the first exception (reading
`reader`, `reader.reset()`, reading `writer`, `writer.reset()`) is the result with the state it
left, so `writer` is not touched when `reader.reset()` raises. With both in the instance `__dict__`:
`reader.reset()` from the start state, then `writer.reset()` from the state it left. -/
def RecResetSpec : Prop :=
  StreamAttrSpec ∧
  ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ),
    recReset C H X s =
      Step (selfGet C X "reader") s (fun s1 r =>
      Step (H.method r "reset" []) s1 fun s2 _ =>
      Step (selfGet C X "writer") s2 fun s3 w =>
      Step (H.method w "reset" []) s3 fun s4 _ => Done s4 .none) ∧
    (∀ r w, s.1.lookup "reader" = some r → s.1.lookup "writer" = some w →
      (∀ s1 e, H.method r "reset" [] s = (s1, .error e) → recReset C H X s = (s1, .error e)) ∧
      (∀ s1 a, H.method r "reset" [] s = (s1, .ok a) → s1.1 = s.1 →
        recReset C H X s = Step (H.method w "reset" []) s1 (fun s2 _ => Done s2 .none)))

theorem recResetSpec_proven : RecResetSpec := by
  have hm : ∀ (σ : Type) (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (s : St σ),
      recReset C H X s =
        Step (selfGet C X "reader") s (fun s1 r =>
        Step (H.method r "reset" []) s1 fun s2 _ =>
        Step (selfGet C X "writer") s2 fun s3 w =>
        Step (H.method w "reset" []) s3 fun s4 _ => Done s4 .none) := by
    intro σ C H X s; simp only [Step_eq_bind]; rfl
  refine ⟨streamAttrSpec_proven, fun σ C H X s => ⟨hm σ C H X s, fun r w hr hw => ⟨fun s1 e he => ?_, fun s1 a ha hd => ?_⟩⟩⟩
  · rw [hm]; simp only [Step, selfGet_dict C X s _ r hr, he]
  · have hw1 : s1.1.lookup "writer" = some w := by rw [hd]; exact hw
    rw [hm]; simp only [Step, selfGet_dict C X s _ r hr, ha, selfGet_dict C X s1 _ w hw1]

/-! ## Registry statements: each body with the primitives it is stated over -/

def StreamWriterAll : Prop := StreamAttrSpec ∧ StreamOpsSpec ∧ StreamWriterSpec
theorem streamWriterAll_proven : StreamWriterAll :=
  ⟨streamAttrSpec_proven, streamOpsSpec_proven, streamWriterSpec_proven⟩

def StreamExitAll : Prop := StreamAttrSpec ∧ StreamExitReduceSpec
theorem streamExitAll_proven : StreamExitAll := ⟨streamAttrSpec_proven, streamExitReduceSpec_proven⟩

def StreamReaderAll : Prop := StreamAttrSpec ∧ StreamOpsSpec ∧ StreamReaderMiscSpec
theorem streamReaderAll_proven : StreamReaderAll :=
  ⟨streamAttrSpec_proven, streamOpsSpec_proven, streamReaderMiscSpec_proven⟩

def StreamRWAll : Prop := StreamAttrSpec ∧ StreamRWSpec
theorem streamRWAll_proven : StreamRWAll := ⟨streamAttrSpec_proven, streamRWSpec_proven⟩

def StreamRecoderAll : Prop := StreamAttrSpec ∧ StreamOpsSpec ∧ StreamRecoderSpec
theorem streamRecoderAll_proven : StreamRecoderAll :=
  ⟨streamAttrSpec_proven, streamOpsSpec_proven, streamRecoderSpec_proven⟩

end PyLean.UnicodeObj.CodecsPy
