import PyLean.PyGrammar.Lexer.TokPyDetect

/-!
`tokenize.open(filename)`, `Lib/tokenize.py:458-471`, with `builtins.open`, the buffer's methods
and `io.TextIOWrapper` as fallible callbacks.

Scope, stated: the buffer is what `builtins.open(filename, 'rb')` returns, so `readline`, `seek`
and `close` exist and `buffer.readline.__self__` is the buffer; each of `seek(0)`, `close()`,
`TextIOWrapper(...)` and `text.mode = 'r'` returns or raises (an `OSError`, say); `readline` and
the buffer's `name` are as in `detect_encoding` (`Readline`, `FnameOut`).
-/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-- The buffer `builtins.open(filename, 'rb')` returned. -/
structure OBuf where
  readline : Readline
  /-- `buffer.readline.__self__.name`. -/
  name : FnameOut
  /-- `buffer.seek(0)`. -/
  seek : Except Exn Unit
  /-- `buffer.close()`. -/
  close : Except Exn Unit

/-- What `open` calls. -/
structure OEnv where
  /-- `_builtin_open(filename, 'rb')`. -/
  bopen : Except Exn OBuf
  codecs : Codecs
  /-- `TextIOWrapper(buffer, encoding, line_buffering=True)`, by the encoding. -/
  wrap : List Nat → Except Exn Unit
  /-- `text.mode = 'r'`. -/
  setMode : Except Exn Unit

/-- The calls `open` makes, in order. `wrap enc lb` is `TextIOWrapper(buffer, enc,
line_buffering=lb)`. -/
inductive OEv where
  | readlines (n : Nat)
  | seek
  | wrap (enc : List Nat) (lineBuffering : Bool)
  | mode
  | close
  deriving Repr, DecidableEq, Inhabited

/-- The bare `except:` of `Lib/tokenize.py:469-471`: `buffer.close()`, then `raise` re-raises
`e` unchanged; an exception from `close()` propagates instead, with `e` as its context. -/
def closeRaise (b : OBuf) (e : Exn) (evs : List OEv) : Except Exn (List Nat) × List OEv :=
  match b.close with
  | .ok () => (.error e, evs ++ [.close])
  | .error x => (.error (x.inHandler e), evs ++ [.close])

/-- `open(filename)`, `Lib/tokenize.py:458-471`: the encoding of the `TextIOWrapper` it returns,
or what it raises, and the calls it made. -/
def openM (E : OEnv) : Except Exn (List Nat) × List OEv :=
  match E.bopen with
  | .error e => (.error e, [])
  | .ok b =>
    match detectEncoding E.codecs b.name b.readline with
    | (.error e, n) => closeRaise b e [.readlines n]
    | (.ok (encoding, _), n) =>
      match b.seek with
      | .error e => closeRaise b e [.readlines n, .seek]
      | .ok () =>
        match E.wrap encoding with
        | .error e => closeRaise b e [.readlines n, .seek, .wrap encoding true]
        | .ok () =>
          match E.setMode with
          | .error e => closeRaise b e [.readlines n, .seek, .wrap encoding true, .mode]
          | .ok () => (.ok encoding, [.readlines n, .seek, .wrap encoding true, .mode])

/-- `open(filename)`, `Lib/tokenize.py:458-471`, for every `builtins.open`, buffer, codec registry
and wrapper: an exception of `builtins.open` propagates with nothing else called; otherwise
`detect_encoding(buffer.readline)` (`DetectEncodingSpec`) runs, then `buffer.seek(0)`, then
`TextIOWrapper(buffer, encoding, line_buffering=True)`, then `text.mode = 'r'`, and the wrapper is
returned; the first of these to raise stops the rest, `buffer.close()` is called, and the
exception is re-raised unchanged, unless `close()` raises, whose exception then propagates with
the first one as its `__context__`. -/
def OpenSpec : Prop :=
  ∀ E : OEnv,
    (∀ e, E.bopen = .error e → openM E = (.error e, [])) ∧
    ∀ b, E.bopen = .ok b →
      let fails (e : Exn) (evs : List OEv) : Prop :=
        (b.close = .ok () → openM E = (.error e, evs ++ [.close])) ∧
        (∀ x, b.close = .error x → openM E = (.error { x with ctx := some e.cls }, evs ++ [.close]))
      (∀ e n, detectEncoding E.codecs b.name b.readline = (.error e, n) → fails e [.readlines n]) ∧
      ∀ enc lines n, detectEncoding E.codecs b.name b.readline = (.ok (enc, lines), n) →
        (∀ e, b.seek = .error e → fails e [.readlines n, .seek]) ∧
        (b.seek = .ok () → ∀ e, E.wrap enc = .error e → fails e [.readlines n, .seek, .wrap enc true]) ∧
        (b.seek = .ok () → E.wrap enc = .ok () → ∀ e, E.setMode = .error e →
          fails e [.readlines n, .seek, .wrap enc true, .mode]) ∧
        (b.seek = .ok () → E.wrap enc = .ok () → E.setMode = .ok () →
          openM E = (.ok enc, [.readlines n, .seek, .wrap enc true, .mode]))

theorem openSpec_proven : OpenSpec := by
  intro E
  refine ⟨fun e h => by simp [openM, h], fun b hb => ?_⟩
  have cr : ∀ e evs, (b.close = .ok () → closeRaise b e evs = (.error e, evs ++ [.close])) ∧
      (∀ x, b.close = .error x → closeRaise b e evs = (.error { x with ctx := some e.cls }, evs ++ [.close])) :=
    fun e evs => ⟨fun h => by simp [closeRaise, h], fun x h => by simp [closeRaise, h, Exn.inHandler]⟩
  refine ⟨fun e n hd => ?_, fun enc lines n hd => ⟨fun e hs => ?_, fun hs e hw => ?_,
    fun hs hw e hm => ?_, fun hs hw hm => ?_⟩⟩
  · have : openM E = closeRaise b e [.readlines n] := by simp [openM, hb, hd]
    rw [this]; exact cr e _
  · have : openM E = closeRaise b e [.readlines n, .seek] := by simp [openM, hb, hd, hs]
    rw [this]; exact cr e _
  · have : openM E = closeRaise b e [.readlines n, .seek, .wrap enc true] := by
      simp [openM, hb, hd, hs, hw]
    rw [this]; exact cr e _
  · have : openM E = closeRaise b e [.readlines n, .seek, .wrap enc true, .mode] := by
      simp [openM, hb, hd, hs, hw, hm]
    rw [this]; exact cr e _
  · simp [openM, hb, hd, hs, hw, hm]

/-- A buffer over `lines`, named `'f.py'`. -/
def oBuf (lines : List (List Nat)) (seek close : Except Exn Unit) : OBuf :=
  { readline := fun n => .ok (.bytes (lines.getD n [])), name := .ok (some { repr := .ok "'f.py'" }),
    seek, close }

/-- A registry where every lookup and decode succeeds. -/
def okCodecs : Codecs := { lookup := fun _ => none, decode := fun _ _ => none }

def oEnv (lines : List (List Nat)) (seek wrap mode close : Except Exn Unit) : OEnv :=
  { bopen := .ok (oBuf lines seek close), codecs := okCodecs, wrap := fun _ => wrap, setMode := mode }

theorem open_examples :
    openM (oEnv [bs "x = 1\n"] (.ok ()) (.ok ()) (.ok ()) (.ok ())) =
      (.ok (lit "utf-8"), [.readlines 1, .seek, .wrap (lit "utf-8") true, .mode]) ∧
    openM (oEnv [bs "x = 1\n"] (.error (excOf "ValueError" "s")) (.ok ()) (.ok ()) (.ok ())) =
      (.error (excOf "ValueError" "s"), [.readlines 1, .seek, .close]) ∧
    openM (oEnv [bs "# coding: latin-1\n"] (.ok ()) (.error (excOf "ValueError" "w")) (.ok ())
        (.error (excOf "AttributeError" "c"))) =
      (.error { excOf "AttributeError" "c" with ctx := some "ValueError" },
        [.readlines 1, .seek, .wrap (lit "iso-8859-1") true, .close]) ∧
    openM (oEnv [bs "x\x00\n"] (.ok ()) (.ok ()) (.ok ()) (.ok ())) =
      (.error (synErr "source code cannot contain null bytes"), [.readlines 1, .close]) ∧
    openM (oEnv [bs "#\n", bs "y\n"] (.error { mro := ["KeyboardInterrupt", "BaseException"], msg := "s" })
        (.ok ()) (.ok ()) (.ok ())) =
      (.error { mro := ["KeyboardInterrupt", "BaseException"], msg := "s" }, [.readlines 2, .seek, .close]) ∧
    openM (oEnv [bs "x\n"] (.ok ()) (.ok ()) (.error (excOf "ValueError" "m")) (.ok ())) =
      (.error (excOf "ValueError" "m"), [.readlines 1, .seek, .wrap (lit "utf-8") true, .mode, .close]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end PyLean.PyGrammar.Lexer.TokPy
