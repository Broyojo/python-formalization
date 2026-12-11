import PyLean.PyIO.TxtInit

/-!
End-to-end statements for the core of `TextIOWrapper` (`PyIO/Txt.lean`, `PyIO/TxtInit.lean`).

Each statement is for every world type `σ`, every object behaviour `Env σ` (every lookup,
call, `bool()`, `len()`, `repr()` and module function may run any code, change any of the
wrapper's fields, answer any value of any type or raise any exception) and every state and
argument. The right-hand side is the body written out request by request: every attribute
lookup and call on the buffer, decoder and encoder (`gattr` then `pcall`, with the exact
positional and keyword arguments), every field read (`← getW`, read again after each
callback, as Python reads `self._x` again), every field write (`setW`, which names exactly the
fields that change: every other field keeps its value), and the exact exception (class and
message) of every failing check. An exception of a callback propagates unchanged with the
state it left (that is `EStateM`'s bind). The operations on built-in values (`truth`, `plen`,
`slice`, `add`, `pyFind`, `unpack2`, `intOperand`, `cmpOperand`, `truncMul`, `packCookie`,
`unpackCookie`, `pyRepr`) are CPython's, messages included (`PyIO/Txt.lean`); on an object
`truth`/`plen`/`pyRepr` are `Env`'s.
-/

namespace PyLean.PyIO.Txt

open Dlg (Exc R)

/-! ## The helpers the bodies share

`callM o m args kw` is `o.m(*args, **kw)`: the lookup, whose exception propagates, then the
call of what it found. `flush` is `TextIOWrapper.flush()` (:2255-2257): `buffer.flush()`,
then `_telling = _seekable` (both read after the call). `isClosed` is `bool(buffer.closed)`.
`setDecoded`/`getDecoded`/`rewindDecoded` are `_set_decoded_chars` (:2320-2323),
`_get_decoded_chars` (:2325-2333: a slice of `_decoded_chars` from `_decoded_chars_used`, which
then advances by the slice's length) and `_rewind_decoded_chars` (:2344-2348). `getDecoder`
and `getEncoder` are `_get_decoder` (:2309-2315) and `_get_encoder` (:2304-2307). `sizeArg` is
the `size` conversion of `read`/`readline`, `checkReadable` is `IOBase._checkReadable` with
`TextIOWrapper.readable`. -/

/-- The helpers, each for every state and object behaviour. -/
def HelpersSpec : Prop := ∀ {σ : Type} (env : Env σ),
  (∀ o m a k, callM env o m a k = (do let f ← gattr env o m; pcall env f a k)) ∧
  flush env = (do
    let _ ← callM env (← getW).buffer "flush" []
    setW fun w => { w with telling := w.seekable }) ∧
  isClosed env = (do let c ← gattr env (← getW).buffer "closed"; truth env c) ∧
  (∀ v, (setDecoded v : M σ Unit) = setW fun w => { w with decoded := v, used := 0 }) ∧
  (∀ n, getDecoded env n = (do
    let w ← getW
    let chars ← liftR (slice w.decoded w.used (n.map (w.used + ·)))
    let l ← plen env chars
    setW fun w => { w with used := w.used + l }
    pure chars)) ∧
  (∀ n, (rewindDecoded n : M σ Unit) = (do
    let w ← getW
    if (w.used : Int) < n then raise "AssertionError" "rewind decoded_chars out of bounds"
    setW fun w => { w with used := ((w.used : Int) - n).toNat })) ∧
  getDecoder env = (do
    let mk ← env.getIncDec (← getW).encoding
    let d ← pcall env mk [(← getW).errors] []
    let d ← if (← getW).readuniversal then env.nlDec d (← getW).readtranslate else pure d
    setW fun w => { w with decoder := d }
    pure d) ∧
  getEncoder env = (do
    let mk ← env.getIncEnc (← getW).encoding
    let e ← pcall env mk [(← getW).errors] []
    setW fun w => { w with encoder := e }
    pure e) ∧
  checkReadable env = (do
    let r ← callM env (← getW).buffer "readable" []
    if !(← truth env r) then raise "UnsupportedOperation" "File or stream is not readable.") ∧
  (∀ size, sizeArg env size = match size with
    | .none => pure (.int (-1))
    | .int i => pure (.int i)
    | .bool b => pure (.int (if b then 1 else 0))
    | o@(.obj _ _) => fun s =>
      match env.getattr o "__index__" s with
      | .error e s => if e.isa "AttributeError" then
          (do let r ← pyRepr env o; raise "TypeError" (r ++ " is not an integer")) s
        else .error e s
      | .ok f s => pcall env f [] [] s
    | v => do let r ← pyRepr env v; raise "TypeError" (r ++ " is not an integer"))

theorem helpersSpec_proven : HelpersSpec := by
  intro σ env
  refine ⟨fun _ _ _ _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl,
    fun size => ?_⟩
  cases size <;> rfl

/-! ## `_read_chunk` -/

/-- `_read_chunk()` (:2350-2390), for every state and object behaviour: `ValueError('no
decoder')` with nothing asked when `_decoder is None`; if `_telling` is true,
`_decoder.getstate()` unpacked into two names (its exception, or the unpacking's
`TypeError`/`ValueError`, propagates); then `buffer.read1(2048)` if `_has_read1` else
`buffer.read(2048)`; `eof = not chunk`; `_decoder.decode(chunk, eof)` (the decoder as it is
now, both arguments positional); `_decoded_chars` is set to its answer and
`_decoded_chars_used` to 0; `_b2cratio` becomes `len(chunk) / len(_decoded_chars)` (correctly
rounded, `ZeroDivisionError` for a true value of length 0) if the answer is true, else 0.0;
if `_telling` is true now, `_snapshot = (dec_flags, dec_buffer + chunk)`, and if it was
false at the first test that is `UnboundLocalError` for `dec_flags`; the answer is
`not eof`. No other field changes. -/
def ReadChunkSpec : Prop := ∀ {σ : Type} (env : Env σ) (s : S σ),
  readChunk env s = (do
    if (← getW).decoder.isNone then raise "ValueError" "no decoder"
    let st ← if ← truth env (← getW).telling then do
        let g ← callM env (← getW).decoder "getstate" []
        let p ← liftR (unpack2 g)
        pure (some p)
      else pure Option.none
    let inputChunk ← if (← getW).hasRead1 then callM env (← getW).buffer "read1" [.int 2048]
      else callM env (← getW).buffer "read" [.int 2048]
    let eof := !(← truth env inputChunk)
    let decoded ← callM env (← getW).decoder "decode" [inputChunk, .bool eof]
    setDecoded decoded
    if ← truth env decoded then
      let a ← plen env inputChunk
      let b ← plen env (← getW).decoded
      if b = 0 then raise "ZeroDivisionError" "division by zero"
      setW fun w => { w with b2c := dDiv a b }
    else setW fun w => { w with b2c := ⟨0, 0⟩ }
    if ← truth env (← getW).telling then
      match st with
      | Option.none =>
        raise "UnboundLocalError" "cannot access local variable 'dec_flags' where it is not associated with a value"
      | some (decBuffer, decFlags) =>
        let nx ← liftR (add decBuffer inputChunk)
        setW fun w => { w with snapshot := .tup [decFlags, nx] }
    pure !eof : M σ Bool) s

theorem readChunkSpec_proven : ReadChunkSpec := by
  intro σ env s
  rfl

/-! ## `read` -/

/-- `read(size=None)` (:2597-2627), for every state, object behaviour and `size` (any value):
`_checkReadable()` (`buffer.readable()`, a false answer is `UnsupportedOperation('File or
stream is not readable.')`); `size` (`None` is -1, an int or bool itself, an object's
`__index__` looked up and called, an `AttributeError` of the lookup and every other type
`TypeError(f"{size!r} is not an integer")`); `decoder = self._decoder or self._get_decoder()`;
`size < 0` (a non-int `TypeError`); for a negative size `buffer.read()` (no argument), `None`
is `BlockingIOError('Read returned None.')`, the rest of `_decoded_chars` plus
`decoder.decode(chunk, final=True)` (keyword), and the decoded buffer and `_snapshot` cleared
only when `_snapshot` is not `None`; otherwise the first `size` decoded characters and the
loop: while fewer than `size` and not at eof, `_read_chunk()` and the next
`size - len(result)` characters appended (`+=`). The loop takes one unit of `fuel` per round
(`ModelFuel` is no Python outcome: an endless stream loops forever in Python). -/
def ReadSpec : Prop := ∀ {σ : Type} (env : Env σ) (fuel : Nat) (size : PV) (s : S σ),
  read env fuel size s = (do
    checkReadable env
    let size ← sizeArg env size
    -- :2608 `decoder = self._decoder or self._get_decoder()`
    let d := (← getW).decoder
    let decoder ← if ← truth env d then pure d else getDecoder env
    let sz ← liftR (cmpOperand size "<")
    if sz < 0 then
      let chunk ← callM env (← getW).buffer "read" []
      if chunk.isNone then raise "BlockingIOError" "Read returned None."
      let a ← getDecoded env Option.none
      let b ← callM env decoder "decode" [chunk] [("final", .bool true)]
      let result ← liftR (add a b)
      if !(← getW).snapshot.isNone then
        setDecoded (.str [])
        setW fun w => { w with snapshot := .none }
      pure result
    else
      let result ← getDecoded env (some sz.toNat)
      readLoop env sz.toNat fuel result false
    : M σ PV) s ∧
  (∀ (size : Nat) (fuel : Nat) (result : PV) (eof : Bool),
  readLoop env size fuel result eof = (do
    let l ← plen env result
    if l < size && !eof then
      match fuel with
      | 0 => throw fuelE
      | f + 1 =>
        let eof := !(← readChunk env)
        let more ← getDecoded env (some (size - l))
        let result ← liftR (add result more "+=")
        readLoop env size f result eof
    else pure result
    : M σ PV))

theorem readSpec_proven : ReadSpec := by
  intro σ env fuel size s
  refine ⟨rfl, fun size fuel result eof => ?_⟩
  rw [readLoop.eq_def]
  rfl

/-! ## `readline` -/

/-- `readline(size=None)` (:2638-2729), for every state, object behaviour and `size`:
`bool(buffer.closed)` true is `ValueError('read from closed file')`; `size` as in `read`; all
the decoded text (`_get_decoded_chars()`); `_get_decoder()` when `_decoder` is false; then
rounds of the `while True:` loop. A round searches the line from `start`: with
`_readtranslate` for a line feed (end after it); else with `_readuniversal` for line feed and
carriage return from `start` in the source's branch order (a lone CR, CR LF as one ending, an
earlier LF); else for `_readnl` from 0 (end after it, its length read again). `str.find` on a
non-`str` line or newline raises CPython's error. Without an ending: `size >= 0 and
len(line) >= size` breaks at `size` (a non-int size is the comparison's `TypeError`), else
`_read_chunk()` until it is false or `_decoded_chars` is true, then either the rest of the
decoded text appended (`+=`) and another round, or at end of file the decoded buffer and
`_snapshot` cleared and the line returned. After a break, `endpos` is cut to `size` when
`size >= 0`, `_rewind_decoded_chars(len(line) - endpos)` (its `AssertionError` when
`_decoded_chars_used` is too small) and `line[:endpos]`. Fuel: one unit per round and per
chunk read (`ModelFuel` is no Python outcome). -/
def ReadlineSpec : Prop := ∀ {σ : Type} (env : Env σ) (fuel : Nat) (size : PV) (s : S σ),
  readline env fuel size s = (do
    if ← isClosed env then raise "ValueError" "read from closed file"
    let size ← sizeArg env size
    let line ← getDecoded env Option.none
    if !(← truth env (← getW).decoder) then discard (getDecoder env)
    match ← lineLoop env size fuel line 0 with
    | .ret l => pure l
    | .cont l _ => pure l
    | .brk line endpos =>
      -- :2724-2725
      let sz ← liftR (cmpOperand size ">=")
      let endpos := if sz ≥ 0 && endpos > sz then sz else endpos
      -- :2728-2729
      rewindDecoded ((← plen env line : Int) - endpos)
      liftR (slice line 0 (some endpos.toNat))
    : M σ PV) s ∧
  (∀ (line : PV) (start : Nat) (s : S σ),
  lineSearch env line start s = (do
    let w ← getW
    if w.readtranslate then
      let pos ← liftR (pyFind line (.str [10]) (some start))
      if pos ≥ 0 then pure (.inl (pos + 1)) else pure (.inr (← plen env line))
    else if w.readuniversal then
      let nlpos ← liftR (pyFind line (.str [10]) (some start))
      let crpos ← liftR (pyFind line (.str [13]) (some start))
      if crpos = -1 then
        if nlpos = -1 then pure (.inr (← plen env line)) else pure (.inl (nlpos + 1))
      else if nlpos = -1 then pure (.inl (crpos + 1))
      else if nlpos < crpos then pure (.inl (nlpos + 1))
      else if nlpos = crpos + 1 then pure (.inl (crpos + 2))
      else pure (.inl (crpos + 1))
    else
      let pos ← liftR (pyFind line w.readnl Option.none)
      if pos ≥ 0 then pure (.inl (pos + (← plen env (← getW).readnl))) else pure (.inr start)
    : M σ (Sum Int Nat)) s) ∧
  (∀ f : Nat, chunkLoop env (f + 1) = (do
    if ← readChunk env then
      if ← truth env (← getW).decoded then pure () else chunkLoop env f
    else pure ()
    : M σ Unit)) ∧
  chunkLoop env 0 = throw fuelE ∧
  (∀ (size line : PV) (start f : Nat),
  lineLoop env size (f + 1) line start = (do
    match ← lineSearch env line start with
    | .inl endpos => pure (.brk line endpos)
    | .inr start =>
      -- :2703-2705 `if size >= 0 and len(line) >= size:`
      let sz ← liftR (cmpOperand size ">=")
      let full ← if sz ≥ 0 then do let l ← plen env line; pure (decide ((l : Int) ≥ sz)) else pure false
      if full then pure (.brk line sz) else
      chunkLoop env f
      if ← truth env (← getW).decoded then
        let more ← getDecoded env Option.none
        let line ← liftR (add line more "+=")
        lineLoop env size f line start
      else
        setDecoded (.str [])
        setW fun w => { w with snapshot := .none }
        pure (.ret line)
    : M σ LStep)) ∧
  (∀ (size line : PV) (start : Nat), lineLoop env size 0 line start = throw fuelE)

theorem readlineSpec_proven : ReadlineSpec := by
  intro σ env fuel size s
  exact ⟨rfl, fun _ _ _ => rfl, fun _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## `tell` -/

/-- `tell()` (:2409-2506), for every state and object behaviour: `_seekable` false is
`UnsupportedOperation('underlying stream is not seekable')`, then `_telling` false is
`OSError('telling position disabled by next() call')`; `self.flush()`; `position =
buffer.tell()`; with no decoder or no snapshot, `AssertionError('pending decoded text')` when
`_decoded_chars` is true, else `position` itself (any value); otherwise the snapshot unpacked
into `dec_flags, next_input`, `position -= len(next_input)` (a non-int position is the `-=`
`TypeError`), and with `_decoded_chars_used == 0` the cookie `_pack_cookie(position,
dec_flags)`. Else `saved_state = decoder.getstate()` and, under `try: ... finally:
decoder.setstate(saved_state)` (the finalizer's exception replaces the body's outcome; the
same `decoder` local is used throughout, whatever `_decoder` becomes): `skip_bytes =
int(_b2cratio * chars_to_skip)` (binary64, `OverflowError`s), `assert skip_bytes <=
len(next_input)`, the skip loop (`setstate((b'', dec_flags))`, `decode(next_input[:skip_bytes])`,
then `getstate()` when at most `chars_to_skip` characters came out: an empty buffer is the
start point, else back off by its length; too many characters back off by `skip_back`, which
doubles; at `skip_bytes <= 0` the `else:` clause resets to `(b'', dec_flags)` from 0), the
cookie of the start point when nothing is left to skip, else the byte-by-byte feed from
`skip_bytes` to `len(next_input)` (each byte decoded, `getstate()`, a safe start point when the
buffer is empty and at most `chars_to_skip` characters came out, stop once enough), whose
`else:` clause decodes `b''` with `final=True` and raises `OSError("can't reconstruct logical
file position")` when still short; the answer is `_pack_cookie(start_pos, start_flags,
bytes_fed, need_eof, chars_to_skip)` (a non-int `dec_flags` is the `<<` `TypeError`). `stall`
is fuel only for skip-loop rounds that do not move; `tellNoStall_proven` shows it is never
used when no object is both true and of length 0. -/
def TellSpec : Prop := ∀ {σ : Type} (env : Env σ) (stall : Nat) (s : S σ),
  tell env stall s = (do
    -- :2410-2413
    if !(← truth env (← getW).seekable) then
      raise "UnsupportedOperation" "underlying stream is not seekable"
    if !(← truth env (← getW).telling) then raise "OSError" "telling position disabled by next() call"
    -- :2414-2416
    flush env
    let position ← callM env (← getW).buffer "tell" []
    let decoder := (← getW).decoder
    -- :2417-2421
    if decoder.isNone || (← getW).snapshot.isNone then
      if ← truth env (← getW).decoded then raise "AssertionError" "pending decoded text"
      pure position
    else
    -- :2424-2425
    let (decFlags, nextInput) ← liftR (unpack2 (← getW).snapshot)
    let ln ← plen env nextInput
    let position ← liftR (intOperand position "-=")
    let position := position - ln
    -- :2428-2431
    let cts := (← getW).used
    if cts = 0 then liftR (pack position decFlags 0 false 0) else
    -- :2435-2436
    let saved ← callM env decoder "getstate" []
    tryFin (do
      -- :2444-2446
      let sb ← liftR (truncMul (← getW).b2c cts)
      let ln2 ← plen env nextInput
      if !(sb ≤ ln2) then raise "AssertionError" ""
      let (sb, flags, cts) ← skipLoop env decoder nextInput (sb.toNat + stall) sb 1 decFlags (cts : Int)
      -- :2469-2473
      let startPos := position + sb
      if cts = 0 then liftR (pack startPos flags 0 false 0) else
      -- :2479-2500
      let ln3 ← plen env nextInput
      let (sp, sf, bf, ne, cts) ←
        feedLoop env decoder nextInput sb.toNat (ln3 - sb.toNat) startPos flags 0 0 cts
      -- :2503-2504
      liftR (pack sp sf bf ne cts))
      (do let _ ← callM env decoder "setstate" [saved]; pure ())
    : M σ PV) s ∧
  (∀ (oof : M σ (Int × PV × Int)) (decoder nextInput : PV) (fuel : Nat) (sb back : Int) (flags : PV) (cts : Int),
  skipLoopG env oof decoder nextInput fuel sb back flags cts = (
    if sb > 0 then
      match fuel with
      | 0 => oof
      | f + 1 => do
        let _ ← callM env decoder "setstate" [.tup [.bytes [], flags]]
        let dm ← gattr env decoder "decode"
        let arg ← liftR (slice nextInput 0 (some sb.toNat))
        let r ← pcall env dm [arg] []
        let n ← plen env r
        if (n : Int) ≤ cts then
          let g ← callM env decoder "getstate" []
          let (b, d) ← liftR (unpack2 g)
          if !(← truth env b) then pure (sb, d, cts - n)
          else
            let lb ← plen env b
            skipLoopG env oof decoder nextInput f (sb - lb) 1 flags cts
        else skipLoopG env oof decoder nextInput f (sb - back) (back * 2) flags cts
    else do
      let _ ← callM env decoder "setstate" [.tup [.bytes [], flags]]
      pure (0, flags, cts)
    : M σ (Int × PV × Int))) ∧
  (∀ (decoder nextInput : PV) (i : Nat) (startPos : Int) (startFlags : PV) (bytesFed charsDecoded cts : Int),
  feedLoop env decoder nextInput i 0 startPos startFlags bytesFed charsDecoded cts = (do
    let r ← callM env decoder "decode" [.bytes []] [("final", .bool true)]
    let l ← plen env r
    let charsDecoded := charsDecoded + l
    if charsDecoded < cts then raise "OSError" "can't reconstruct logical file position"
    pure (startPos, startFlags, bytesFed, true, cts)
    : M σ (Int × PV × Int × Bool × Int))) ∧
  (∀ (decoder nextInput : PV) (i rem : Nat) (startPos : Int) (startFlags : PV) (bytesFed charsDecoded cts : Int),
  feedLoop env decoder nextInput i (rem + 1) startPos startFlags bytesFed charsDecoded cts = (do
    let bytesFed := bytesFed + 1
    let dm ← gattr env decoder "decode"
    let arg ← liftR (slice nextInput i (some (i + 1)))
    let r ← pcall env dm [arg] []
    let l ← plen env r
    let charsDecoded := charsDecoded + l
    let g ← callM env decoder "getstate" []
    let (decBuffer, decFlags) ← liftR (unpack2 g)
    let safe := !(← truth env decBuffer) && decide (charsDecoded ≤ cts)
    let (startPos, cts, startFlags, bytesFed, charsDecoded) :=
      if safe then (startPos + bytesFed, cts - charsDecoded, decFlags, (0 : Int), (0 : Int))
      else (startPos, cts, startFlags, bytesFed, charsDecoded)
    if charsDecoded ≥ cts then pure (startPos, startFlags, bytesFed, false, cts)
    else feedLoop env decoder nextInput (i + 1) rem startPos startFlags bytesFed charsDecoded cts
    : M σ (Int × PV × Int × Bool × Int)))

theorem tellSpec_proven : TellSpec := by
  intro σ env stall s
  refine ⟨rfl, fun _ _ _ fuel _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  rw [skipLoopG.eq_def]
  rfl

/-! ## `truncate` -/

/-- `truncate(pos=None)` (:2508-2512), for every state, object behaviour and `pos`:
`self.flush()` first (its exception propagates before anything else), then `pos = self.tell()`
only when `pos is None` (any other value, also a non-int, is passed on as it is), then
`buffer.truncate(pos)` on the buffer as it is now, whose answer or exception is the result. -/
def TruncateSpec : Prop := ∀ {σ : Type} (env : Env σ) (stall : Nat) (pos : PV) (s : S σ),
  truncate env stall pos s = (do
    flush env
    let pos ← if pos.isNone then tell env stall else pure pos
    callM env (← getW).buffer "truncate" [pos]
    : M σ PV) s

theorem truncateSpec_proven : TruncateSpec := by unfold TruncateSpec; intros; rfl

/-! ## `seek` -/

/-- `seek(cookie, whence=0)` (:2522-2595), for every state, object behaviour, `cookie` and
`whence` (any values): `bool(buffer.closed)` true is `ValueError('tell on closed file')`;
`_seekable` false is `UnsupportedOperation('underlying stream is not seekable')`; `whence == 1`
(`SEEK_CUR`): a nonzero cookie is `UnsupportedOperation("can't do nonzero cur-relative
seeks")`, else `cookie = self.tell()` and `whence = 0`; `whence == 2` (`SEEK_END`): a nonzero
cookie is `UnsupportedOperation("can't do nonzero end-relative seeks")`, else `self.flush()`,
`position = buffer.seek(0, whence)`, decoded buffer and snapshot cleared, `_decoder.reset()`
when the decoder is true, `_reset_encoder(position)`, answer `position`; any other whence
than 0 is `ValueError(f'unsupported whence ({whence!r})')`; `cookie < 0` (non-int: the `<`
`TypeError`) is `ValueError(f'negative seek position {cookie!r}')`; `self.flush()`; the cookie
unpacked; `buffer.seek(start_pos)`; decoded buffer and snapshot cleared; with `cookie == 0`
and a true decoder `decoder.reset()`, else if the decoder is true or `dec_flags` or
`chars_to_skip` is nonzero, `_decoder = _decoder or _get_decoder()`,
`_decoder.setstate((b'', dec_flags))` and `_snapshot = (dec_flags, b'')`; with
`chars_to_skip`, `buffer.read(bytes_to_feed)`, `_decoder.decode(chunk, need_eof)` stored as the
decoded text, `_snapshot = (dec_flags, chunk)`, `OSError("can't restore logical file
position")` when fewer than `chars_to_skip` characters came out, else
`_decoded_chars_used = chars_to_skip`; finally `_reset_encoder(cookie)` and the answer
`cookie`. `_reset_encoder(p)`: `self._encoder or self._get_encoder()` with a `LookupError`
(any subclass) ignored, then `encoder.setstate(0)` for `p != 0`, else `encoder.reset()`. -/
def SeekSpec : Prop := ∀ {σ : Type} (env : Env σ) (stall : Nat) (cookie whence : PV) (s : S σ),
  seek env stall cookie whence s = (do
    -- :2536-2539
    if ← isClosed env then raise "ValueError" "tell on closed file"
    if !(← truth env (← getW).seekable) then
      raise "UnsupportedOperation" "underlying stream is not seekable"
    -- :2540-2557
    let (cookie, whence) ← if whence.asInt == some 1 then do
        if !cookie.eq0 then raise "UnsupportedOperation" "can't do nonzero cur-relative seeks"
        let c ← tell env stall
        pure (c, PV.int 0)
      else pure (cookie, whence)
    if whence.asInt == some 2 then
      if !cookie.eq0 then raise "UnsupportedOperation" "can't do nonzero end-relative seeks"
      flush env
      let position ← callM env (← getW).buffer "seek" [.int 0, whence]
      setDecoded (.str [])
      setW fun w => { w with snapshot := .none }
      if ← truth env (← getW).decoder then
        discard (callM env (← getW).decoder "reset" [])
      resetEncoder env position
      pure position
    else
    -- :2558-2561
    if !(whence.asInt == some 0) then
      let r ← pyRepr env whence
      raise "ValueError" ("unsupported whence (" ++ r ++ ")")
    let c ← liftR (cmpOperand cookie "<")
    if c < 0 then
      let r ← pyRepr env cookie
      raise "ValueError" ("negative seek position " ++ r)
    flush env
    -- :2567-2568
    let (startPos, decFlags, btf, needEof, cts) := unpackCookie c
    -- :2571-2573
    let _ ← callM env (← getW).buffer "seek" [.int startPos]
    setDecoded (.str [])
    setW fun w => { w with snapshot := .none }
    -- :2576-2581
    let d0 ← if cookie.eq0 then truth env (← getW).decoder else pure false
    if cookie.eq0 && d0 then
      discard (callM env (← getW).decoder "reset" [])
    else if (← truth env (← getW).decoder) || decFlags != 0 || cts != 0 then
      let d := (← getW).decoder
      let d ← if ← truth env d then pure d else getDecoder env
      setW fun w => { w with decoder := d }
      let _ ← callM env (← getW).decoder "setstate" [.tup [.bytes [], .int decFlags]]
      setW fun w => { w with snapshot := .tup [.int decFlags, .bytes []] }
    -- :2583-2592
    if cts != 0 then
      let inputChunk ← callM env (← getW).buffer "read" [.int btf]
      let dec ← callM env (← getW).decoder "decode" [inputChunk, .bool needEof]
      setDecoded dec
      setW fun w => { w with snapshot := .tup [.int decFlags, inputChunk] }
      let l ← plen env (← getW).decoded
      if (l : Int) < cts then raise "OSError" "can't restore logical file position"
      setW fun w => { w with used := cts.toNat }
    -- :2594-2595
    resetEncoder env cookie
    pure cookie
    : M σ PV) s ∧
  (∀ (position : PV) (s : S σ),
  resetEncoder env position s = (
    -- `encoder = self._encoder or self._get_encoder()` under `except LookupError: pass`
    let body : M σ PV := do
      let e := (← getW).encoder
      if ← truth env e then pure e else getEncoder env
    match body s with
    | .error e s => if e.isa "LookupError" then .ok () s else .error e s
    | .ok enc s =>
      (if !position.eq0 then discard (callM env enc "setstate" [.int 0])
       else discard (callM env enc "reset" [])) s))

theorem seekSpec_proven : SeekSpec := by unfold SeekSpec; intros; exact ⟨rfl, fun _ _ => rfl⟩

/-! ## `_configure`, `__init__`, `reconfigure` -/

/-- `_configure(encoding, errors, newline, line_buffering, write_through)` (:2128-2153), for
every state, object behaviour and arguments (any values): `_encoding`, `_errors` stored,
`_encoder`/`_decoder` `None`, `_b2cratio` 0.0; `_readuniversal = not newline`,
`_readtranslate = newline is None`, `_readnl = newline`, `_writetranslate = newline != ''`,
`_writenl = newline or os.linesep` (`bool(newline)` asked twice for an object);
`_line_buffering`, `_write_through` stored; then if `_seekable` is true and `writable()`'s
answer is true, `buffer.tell()` and, for a nonzero position, `self._get_encoder().setstate(0)`
with a `LookupError` (any subclass) from the lookup, the factory, the construction or the call
ignored. -/
def ConfigureSpec : Prop := ∀ {σ : Type} (env : Env σ) (encoding errors newline lineBuffering writeThrough : PV) (s : S σ),
  configure env encoding errors newline lineBuffering writeThrough s = (do
    -- :2130-2134
    setW fun w => { w with encoding := encoding, errors := errors, encoder := PV.none, decoder := PV.none, b2c := ⟨0, 0⟩ }
    -- :2136-2140
    let nt ← truth env newline
    setW fun w => { w with readuniversal := !nt }
    setW fun w => { w with readtranslate := newline.isNone }
    setW fun w => { w with readnl := newline }
    setW fun w => { w with writetranslate := match newline with | .str [] => false | _ => true }
    let wn ← if ← truth env newline then pure newline else pure (PV.str env.linesep)
    setW fun w => { w with writenl := wn }
    -- :2142-2143
    setW fun w => { w with lineBuffering := lineBuffering, writeThrough := writeThrough }
    -- :2146-2153 `if self._seekable and self.writable():`
    let go ← if ← truth env (← getW).seekable then do
        let wr ← callM env (← getW).buffer "writable" []
        truth env wr
      else pure false
    if go then
      let position ← callM env (← getW).buffer "tell" []
      if !position.eq0 then
        fun s =>
          let body : M σ Unit := do
            let e ← getEncoder env
            discard (callM env e "setstate" [.int 0])
          match body s with
          | .error e s => if e.isa "LookupError" then .ok () s else .error e s
          | .ok _ s => .ok () s
    : M σ Unit) s

theorem configureSpec_proven : ConfigureSpec := by unfold ConfigureSpec; intros; rfl

/-- `__init__(buffer, encoding, errors, newline, line_buffering, write_through)`
(:2090-2120), for every state, object behaviour and arguments: `_check_newline(newline)`
(a non-`str`, non-`None` value is `TypeError(f"illegal newline type: {type(newline)!r}")`, a
`str` other than the five legal ones `ValueError(f"illegal newline value: {newline!r}")`);
`encoding = text_encoding(encoding)`, `'locale'` replaced by `_get_locale_encoding()`; a
non-`str` encoding is `ValueError('invalid encoding: %r' % encoding)` (`%` with a tuple:
its one element, or the format's `TypeError`); `codecs.lookup(encoding)._is_text_encoding`
false is `LookupError('%r is not a text encoding' % encoding)`; `errors` `None` becomes
`'strict'`, a non-`str` is `ValueError('invalid errors: %r' % errors)`, a `str` goes through
`codecs.lookup_error` when `_CHECK_ERRORS`; then `_buffer`, the empty decoded buffer, 0,
`_snapshot = None`, `_seekable = _telling = buffer.seekable()`, `_has_read1 =
hasattr(buffer, 'read1')` (only an `AttributeError` is false) and `_configure(...)` with the
resolved encoding and errors. `objRepr` is `repr` of an object's class. -/
def InitSpec : Prop := ∀ {σ : Type} (env : Env σ) (objRepr : String → String)
    (buffer encoding errors newline lineBuffering writeThrough : PV) (s : S σ),
  initWith env objRepr buffer encoding errors newline lineBuffering writeThrough s = (do
    checkNewline env objRepr newline
    -- :2093-2096
    let encoding ← env.textEncoding encoding
    let encoding ← match encoding with
      | .str [108, 111, 99, 97, 108, 101] => env.localeEncoding
      | e => pure e
    -- :2098-2103
    match encoding with
    | .str _ => pure ()
    | e => do let m ← pctR env "invalid encoding: " "" e; raise "ValueError" m
    if !(← env.isTextEncoding encoding) then
      let m ← pctR env "" " is not a text encoding" encoding
      raise "LookupError" m
    -- :2105-2111
    let errors ← match errors with
      | .none => pure (PV.str [115, 116, 114, 105, 99, 116])
      | .str e => do
        match env.lookupError with
        | some f => f (.str e)
        | none => pure ()
        pure (PV.str e)
      | e => do let m ← pctR env "invalid errors: " "" e; raise "ValueError" m
    -- :2113-2118
    setW fun w => { w with buffer := buffer }
    setW fun w => { w with decoded := .str [], used := 0, snapshot := .none }
    let sk ← callM env (← getW).buffer "seekable" []
    setW fun w => { w with seekable := sk, telling := sk }
    -- `hasattr(self.buffer, 'read1')`
    let h1 ← fun s => match gattr env s.w.buffer "read1" s with
      | .error e s => if e.isa "AttributeError" then .ok false s else .error e s
      | .ok _ s => .ok true s
    setW fun w => { w with hasRead1 := h1 }
    -- :2119-2120
    configure env encoding errors newline lineBuffering writeThrough
    : M σ Unit) s ∧
  (∀ (newline : PV) (s : S σ), checkNewline env objRepr newline s = (do
    match newline with
    | .none | .str _ => pure ()
    | v => raise "TypeError" ("illegal newline type: " ++ typeRepr objRepr v)
    if !legalNewline newline then
      let r ← pyRepr env newline
      raise "ValueError" ("illegal newline value: " ++ r)
    : M σ Unit) s)

theorem initSpec_proven : InitSpec := by unfold InitSpec; intros; exact ⟨rfl, fun _ _ => rfl⟩

/-- `reconfigure(*, encoding=None, errors=None, newline=Ellipsis, line_buffering=None,
write_through=None)` (:2201-2242; `newline = none` is `Ellipsis`), for every state, object
behaviour and arguments: with a decoder (`_decoder is not None`) and an encoding, errors or
newline given, `UnsupportedOperation('It is not possible to set the encoding or newline of
stream after the first read')`; `errors` `None` is `_errors` when no encoding is given, else
`'strict'`, a non-`str` is `TypeError('invalid errors: %r' % errors)`; `encoding` `None` is
`_encoding`, a non-`str` `TypeError('invalid encoding: %r' % encoding)`, `'locale'`
`_get_locale_encoding()`; `newline` `Ellipsis` is `_readnl`, then `_check_newline`;
`line_buffering`/`write_through` `None` keep the current values; `self.flush()`; then
`_configure(...)` with the resolved values. -/
def ReconfigureSpec : Prop := ∀ {σ : Type} (env : Env σ) (objRepr : String → String) (encoding errors : PV)
    (newline : Option PV) (lineBuffering writeThrough : PV) (s : S σ),
  reconfigureWith env objRepr encoding errors newline lineBuffering writeThrough s = (do
    -- :2207-2212
    if !(← getW).decoder.isNone && (!encoding.isNone || !errors.isNone || newline.isSome) then
      raise "UnsupportedOperation"
        "It is not possible to set the encoding or newline of stream after the first read"
    -- :2214-2220
    let errors ← match errors with
      | .none => if encoding.isNone then pure (← getW).errors else pure (PV.str [115, 116, 114, 105, 99, 116])
      | .str e => pure (PV.str e)
      | e => do let m ← pctR env "invalid errors: " "" e; raise "TypeError" m
    -- :2222-2228
    let encoding ← match encoding with
      | .none => pure (← getW).encoding
      | .str [108, 111, 99, 97, 108, 101] => env.localeEncoding
      | .str e => pure (PV.str e)
      | e => do let m ← pctR env "invalid encoding: " "" e; raise "TypeError" m
    -- :2230-2232
    let newline ← match newline with
      | none => pure (← getW).readnl
      | some n => pure n
    checkNewline env objRepr newline
    -- :2234-2237
    let lineBuffering ← if lineBuffering.isNone then pure (← getW).lineBuffering else pure lineBuffering
    let writeThrough ← if writeThrough.isNone then pure (← getW).writeThrough else pure writeThrough
    -- :2239-2241
    flush env
    configure env encoding errors newline lineBuffering writeThrough
    : M σ Unit) s

theorem reconfigureSpec_proven : ReconfigureSpec := by unfold ReconfigureSpec; intros; rfl

/-! ## The skip loop of `tell` never runs out at the source's bound -/

/-- No object answers `bool()` true and then, at once, `len()` 0: the only way a round of
`tell`'s skip loop (:2446-2463) can leave `skip_bytes` where it was (`if not b:` false, then
`skip_bytes -= len(b)` with `len(b) == 0`). Built-in values cannot (a true `bytes`/`str`/
`tuple` is not empty; `len()` of a true `bool`/`int` raises). With such an object Python
itself may loop forever. -/
def NoStall {σ : Type} (env : Env σ) : Prop :=
  ∀ (c : String) (i : Nat) (s s1 s2 : S σ),
    env.truth (.obj c i) s = .ok true s1 → env.len (.obj c i) s1 ≠ .ok 0 s2

theorem bind_congr' {ε σ α β : Type} (x : EStateM ε σ α) (k1 k2 : α → EStateM ε σ β) (s : σ)
    (h : ∀ a s', x s = .ok a s' → k1 a s' = k2 a s') : (x >>= k1) s = (x >>= k2) s := by
  show EStateM.bind x k1 s = EStateM.bind x k2 s
  unfold EStateM.bind
  cases hx : x s with
  | ok a s' => exact h a s' hx
  | error e s' => rfl

theorem stall_progress {σ : Type} (env : Env σ) (hns : NoStall env) (b : PV) (s s1 s2 : S σ) (lb : Nat)
    (ht : truth env b s = .ok true s1) (hl : plen env b s1 = .ok lb s2) : 1 ≤ lb := by
  cases b with
  | none => simp [truth, pure, EStateM.pure] at ht
  | bool x => simp [plen, raise] at hl
  | int x => simp [plen, raise] at hl
  | bytes l =>
    simp [truth, pure, EStateM.pure] at ht; simp [plen, pure, EStateM.pure] at hl
    obtain ⟨h1, rfl⟩ := ht; obtain ⟨rfl, _⟩ := hl
    cases l with
    | nil => simp at h1
    | cons _ _ => simp
  | str l =>
    simp [truth, pure, EStateM.pure] at ht; simp [plen, pure, EStateM.pure] at hl
    obtain ⟨h1, rfl⟩ := ht; obtain ⟨rfl, _⟩ := hl
    cases l with
    | nil => simp at h1
    | cons _ _ => simp
  | tup l =>
    simp [truth, pure, EStateM.pure] at ht; simp [plen, pure, EStateM.pure] at hl
    obtain ⟨h1, rfl⟩ := ht; obtain ⟨rfl, _⟩ := hl
    cases l with
    | nil => simp at h1
    | cons _ _ => simp
  | obj c i =>
    simp only [truth] at ht; simp only [plen] at hl
    have := hns c i s s1 s2 ht
    rcases Nat.eq_zero_or_pos lb with h | h
    · subst h; exact absurd hl this
    · exact h

/-- `tell`'s skip loop with fuel at least `skip_bytes` (the source's bound: every round
that does not break lowers `skip_bytes` by at least 1, `skip_back >= 1`) never reaches its
out-of-fuel branch: for every two out-of-fuel outcomes the loop answers the same, for every
state and object behaviour without a stall. -/
def SkipLoopBound : Prop := ∀ {σ : Type} (env : Env σ), NoStall env →
  ∀ (oof1 oof2 : M σ (Int × PV × Int)) (d ni : PV) (F : Nat) (sb back : Int) (flags : PV) (cts : Int)
    (s : S σ), sb.toNat ≤ F → 1 ≤ back →
    skipLoopG env oof1 d ni F sb back flags cts s = skipLoopG env oof2 d ni F sb back flags cts s

theorem skipLoopBound_proven : SkipLoopBound := by
  intro σ env hns oof1 oof2 d ni F
  induction F with
  | zero =>
    intro sb back flags cts s hsb hb
    have h : ¬ sb > 0 := by omega
    rw [skipLoopG.eq_def, skipLoopG.eq_def]
    simp only [h, ite_false]
  | succ f ih =>
    intro sb back flags cts s hsb hb
    by_cases hpos : sb > 0
    · rw [skipLoopG.eq_def, skipLoopG.eq_def]
      simp only [hpos, ite_true]
      apply bind_congr'; intro _ s1 _
      apply bind_congr'; intro dm s2 _
      apply bind_congr'; intro arg s3 _
      apply bind_congr'; intro r s4 _
      apply bind_congr'; intro nn s5 _
      split
      · apply bind_congr'; intro g s6 _
        apply bind_congr'; intro bd s7 _
        obtain ⟨b, dd⟩ := bd
        apply bind_congr'; intro t s8 ht
        cases t
        · rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          apply bind_congr'; intro lb s9 hlb
          have := stall_progress env hns b _ _ _ lb ht hlb
          exact ih _ _ _ _ _ (by omega) (by omega)
      · exact ih _ _ _ _ _ (by omega) (by omega)
    · rw [skipLoopG.eq_def, skipLoopG.eq_def]
      simp only [hpos, ite_false]

theorem skipLoop_succ {σ : Type} (env : Env σ) (hns : NoStall env) (d ni : PV) :
    ∀ (F : Nat) (sb back : Int) (flags : PV) (cts : Int) (s : S σ), sb.toNat ≤ F → 1 ≤ back →
    skipLoopG env (throw fuelE) d ni (F + 1) sb back flags cts s =
      skipLoopG env (throw fuelE) d ni F sb back flags cts s := by
  intro F
  induction F with
  | zero =>
    intro sb back flags cts s hsb hb
    have h : ¬ sb > 0 := by omega
    rw [skipLoopG.eq_def, skipLoopG.eq_def]
    simp only [h, ite_false]
  | succ f ih =>
    intro sb back flags cts s hsb hb
    by_cases hpos : sb > 0
    · rw [skipLoopG.eq_def, skipLoopG.eq_def]
      simp only [hpos, ite_true]
      apply bind_congr'; intro _ s1 _
      apply bind_congr'; intro dm s2 _
      apply bind_congr'; intro arg s3 _
      apply bind_congr'; intro r s4 _
      apply bind_congr'; intro nn s5 _
      split
      · apply bind_congr'; intro g s6 _
        apply bind_congr'; intro bd s7 _
        obtain ⟨b, dd⟩ := bd
        apply bind_congr'; intro t s8 ht
        cases t
        · rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          apply bind_congr'; intro lb s9 hlb
          have := stall_progress env hns b _ _ _ lb ht hlb
          exact ih _ _ _ _ _ (by omega) (by omega)
      · exact ih _ _ _ _ _ (by omega) (by omega)
    · rw [skipLoopG.eq_def, skipLoopG.eq_def]
      simp only [hpos, ite_false]

/-- `tell()` never needs its stall fuel when no object stalls: for every state, object
behaviour without a stall and every `stall`, `tell` answers exactly what it answers with the
fuel of the source's bound alone (`skip_bytes` rounds, `stall = 0`); with that bound the skip
loop never reaches its `ModelFuel` branch (`skipLoopBound_proven`), and the feed loop is a
`for` over `range(skip_bytes, len(next_input))`, recursion on its length with no fuel. -/
def TellNoStall : Prop := ∀ {σ : Type} (env : Env σ), NoStall env → ∀ (stall : Nat) (s : S σ),
  tell env stall s = tell env 0 s

theorem tellNoStall_proven : TellNoStall := by
  intro σ env hns stall s
  have key : ∀ (d ni : PV) (sb : Int) (fl : PV) (c : Int) (k : Nat),
      skipLoop env d ni (sb.toNat + k) sb 1 fl c = skipLoop env d ni (sb.toNat + 0) sb 1 fl c := by
    intro d ni sb fl c k
    funext s
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [← ihk]
      have h2 : ∀ F, sb.toNat ≤ F → skipLoopG env (throw fuelE) d ni (F + 1) sb 1 fl c s =
          skipLoopG env (throw fuelE) d ni F sb 1 fl c s := by
        intro F hF
        exact skipLoop_succ env hns d ni F sb 1 fl c s hF (by omega)
      show skipLoopG env (throw fuelE) d ni (sb.toNat + k + 1) sb 1 fl c s = _
      exact h2 _ (by omega)
  unfold tell
  simp only [key]

/-- `tell()` whole: the body (`TellSpec`), its skip loop never out of fuel at the source's
bound (`SkipLoopBound`), and no stall fuel needed (`TellNoStall`). -/
def TellAll : Prop := TellSpec ∧ SkipLoopBound ∧ TellNoStall

theorem tellAll_proven : TellAll := ⟨tellSpec_proven, skipLoopBound_proven, tellNoStall_proven⟩

end PyLean.PyIO.Txt
