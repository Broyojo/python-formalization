import PyLean.PyIO.BufSpec3

/-!
`BufferedWriter.write` (`Lib/_pyio.py:1261-1287`, with `BufferedRandom.write`'s undo of
read-ahead, :1481-1487) end to end: one statement for every argument, state and raw
stream, with `except BlockingIOError as e` (:1279) as an `isinstance` test over the class
hierarchy the raw recorded (`BP2.excIsInst`), so a user subclass raised by the raw's
`closed` inside the flush of :1278 is caught and re-raised as `BlockingIOError`.
-/

namespace PyLean.PyIO

open PyLean

/-- The MRO of `class MyBlockingError(BlockingIOError)`. -/
def myBlockingMro : List String :=
  ["MyBlockingError", "BlockingIOError", "OSError", "Exception", "BaseException", "object"]

/-- A raw whose `closed`, read the second time (inside the flush of :1278, at :1301),
raises `MyBlockingError(errno.EIO, 'x')`, a user subclass of `BlockingIOError`. -/
def subRaw : Raw :=
  { data := [], pos := 0, rs := [], ws := [], ss := [], excMro := [],
    cs := [.ok, .raise "MyBlockingError" "EIO|x|unset" myBlockingMro], qs := [], flushRet := none,
    canRead := false, canWrite := true, canSeek := false, closed := false, closeFail := none,
    hooks := [], tick := 0, log := [] }

def subState : BufP :=
  { raw := subRaw, detached := false, kind := 1, size := 4, readBuf := [], readPos := 0,
    writeBuf := [], rl := false, wl := false, hung := false }

/-- `write(b)` of a `BufferedWriter` or `BufferedRandom`, end to end, for every argument
(bytes-like or a `str`), state and raw stream:
* a `BufferedRandom` with read-ahead undoes it under the read lock (held already: the
  thread hangs) with one `self.raw.seek(read_pos - len(read_buf), 1)` (:1481-1485), whose
  exception propagates unchanged with the read buffer kept; the read buffer is emptied;
* a `str` raises `TypeError("can't write str to binary stream")` (:1262-1263);
* under the write lock (held already: the thread hangs; released whatever happens):
  `self.closed` once, its exception propagating unchanged, true raising
  `ValueError('write to closed file')` (:1265-1266); a buffer already over `buffer_size`
  is pre-flushed (:1269-1272), its exception propagating unchanged, whatever its class;
  `b` is appended and `written = len(b)` (:1273-1275); over `buffer_size`, the buffer is
  flushed (:1276-1278): success returns `written`; an exception `e` that is an instance
  of `BlockingIOError` (its own class, or a subclass by its MRO) with the buffer still over
  `buffer_size` cuts the buffer to `buffer_size` and raises `BlockingIOError(e.errno,
  e.strerror, written - overage)` (:1279-1286), not over returns `written`; any other
  exception propagates unchanged;
* `e.errno`/`e.strerror` are the caught exception's own: an `e` whose errno prints as `en`
  and strerror as `se` gives `en` and `se`; the flush's own gives `EAGAIN` and its text;
* concretely, a raw whose `closed` raises the user subclass `MyBlockingError(EIO, 'x')`
  inside that flush makes `write(b'abcdefg')` at size 4 raise `BlockingIOError(EIO, 'x', 4)`
  (not the `MyBlockingError`) and keep `b'abcd'`. -/
def BufWriteEndSpec : Prop :=
  (∀ (b : Option (List Nat)) (R : PH) (s : BufP),
    BP2.writeArg b R s =
      match (if s.kind = 2 ∧ s.readBuf ≠ [] then
          if s.rl then ({ s with hung := true }, .error hangErr) else
          relock false <|
          match BP2.rawSeekRaw ((s.readPos : Int) - s.readBuf.length) 1 R { s with rl := true } with
          | (s1, .error e) => (s1, .error e)
          | (s1, .ok _) => ({ s1 with readBuf := [], readPos := 0 }, .ok ())
        else (s, .ok ()) : BufP × Py Unit) with
      | (s0, .error e) => (s0, .error e)
      | (s0, .ok ()) =>
        match b with
        | none => (s0, .error (.typeError "can't write str to binary stream"))
        | some b =>
          if s0.wl then ({ s0 with hung := true }, .error hangErr) else
          relock true <|
          match BP2.closed R { s0 with wl := true } with
          | (s1, .error e) => (s1, .error e)
          | (s1, .ok true) => (s1, .error (.valueError "write to closed file"))
          | (s1, .ok false) =>
            match (if s1.writeBuf.length > s1.size then BP2.flushUnlocked (BP2.fuelOf s1) R s1
                   else (s1, .ok ())) with
            | (s2, .error e) => (s2, .error e)
            | (s2, .ok ()) =>
              let s3 : BufP := { s2 with writeBuf := s2.writeBuf ++ b }
              if s3.writeBuf.length > s3.size then
                match BP2.flushUnlocked (BP2.fuelOf s3) R s3 with
                | (s4, .ok ()) => (s4, .ok (.int b.length))
                | (s4, .error e) =>
                  if e.className = "BlockingIOError" ∨
                      (s4.raw.excMro.head? = some e.className ∧ "BlockingIOError" ∈ s4.raw.excMro) then
                    if s4.writeBuf.length > s4.size then
                      let w : Int := (b.length : Int) - ((s4.writeBuf.length : Int) - s4.size)
                      ({ s4 with writeBuf := s4.writeBuf.take s4.size },
                        .error (BP2.blockingIO (BP2.excErrno e) (BP2.excStrerror e) w))
                    else (s4, .ok (.int b.length))
                  else (s4, .error e)
              else (s3, .ok (.int b.length))) ∧
  (∀ (en se wr : String), '|' ∉ en.toList → '|' ∉ wr.toList →
    BP2.excErrno (.named "BlockingIOError" (en ++ "|" ++ se ++ "|" ++ wr)) = en ∧
    BP2.excStrerror (.named "BlockingIOError" (en ++ "|" ++ se ++ "|" ++ wr)) = se) ∧
  BP2.excErrno BP2.blockingNone = "EAGAIN" ∧
  BP2.excStrerror BP2.blockingNone = "write could not complete without blocking" ∧
  (∀ R : PH, (BP2.write [97, 98, 99, 100, 101, 102, 103] R subState).2 =
      .error (BP2.blockingIO "EIO" "x" 4) ∧
    (BP2.write [97, 98, 99, 100, 101, 102, 103] R subState).1.writeBuf = [97, 98, 99, 100])

theorem excIsInst_iff (mro : List String) (e : PyExc) (cls : String) :
    BP2.excIsInst mro e cls = true ↔
      (e.className = cls ∨ (mro.head? = some e.className ∧ cls ∈ mro)) := by
  simp [BP2.excIsInst]

theorem bufWriteEndSpec_proven : BufWriteEndSpec := by
  obtain ⟨h1, h2, h3, h4⟩ := bufWriteSpec_proven
  refine ⟨?_, h2, h3, h4, fun R => ⟨rfl, rfl⟩⟩
  intro b R s
  rw [h1 b R s]
  rcases (if s.kind = 2 ∧ s.readBuf ≠ [] then
          if s.rl then ({ s with hung := true }, .error hangErr) else
          relock false <|
          match BP2.rawSeekRaw ((s.readPos : Int) - s.readBuf.length) 1 R { s with rl := true } with
          | (s1, .error e) => (s1, .error e)
          | (s1, .ok _) => ({ s1 with readBuf := [], readPos := 0 }, .ok ())
        else (s, .ok ()) : BufP × Py Unit) with ⟨s0, e | ⟨⟩⟩
  · rfl
  cases b with
  | none => rfl
  | some b =>
    simp only []
    rw [writeWSpec_proven b R s0]
    simp only [excIsInst_iff]
    congr

end PyLean.PyIO
