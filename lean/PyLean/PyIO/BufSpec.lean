import PyLean.PyIO.BufProps

/-!
`Lib/_pyio.py`, buffered streams: what `tell()` (`_BufferedIOMixin.tell` :785-789,
`BufferedReader.tell` :1223-1225, `BufferedWriter.tell` :1317-1318,
`BufferedRandom.tell` :1447-1451) and `BufferedReader._peek_unlocked` (:1145-1154)
return, for every state, over the scripted, re-entrant raw stream of `PyIO/BufRaw.lean`
(`BP2`, `PyIO/BufPy.lean`).

`BP2.onRaw "tell" .tell Raw.tell` is the call `self.raw.tell()`: the attribute read
(`AttributeError` after `detach`), the call into user code (which may re-enter the
buffered object through the handler `R` and change its state), and its answer, which is
an int, a non-int (`.wrong`, a str), or an exception. `BP2.rawRead k` is
`self.raw.read(k)` (`RawIOBase.read` over the raw's `readinto`): `none` for `None`.
-/

namespace PyLean.PyIO

open PyLean

/-- `tell()` of every buffered kind, for every state and every behaviour of the raw
stream: one call `self.raw.tell()`; its exception propagates; a non-int answer raises
the `TypeError` of `pos < 0`; a negative int raises
`OSError('tell() returned an invalid position')`; otherwise, with `s1` the state after
the call (a re-entrant call may have changed the buffers), a writer, or a
`BufferedRandom` whose write buffer was non-empty before the call, returns
`pos + len(write_buf)`, and a reader, or a `BufferedRandom` with an empty write buffer,
`max(pos - len(read_buf) + read_pos, 0)`. -/
def BufTellSpec : Prop := ∀ (R : PH) (s : BufP),
  let useW : Bool := s.kind == 1 || (s.kind != 0 && !s.writeBuf.isEmpty)
  BP2.tell R s =
    match BP2.onRaw "tell" .tell Raw.tell R s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok (.error e)) => (s1, .error e)
    | (s1, .ok (.ok .wrong)) => (s1, .error (strLtErr "<"))
    | (s1, .ok (.ok (.int n))) =>
      if n < 0 then (s1, .error (osError "tell() returned an invalid position"))
      else (s1, .ok (.int (if useW then n + s1.writeBuf.length
                           else max (n - s1.readBuf.length + s1.readPos) 0)))

theorem bufTellSpec_proven : BufTellSpec := by
  intro R s
  have hm : BP2.mixTell R s =
      match BP2.onRaw "tell" .tell Raw.tell R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok (.error e)) => (s1, .error e)
      | (s1, .ok (.ok .wrong)) => (s1, .error (strLtErr "<"))
      | (s1, .ok (.ok (.int n))) =>
        if n < 0 then (s1, .error (osError "tell() returned an invalid position")) else (s1, .ok n) := by
    simp only [BP2.mixTell, BP2.rawTellPlain, BP2.bind_def]
    rcases BP2.onRaw "tell" .tell Raw.tell R s with ⟨s1, r⟩
    rcases r with e | (e | (n | _))
    · rfl
    · rfl
    · by_cases hn : n < 0 <;> simp [BP2.ofPy, BP2.thr, BP2.pure_def, hn]
    · rfl
  have hR : BP2.tellR R s = match BP2.mixTell R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok t) => (s1, .ok (.int (max (t - s1.readBuf.length + s1.readPos) 0))) := by
    simp only [BP2.tellR, BP2.bind_def]
    rcases BP2.mixTell R s with ⟨s1, _ | t⟩ <;> rfl
  have hW : BP2.tellW R s = match BP2.mixTell R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok t) => (s1, .ok (.int (t + s1.writeBuf.length))) := by
    simp only [BP2.tellW, BP2.bind_def]
    rcases BP2.mixTell R s with ⟨s1, _ | t⟩ <;> rfl
  have ht : BP2.tell R s =
      if (s.kind == 1 || (s.kind != 0 && !s.writeBuf.isEmpty)) then BP2.tellW R s
      else BP2.tellR R s := by
    simp only [BP2.tell, BP2.bind_def, BP2.get]
    by_cases k0 : s.kind = 0
    · simp [k0]
    · by_cases k1 : s.kind = 1
      · simp [k1]
      · by_cases hw : s.writeBuf = [] <;> simp [k0, k1, hw]
  simp only
  rw [ht]
  rcases hc : BP2.onRaw "tell" .tell Raw.tell R s with ⟨s1, e | (e | (n | _))⟩ <;>
    by_cases hu : (s.kind == 1 || (s.kind != 0 && !s.writeBuf.isEmpty)) = true <;>
    simp only [hu, ite_true, ite_false, Bool.false_eq_true, hW, hR, hm, hc] <;>
    by_cases hn : n < 0 <;> simp [hn]

/-- `BufferedReader._peek_unlocked(n)`, for every state and every behaviour of the raw
stream, with `have = len(read_buf) - read_pos` unread bytes and `want = min(n,
buffer_size)`: when `have >= want` and `have > 0` it returns those bytes with no call and
no change; otherwise exactly one call `self.raw.read(buffer_size - have)`, whose
exception propagates; when it returns non-empty bytes `d`, the read buffer becomes the
unread bytes of the state after the call (a re-entrant call may have changed them)
followed by `d`, at position 0, and that is returned; when it returns `b''` or `None`,
the unread bytes of the state after the call are returned unchanged. -/
def PeekUnlockedSpec : Prop := ∀ (n : Nat) (R : PH) (s : BufP),
  let have' := (BP2.tail s).length
  BP2.peekUnlocked n R s =
    if have' < min n s.size ∨ have' = 0 then
      match BP2.rawRead (s.size - have') true R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok (some d)) =>
        if d ≠ [] then ({ s1 with readBuf := BP2.tail s1 ++ d, readPos := 0 }, .ok (BP2.tail s1 ++ d))
        else (s1, .ok (BP2.tail s1))
      | (s1, .ok none) => (s1, .ok (BP2.tail s1))
    else (s, .ok (BP2.tail s))

theorem peekUnlockedSpec_proven : PeekUnlockedSpec := by
  intro n R s
  simp only [BP2.peekUnlocked, BP2.bind_def, BP2.get]
  split
  · rw [BP2.bind_def]
    rcases BP2.rawRead (s.size - (BP2.tail s).length) true R s with ⟨s1, e | (_ | d)⟩
    · rfl
    · rfl
    · by_cases hd : d ≠ []
      · simp [hd, BP2.mod, BP2.bind_def, BP2.get, BP2.pure_def, BP2.tail]
      · simp [hd, BP2.bind_def, BP2.get, BP2.pure_def]
  · rfl

/-- `BufferedReader.peek(n)` (:1134-1143) and `BufferedRandom.peek(n)` (:1469-1471), for
every state and raw stream: a `BufferedRandom` first runs `self.flush()`, whose exception
propagates; then `self.closed` (`self.raw.closed`) is read once: its exception
propagates, a true value raises `ValueError('peek of closed file')`; then the read lock
is taken (a lock this thread already holds hangs the thread, `hangErr`), and the result
is `_peek_unlocked(n)` (`PeekUnlockedSpec`) as bytes, with the lock released after it
whatever it did. A negative `n` peeks as `0` (`want = min(n, buffer_size)` is then never
above `have`). -/
def PeekSpec : Prop := ∀ (n : Int) (R : PH) (s : BufP),
  let pre : BufP × Py Unit :=
    if s.kind = 2 then
      match BP2.flush R s with
      | (s', .ok _) => (s', .ok ())
      | (s', .error e) => (s', .error e)
    else (s, .ok ())
  BP2.peek n R s =
    match pre with
    | (s0, .error e) => (s0, .error e)
    | (s0, .ok ()) =>
      match BP2.closed R s0 with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok true) => (s1, .error (.valueError "peek of closed file"))
      | (s1, .ok false) =>
        if s1.rl then ({ s1 with hung := true }, .error hangErr) else
        match BP2.peekUnlocked n.toNat R { s1 with rl := true } with
        | (s2, r) => ({ s2 with rl := false }, r.map Val.bytes)

theorem peekSpec_proven : PeekSpec := by
  intro n R s
  simp only [BP2.peek, BP2.flushIfRandom, BP2.checkClosed, BP2.bind_def, BP2.get]
  by_cases hk : s.kind = 2
  · simp only [hk, ite_true, BP2.bind_def]
    rcases BP2.flush R s with ⟨s0, e | v⟩
    · rfl
    · simp only [BP2.pure_def]
      rcases BP2.closed R s0 with ⟨s1, e | (_ | _)⟩
      · rfl
      · simp only [BP2.withLock, Bool.false_eq_true, ite_false, BP2.pure_def]
        by_cases hr : s1.rl = true
        · simp [hr]
        · simp only [hr, Bool.false_eq_true, ite_false]
          rcases BP2.peekUnlocked n.toNat R { s1 with rl := true } with ⟨s2, e | d⟩ <;> rfl
      · rfl
  · simp only [hk, ite_false, BP2.pure_def]
    rcases BP2.closed R s with ⟨s1, e | (_ | _)⟩
    · rfl
    · simp only [BP2.withLock, Bool.false_eq_true, ite_false, BP2.pure_def]
      by_cases hr : s1.rl = true
      · simp [hr]
      · simp only [hr, Bool.false_eq_true, ite_false]
        rcases BP2.peekUnlocked n.toNat R { s1 with rl := true } with ⟨s2, e | d⟩ <;> rfl
    · rfl

/-- `_read_unlocked(k)` for `0 <= k <= len(read_buf) - read_pos` takes the first `k`
unread bytes and advances the position, with no call (_pyio.py:1112-1116). -/
theorem readUnlocked_fast (k : Int) (R : PH) (s : BufP) (h0 : 0 ≤ k)
    (hk : k ≤ ((BP2.tail s).length : Int)) :
    BP2.readUnlocked k R s =
      ({ s with readPos := s.readPos + k.toNat }, .ok (some ((BP2.tail s).take k.toNat))) := by
  have h1 : ¬ (k = -1) := by omega
  simp only [BP2.readUnlocked, BP2.bind_def, BP2.get, h1, ite_false, hk, ite_true, BP2.mod,
    BP2.pure_def]

/-- `BufferedReader.read1(size)` (:1156-1168) and `BufferedRandom.read1(size)`
(:1473-1475), for every state and raw stream: a `BufferedRandom` first runs
`self.flush()`, whose exception propagates; `self.closed` is read once (its exception
propagates, a true value raises `ValueError('read of closed file')`); a negative size
means `buffer_size`; a size of 0 returns `b''` with no lock and no call; otherwise the
read lock is taken (held already: the thread hangs), `_peek_unlocked(1)` runs
(`PeekUnlockedSpec`: at most one raw read, only when nothing is buffered), its exception
propagates with the lock released, and then the first `min(size, have)` of the `have`
unread bytes are returned and consumed, with no further call. -/
def Read1Spec : Prop := ∀ (size : Int) (R : PH) (s : BufP),
  let pre : BufP × Py Unit :=
    if s.kind = 2 then
      match BP2.flush R s with
      | (s', .ok _) => (s', .ok ())
      | (s', .error e) => (s', .error e)
    else (s, .ok ())
  BP2.read1 size R s =
    match pre with
    | (s0, .error e) => (s0, .error e)
    | (s0, .ok ()) =>
      match BP2.closed R s0 with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok true) => (s1, .error (.valueError "read of closed file"))
      | (s1, .ok false) =>
        let n : Int := if size < 0 then s1.size else size
        if n = 0 then (s1, .ok (.bytes [])) else
        if s1.rl then ({ s1 with hung := true }, .error hangErr) else
        match BP2.peekUnlocked 1 R { s1 with rl := true } with
        | (s2, .error e) => ({ s2 with rl := false }, .error e)
        | (s2, .ok _) =>
          let k := (min n (BP2.tail s2).length).toNat
          ({ s2 with readPos := s2.readPos + k, rl := false }, .ok (.bytes ((BP2.tail s2).take k)))

theorem read1Spec_proven : Read1Spec := by
  intro size R s
  have core : ∀ s1 : BufP,
      (do
        let s ← BP2.get
        let n : Int := if size < 0 then s.size else size
        if n = 0 then pure (Val.bytes []) else
        BP2.withLock false do
          let _ ← BP2.peekUnlocked 1
          let s ← BP2.get
          let r ← BP2.readUnlocked (min n (BP2.tail s).length)
          pure (BP2.optBytes r) : PM Val) R s1 =
      (let n : Int := if size < 0 then s1.size else size
        if n = 0 then (s1, .ok (.bytes [])) else
        if s1.rl then ({ s1 with hung := true }, .error hangErr) else
        match BP2.peekUnlocked 1 R { s1 with rl := true } with
        | (s2, .error e) => ({ s2 with rl := false }, .error e)
        | (s2, .ok _) =>
          let k := (min n (BP2.tail s2).length).toNat
          ({ s2 with readPos := s2.readPos + k, rl := false }, .ok (.bytes ((BP2.tail s2).take k)))) := by
    intro s1
    simp only [BP2.bind_def, BP2.get]
    by_cases hn : (if size < 0 then (s1.size : Int) else size) = 0
    · simp only [hn, ite_true, BP2.pure_def]
    · simp only [hn, ite_false, BP2.withLock, Bool.false_eq_true]
      by_cases hr : s1.rl = true
      · simp [hr]
      · simp only [hr, Bool.false_eq_true, ite_false]
        rcases hp : BP2.peekUnlocked 1 R { s1 with rl := true } with ⟨s2, e | d⟩
        · simp only [BP2.bind_def, hp]
        · have hpos : 0 < (if size < 0 then (s1.size : Int) else size) := by
            split <;> omega
          simp only [BP2.bind_def, hp, BP2.get]
          rw [readUnlocked_fast _ R s2 (by omega) (by omega)]
          simp [BP2.pure_def, BP2.optBytes]
  simp only [BP2.read1, BP2.flushIfRandom, BP2.checkClosed, BP2.bind_def, BP2.get]
  by_cases hk : s.kind = 2
  · simp only [hk, ite_true, BP2.bind_def]
    rcases BP2.flush R s with ⟨s0, e | v⟩
    · rfl
    · simp only [BP2.pure_def]
      rcases BP2.closed R s0 with ⟨s1, e | (_ | _)⟩
      · rfl
      · simp only [BP2.pure_def, Bool.false_eq_true, ite_false]
        exact core s1
      · rfl
  · simp only [hk, ite_false, BP2.pure_def]
    rcases BP2.closed R s with ⟨s1, e | (_ | _)⟩
    · rfl
    · simp only [BP2.pure_def, Bool.false_eq_true, ite_false]
      exact core s1
    · rfl

end PyLean.PyIO
