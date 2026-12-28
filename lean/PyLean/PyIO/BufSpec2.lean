import PyLean.PyIO.BufSpec
import PyLean.PyIO.BufOps

/-!
`Lib/_pyio.py`, buffered streams: what `BufferedReader._read_unlocked` (:1082-1132),
`BufferedReader.read` / `BufferedRandom.read` (:1069-1080, :1459-1463),
`BufferedWriter._flush_unlocked` (:1300-1315), `flush` (:808-811, :1296-1298),
`BufferedWriter.write` / `BufferedRandom.write` (:1261-1287, :1481-1487), `seek`
(:779-783, :1227-1236, :1320-1325), `truncate` (:1289-1294, :1453-1457),
`BufferedRandom.readinto(1)` (:1465-1467, :1477-1479) and the delegating inquiries
(:831-833, :1062-1063, :1258-1259) do, for every state, over the scripted, re-entrant
raw stream of `PyIO/BufRaw.lean` (`BP2`, `PyIO/BufPy.lean`).

Every call into the raw stream (`BP2.onRaw`, `BP2.rawRead`, `BP2.closed`) is user code:
it may raise, answer anything its script says, and re-enter the buffered object through
the handler `R`, changing its state; each statement reads the state after the call.
Loops are stated one iteration at a time, for every fuel (the fuel is a model bound,
`PyExc.modelFuel`, never a Python outcome), together with what holds whenever the loop
returns.

Scope, as the model's types fix it: sizes, positions and `whence` are ints (or `None`),
the data written is bytes-like or a `str` (`BP2.writeArg`), and the raw stream is a
`RawIOBase` subclass, so `hasattr(self.raw, 'readall')` (:1091) is true and the loop
for a raw without `readall` (:1097-1107) is not modelled. The class of an exception
raised by `raw.closed` is the one its name gives (no user subclass of
`BlockingIOError` there).
-/

namespace PyLean.PyIO

open PyLean

/-- `self.flush()` when the object is a `BufferedRandom`; nothing otherwise. -/
def randPre (R : PH) (s : BufP) : BufP × Py Unit :=
  if s.kind = 2 then
    match BP2.flush R s with
    | (s', .ok _) => (s', .ok ())
    | (s', .error e) => (s', .error e)
  else (s, .ok ())

/-- `with lock:` around a body that answered `p`: the lock is released whatever it did. -/
def relock (w : Bool) (p : BufP × Py α) : BufP × Py α :=
  ((if w then { p.1 with wl := false } else { p.1 with rl := false }), p.2)

theorem withLock_w {α : Type} (m : PM α) (R : PH) (s : BufP) :
    BP2.withLock true m R s =
      if s.wl then ({ s with hung := true }, .error hangErr) else
      match m R { s with wl := true } with
      | (s2, r) => ({ s2 with wl := false }, r) := rfl

theorem withLock_r {α : Type} (m : PM α) (R : PH) (s : BufP) :
    BP2.withLock false m R s =
      if s.rl then ({ s with hung := true }, .error hangErr) else
      match m R { s with rl := true } with
      | (s2, r) => ({ s2 with rl := false }, r) := rfl

theorem attempt_def {α : Type} (m : PM α) (R : PH) (s : BufP) :
    BP2.attempt m R s = match m R s with | (s', r) => (s', .ok r) := rfl

/-! ## `_read_unlocked` and `read` -/

/-- One iteration of the `while avail < n` loop of `_read_unlocked` (:1119-1125), for
every fuel: when `avail >= n` it stops with `nodata_val` still `b''`; otherwise exactly one
call `self.raw.read(wanted)`, whose exception propagates; `None` stops with
`nodata_val = None`, `b''` stops with `nodata_val = b''`, and other bytes are appended to
the chunks, `avail` grows by their length, and the loop goes on from the state after the
call. -/
def ReadMoreSpecOf (readMore : Int → Nat → Nat → List Nat → Int → PM (List Nat × Int × Option (List Nat))) :
    Prop := ∀ (n : Int) (wanted fuel : Nat) (chunks : List Nat) (avail : Int)
    (R : PH) (s : BufP),
  readMore n wanted (fuel + 1) chunks avail R s =
    if avail < n then
      match BP2.rawRead wanted true R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok none) => (s1, .ok (chunks, avail, none))
      | (s1, .ok (some d)) =>
        if d = [] then (s1, .ok (chunks, avail, some []))
        else readMore n wanted fuel (chunks ++ d) (avail + d.length) R s1
    else (s, .ok (chunks, avail, some []))

/-- `ReadMoreSpecOf` of the mirrored body. -/
def ReadMoreSpec : Prop := ReadMoreSpecOf BP2.readMore

theorem readMoreSpec_proven : ReadMoreSpec := by
  intro n wanted fuel chunks avail R s
  simp only [BP2.readMore]
  split
  · rw [BP2.bind_def]
    rcases BP2.rawRead wanted true R s with ⟨s1, e | (_ | d)⟩
    · rfl
    · rfl
    · by_cases hd : d = [] <;> simp [hd, BP2.pure_def]
  · rfl

/-- Whenever the loop returns, `avail` counts the bytes gathered (it starts as the length
of the first chunk, the unread buffered bytes), those bytes extend the first chunk, and
either `avail >= n` or the last raw read answered `None` or `b''` (`nodata_val`). -/
theorem readMore_result (n : Int) (wanted : Nat) (R : PH) : ∀ (fuel : Nat) (chunks : List Nat)
    (avail : Int) (s s' : BufP) (out : List Nat) (a : Int) (nd : Option (List Nat)),
    avail = chunks.length →
    BP2.readMore n wanted fuel chunks avail R s = (s', .ok (out, a, nd)) →
    a = out.length ∧ chunks <+: out ∧ (n ≤ a ∨ nd = none ∨ nd = some []) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [BP2.readMore, BP2.thr] at h
  | succ f ih =>
    intro chunks avail s s' out a nd ha h
    rw [readMoreSpec_proven] at h
    split at h
    · rcases hr : BP2.rawRead wanted true R s with ⟨s1, e | (_ | d)⟩ <;> rw [hr] at h
      · simp at h
      · simp only [Prod.mk.injEq, Except.ok.injEq] at h
        obtain ⟨-, rfl, rfl, rfl⟩ := h
        exact ⟨ha, List.prefix_refl _, by simp⟩
      · simp only at h
        split at h
        · simp only [Prod.mk.injEq, Except.ok.injEq] at h
          obtain ⟨-, rfl, rfl, rfl⟩ := h
          exact ⟨ha, List.prefix_refl _, by simp⟩
        · obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ _ _ _ (by simp [ha]) h
          exact ⟨h1, (List.prefix_append _ _).trans h2, h3⟩
    · simp only [Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨-, rfl, rfl, rfl⟩ := h
      exact ⟨ha, List.prefix_refl _, by omega⟩

/-- `BufferedReader._read_unlocked(n)` (:1082-1132) with `_reset_read_buf` (:1065-1067),
for every `n >= -1` (what every caller passes: `read` refuses smaller sizes at :1077,
`read1` passes `min(size, have)` with `size > 0`), every state and raw stream, with `t`
the unread buffered bytes:

* `n = -1` (and `None`, which `read` maps to it): the read buffer is emptied first;
  `self.raw.readall` (`AttributeError` after `detach`) runs `RawIOBase.readall` (a raw that
  inherits it), whose exception propagates; `None` from it gives `t`, or `None` when `t` is
  empty; bytes `c` give `t + c`. A raw with its own `readall` (:1091-1096): one call, whose
  exception propagates; `None` gives `t` or `None`, bytes `b` give `t + b`, any other object
  the `TypeError` of `bytes + object`. A raw with no `readall`: the `self.raw.read()` loop
  `BP2.readAllLoop` (:1097-1107) from the chunks `[t]`. A `readall` getter that raises
  (`hasattr`, :1091, runs it as a logged callback): `AttributeError` means no `readall`, so the
  same loop; any other exception propagates with no other call.
* `n <= len(t)`: the first `n` unread bytes, the position advanced by `n`, no call.
* otherwise the loop of `ReadMoreSpec` from chunks `t` with `wanted = max(buffer_size,
  n)` (its exception propagates); then, with `k = min(n, avail)`, the bytes past `k`
  become the read buffer at position 0 (in the state after the loop's calls), and the
  first `k` bytes are returned, or `nodata_val` (`None` or `b''`) when nothing at all was
  gathered. -/
def ReadUnlockedSpec : Prop := ∀ (n : Int) (R : PH) (s : BufP), -1 ≤ n →
  let t := BP2.tail s
  BP2.readUnlocked n R s =
    if n = -1 then
      let s1 : BufP := { s with readBuf := [], readPos := 0 }
      if s1.detached then (s1, .error (BP2.noneAttr "read")) else
      match s1.raw.ra with
      | .inherit =>
        match BP2.rawReadall (BP2.fuelOf s1) [] R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok none) => (s2, .ok (if t ≠ [] then some t else none))
        | (s2, .ok (some c)) => (s2, .ok (some (t ++ c)))
      | .custom _ =>
        match BP2.onRaw "readall" .readall Raw.raStep R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok (.error e)) => (s2, .error e)
        | (s2, .ok (.ok (.obj .none))) => (s2, .ok (if t ≠ [] then some t else none))
        | (s2, .ok (.ok (.obj (.bytes b)))) => (s2, .ok (some (t ++ b)))
        | (s2, .ok (.ok (.obj x))) => (s2, .error (.typeError s!"can't concat {BP2.atomName x} to bytes"))
        | (s2, .ok (.ok _)) => (s2, .error (.typeError "can't concat SelfRepr to bytes"))
      | .absent _ => BP2.readAllLoop (BP2.fuelOf s1 + s1.raw.ra.len) [.bytes t] R s1
      | .raises c m mro =>
        match BP2.onRawObj .readallGet (fun r => ({ r with excMro := mro }, PyExc.named c m)) R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok e) =>
          if mro.contains "AttributeError" then BP2.readAllLoop (BP2.fuelOf s1) [.bytes t] R s2
          else (s2, .error e)
    else if n ≤ (t.length : Int) then
      ({ s with readPos := s.readPos + n.toNat }, .ok (some (t.take n.toNat)))
    else
      match BP2.readMore n (max s.size n.toNat) (BP2.fuelOf s) t t.length R s with
      | (s2, .error e) => (s2, .error e)
      | (s2, .ok (out, a, nd)) =>
        let k := min n a
        ({ s2 with readBuf := out.drop k.toNat, readPos := 0 },
          .ok (if out ≠ [] then some (out.take k.toNat) else nd))

theorem readUnlockedSpec_proven : ReadUnlockedSpec := by
  intro n R s _
  simp only [BP2.readUnlocked, BP2.bind_def, BP2.get]
  by_cases h1 : n = -1
  · simp only [h1, ite_true, BP2.resetRead, BP2.mod, BP2.bind_def, BP2.get]
    by_cases hd : s.detached = true
    · simp [hd, BP2.thr, BP2.bind_def]
    · simp only [hd, Bool.false_eq_true, ite_false, BP2.pure_def, BP2.bind_def]
      rcases hra : s.raw.ra with _ | l | l | ⟨c, m, mro⟩
      · simp only [BP2.bind_def]
        rcases BP2.rawReadall _ [] R _ with ⟨s2, e | (_ | c)⟩ <;> rfl
      · simp only [BP2.bind_def]
        rcases BP2.onRaw "readall" RCall.readall Raw.raStep R _ with ⟨s2, e | (e | a)⟩
        · rfl
        · rfl
        · rcases a with (_ | _ | _ | _ | _) | ⟨_, _, _⟩ | _ <;> rfl
      · rfl
      · simp only [BP2.bind_def]
        rcases BP2.onRawObj RCall.readallGet _ R _ with ⟨s2, e | e⟩
        · rfl
        · by_cases ha : "AttributeError" ∈ mro <;> simp [ha, BP2.thr]
  · simp only [h1, ite_false]
    split
    · simp [BP2.mod, BP2.bind_def, BP2.pure_def]
    · rw [BP2.bind_def]
      rcases BP2.readMore _ _ _ _ _ R s with ⟨s2, e | ⟨out, a, nd⟩⟩
      · rfl
      · simp only [BP2.mod, BP2.bind_def]
        split <;> rfl

/-- What `_read_unlocked(n)` returns on its slow path, for every `n > len(t)` and raw
stream: the returned bytes followed by the new read buffer are exactly the gathered bytes
(nothing is lost or invented), the result has `min(n, avail)` bytes, and fewer than `n`
only when the last raw read answered `None` or `b''`. -/
theorem readUnlocked_slow (n : Int) (R : PH) (s s' : BufP) (d : List Nat)
    (hn : (BP2.tail s).length < n)
    (h : BP2.readUnlocked n R s = (s', .ok (some d))) :
    (BP2.tail s) <+: d ++ s'.readBuf ∧ s'.readPos = 0 ∧ d.length ≤ n ∧
      ((d.length : Int) < n → (d ++ s'.readBuf = d)) := by
  have hn1 : n ≠ -1 := by omega
  rw [readUnlockedSpec_proven n R s (by omega)] at h
  simp only [hn1, ite_false, show ¬ (n ≤ ((BP2.tail s).length : Int)) by omega] at h
  rcases hm : BP2.readMore n (max s.size n.toNat) (BP2.fuelOf s) (BP2.tail s) (BP2.tail s).length R s
    with ⟨s2, e | ⟨out, a, nd⟩⟩ <;> rw [hm] at h
  · simp at h
  · obtain ⟨ha, hp, hstop⟩ := readMore_result n _ R _ _ _ _ _ _ _ _ rfl hm
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    by_cases ho : out ≠ []
    · rw [if_pos ho] at h
      simp only [Except.ok.injEq, Option.some.injEq] at h
      subst h
      refine ⟨by simpa [List.take_append_drop] using hp, rfl, ?_, ?_⟩
      · simp only [List.length_take]; omega
      · intro hl
        simp only [List.length_take] at hl
        have : out.length ≤ (min n a).toNat := by omega
        simp [List.drop_eq_nil_of_le this]
    · rw [if_neg ho] at h
      have hout : out = [] := by simpa using ho
      subst hout
      simp only [Except.ok.injEq] at h
      have ht : BP2.tail s = [] := List.prefix_nil.mp hp
      rcases hstop with h' | h' | h'
      · simp at ha; omega
      · subst h'; simp at h
      · subst h'; simp at h; subst h; simp [ht]
        all_goals omega

/-- `BufferedReader.read(size)` (:1069-1080) and `BufferedRandom.read(size)`
(:1459-1463), for every size (`None` is `-1`), state and raw stream: a `BufferedRandom`
first runs `self.flush()`, whose exception propagates (so it flushes even when the size is
then refused); a size below `-1` raises `ValueError('invalid number of bytes to read')`
with no call; otherwise the read lock is taken (held already: the thread hangs) and the
result is `_read_unlocked(size)` (`ReadUnlockedSpec`), `None` as `None`, with the lock
released whatever it did. -/
def BufReadSpec : Prop := ∀ (size : Option Int) (R : PH) (s : BufP),
  BP2.read size R s =
    match randPre R s with
    | (s0, .error e) => (s0, .error e)
    | (s0, .ok ()) =>
      if size.getD (-1) < -1 then (s0, .error (.valueError "invalid number of bytes to read")) else
      if s0.rl then ({ s0 with hung := true }, .error hangErr) else
      match BP2.readUnlocked (size.getD (-1)) R { s0 with rl := true } with
      | (s2, .error e) => ({ s2 with rl := false }, .error e)
      | (s2, .ok r) => ({ s2 with rl := false }, .ok (BP2.optBytes r))

theorem bufReadSpec_proven : BufReadSpec := by
  intro size R s
  have core : ∀ s0 : BufP,
      (do
        if size.getD (-1) < -1 then BP2.thr (.valueError "invalid number of bytes to read")
        let r ← BP2.withLock false (BP2.readUnlocked (size.getD (-1)))
        pure (BP2.optBytes r) : PM Val) R s0 =
      (if size.getD (-1) < -1 then (s0, .error (.valueError "invalid number of bytes to read")) else
        if s0.rl then ({ s0 with hung := true }, .error hangErr) else
        match BP2.readUnlocked (size.getD (-1)) R { s0 with rl := true } with
        | (s2, .error e) => ({ s2 with rl := false }, .error e)
        | (s2, .ok r) => ({ s2 with rl := false }, .ok (BP2.optBytes r))) := by
    intro s0
    by_cases hs : size.getD (-1) < -1
    · simp [hs, BP2.bind_def, BP2.thr]
    · simp only [hs, ite_false, BP2.bind_def, BP2.pure_def, BP2.withLock, Bool.false_eq_true]
      by_cases hr : s0.rl = true
      · simp [hr]
      · simp only [hr, Bool.false_eq_true, ite_false]
        rcases BP2.readUnlocked (size.getD (-1)) R { s0 with rl := true } with ⟨s2, e | r⟩ <;> rfl
  simp only [BP2.read, BP2.flushIfRandom, BP2.bind_def, BP2.get, randPre]
  by_cases hk : s.kind = 2
  · simp only [hk, ite_true, BP2.bind_def]
    rcases BP2.flush R s with ⟨s0, e | v⟩
    · rfl
    · exact core s0
  · simp only [hk, ite_false, BP2.pure_def]
    exact core s

/-! ## `_flush_unlocked`, `flush` -/

/-- One iteration of the `while self._write_buf` loop of `_flush_unlocked`
(:1303-1315), for every fuel: an empty write buffer ends it; otherwise exactly one call
`self.raw.write(write_buf)` (`AttributeError` after `detach`): an exception whose class
derives from `BlockingIOError` becomes `RuntimeError('self.raw should implement
RawIOBase: it should not raise BlockingIOError')`, any other propagates; `None` raises
`BlockingIOError(EAGAIN, 'write could not complete without blocking', 0)`; a `str` raises
the `TypeError` of `n > len(...)`; an int above the length of the write buffer (as it is
after the call) or below 0 raises `OSError('write() returned incorrect number of
bytes')`; otherwise that many bytes are dropped from the front and the loop goes on. -/
def FlushLoopSpecOf (flushLoop : Nat → PM Unit) :
    Prop := ∀ (fuel : Nat) (R : PH) (s : BufP),
  flushLoop (fuel + 1) R s =
    if s.writeBuf = [] then (s, .ok ()) else
    match BP2.onRaw "write" (.write s.writeBuf) (fun r => r.write s.writeBuf) R s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok (.exc e _ mro)) =>
      (s1, .error (if mro.contains "BlockingIOError" then
        .named "RuntimeError" "self.raw should implement RawIOBase: it should not raise BlockingIOError"
        else e))
    | (s1, .ok .none) =>
      (s1, .error (.named "BlockingIOError" "EAGAIN|write could not complete without blocking|0"))
    | (s1, .ok (.data _)) => flushLoop fuel R s1
    | (s1, .ok .wrong) => (s1, .error (strLtErr ">"))
    | (s1, .ok (.bad v)) =>
      if v > s1.writeBuf.length ∨ v < 0 then (s1, .error (osError "write() returned incorrect number of bytes"))
      else flushLoop fuel R { s1 with writeBuf := s1.writeBuf.drop v.toNat }
    | (s1, .ok (.count k)) =>
      if k > s1.writeBuf.length then (s1, .error (osError "write() returned incorrect number of bytes"))
      else flushLoop fuel R { s1 with writeBuf := s1.writeBuf.drop k }

/-- `FlushLoopSpecOf` of the mirrored body. -/
def FlushLoopSpec : Prop := FlushLoopSpecOf BP2.flushLoop

theorem flushLoopSpec_proven : FlushLoopSpec := by
  intro fuel R s
  simp only [BP2.flushLoop, BP2.bind_def, BP2.get]
  by_cases he : s.writeBuf = []
  · simp [he, BP2.pure_def]
  · simp only [he, ite_false, BP2.bind_def]
    rcases BP2.onRaw "write" (.write s.writeBuf) (fun r => r.write s.writeBuf) R s with
      ⟨s1, e | (d | k | _ | v | _ | ⟨e, eno, mro⟩)⟩
    · rfl
    · rfl
    · simp only [BP2.get, BP2.bind_def]
      by_cases hk : k > s1.writeBuf.length
      · simp [hk, BP2.thr, BP2.bind_def]
      · simp [hk, BP2.mod, BP2.bind_def, BP2.pure_def]
    · rfl
    · simp only [BP2.get, BP2.bind_def]
      by_cases hv : v > s1.writeBuf.length ∨ v < 0
      · simp only [hv, ite_true, BP2.thr, BP2.bind_def]
      · simp only [hv, ite_false, BP2.mod, BP2.bind_def, BP2.pure_def]
    · rfl
    · simp only []
      split <;> simp_all [BP2.thr]

/-- Whenever the loop of `_flush_unlocked` returns, the write buffer is empty: it never
reports success with bytes left unwritten. -/
theorem flushLoop_empties (R : PH) : ∀ (fuel : Nat) (s s' : BufP),
    BP2.flushLoop fuel R s = (s', .ok ()) → s'.writeBuf = [] := by
  intro fuel
  induction fuel with
  | zero => intro s s' h; simp [BP2.flushLoop, BP2.thr] at h
  | succ f ih =>
    intro s s' h
    rw [flushLoopSpec_proven] at h
    by_cases he : s.writeBuf = []
    · simp only [he, ite_true, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact he
    · simp only [he, ite_false] at h
      split at h
      all_goals first
        | (simp at h; done)
        | exact ih _ _ h
        | (split at h <;> first | (simp at h; done) | exact ih _ _ h)

/-- `flush()`, for every state and raw stream. A `BufferedReader` runs the mixin's
(:808-811): `self.closed` once (its exception propagates; true raises
`ValueError('flush on closed file')`), then `self.raw.flush()`, whose exception
propagates and whose answer is dropped: `None`. A `BufferedWriter` or `BufferedRandom`
runs `BufferedWriter.flush` (:1296-1298): under the write lock (held already: the thread
hangs), `_flush_unlocked` (:1300-1315): `self.closed` once, as above, then the loop of
`FlushLoopSpec`, whose exception propagates; `None`, with the lock released whatever
happened. -/
def BufFlushSpec : Prop := ∀ (R : PH) (s : BufP),
  BP2.flush R s =
    if s.kind = 0 then
      match BP2.closed R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok true) => (s1, .error (.valueError "flush on closed file"))
      | (s1, .ok false) =>
        match BP2.onRaw "flush" .flush Raw.flush R s1 with
        | (s2, .error e) => (s2, .error e)
        | (s2, .ok (.error e)) => (s2, .error e)
        | (s2, .ok (.ok _)) => (s2, .ok .none)
    else
      if s.wl then ({ s with hung := true }, .error hangErr) else
      match BP2.closed R { s with wl := true } with
      | (s1, .error e) => ({ s1 with wl := false }, .error e)
      | (s1, .ok true) => ({ s1 with wl := false }, .error (.valueError "flush on closed file"))
      | (s1, .ok false) =>
        match BP2.flushLoop (BP2.fuelOf s) R s1 with
        | (s2, .error e) => ({ s2 with wl := false }, .error e)
        | (s2, .ok ()) => ({ s2 with wl := false }, .ok .none)

theorem bufFlushSpec_proven : BufFlushSpec := by
  intro R s
  simp only [BP2.flush, BP2.bind_def, BP2.get]
  by_cases hk : s.kind = 0
  · simp only [hk, ite_true, BP2.bind_def]
    rcases BP2.closed R s with ⟨s1, e | (_ | _)⟩
    · rfl
    · simp only [Bool.false_eq_true, ite_false, BP2.pure_def, BP2.bind_def]
      rcases BP2.onRaw "flush" .flush Raw.flush R s1 with ⟨s2, e | (e | v)⟩ <;> rfl
    · rfl
  · simp only [hk, ite_false, withLock_w, BP2.bind_def]
    by_cases hw : s.wl = true
    · simp [hw]
    · simp only [hw, Bool.false_eq_true, ite_false, BP2.flushUnlocked, BP2.bind_def, BP2.get]
      have hf : BP2.fuelOf { s with wl := true } = BP2.fuelOf s := rfl
      rcases BP2.closed R { s with wl := true } with ⟨s1, e | (_ | _)⟩
      · rfl
      · simp only [Bool.false_eq_true, ite_false, BP2.pure_def, BP2.bind_def, hf]
        rcases BP2.flushLoop (BP2.fuelOf s) R s1 with ⟨s2, e | _⟩ <;> rfl
      · rfl

/-! ## `write` -/

/-- `BufferedWriter.write(b)` (:1261-1287) after its `str` check, for every bytes `b`,
state and raw stream: under the write lock (held already: the thread hangs),
`self.closed` once (its exception propagates; true raises `ValueError('write to closed
file')`); a write buffer already longer than `buffer_size` is pre-flushed
(`_flush_unlocked`, `FlushLoopSpec`; its exception propagates, the buffer as it is);
then `b` is appended, `written = len(b)`; when the buffer is now longer than
`buffer_size` it is flushed: success returns `written`; an exception that is an
instance of `BlockingIOError` (`excIsInst`: that class, or a subclass such as a user's
`MyBlockingError` by the MRO the raw recorded for it) with the buffer (after the calls) still longer than `buffer_size`
cuts the buffer to `buffer_size` bytes and raises `BlockingIOError(e.errno, e.strerror,
written - overage)` with the overage as it is after the calls and with `e.errno` and
`e.strerror` the attributes the caught exception carries (`excErrno`, `excStrerror`),
whoever raised it: the flush's own `BlockingIOError(EAGAIN, ...)`, or one that user code
inside the flush raised (the raw's `closed`, :1301); with it no longer over, returns
`written`; any other exception propagates. The lock is released whatever
happened. -/
def WriteWSpec : Prop := ∀ (b : List Nat) (R : PH) (s : BufP),
  BP2.writeW b R s =
    if s.wl then ({ s with hung := true }, .error hangErr) else
    relock true <|
    match BP2.closed R { s with wl := true } with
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
            if BP2.excIsInst s4.raw.excMro e "BlockingIOError" then
              if s4.writeBuf.length > s4.size then
                let w : Int := (b.length : Int) - ((s4.writeBuf.length : Int) - s4.size)
                ({ s4 with writeBuf := s4.writeBuf.take s4.size },
                  .error (BP2.blockingIO (BP2.excErrno e) (BP2.excStrerror e) w))
              else (s4, .ok (.int b.length))
            else (s4, .error e)
        else (s3, .ok (.int b.length))

theorem writeWSpec_proven : WriteWSpec := by
  intro b R s
  simp only [BP2.writeW, withLock_w]
  by_cases hw : s.wl = true
  · simp [hw]
  · simp only [hw, Bool.false_eq_true, ite_false, relock, BP2.bind_def]
    rcases BP2.closed R { s with wl := true } with ⟨s1, e | (_ | _)⟩
    · rfl
    · simp only [Bool.false_eq_true, ite_false, BP2.pure_def, BP2.bind_def, BP2.get]
      by_cases hp : s1.writeBuf.length > s1.size
      · simp only [hp, ite_true, BP2.bind_def]
        rcases BP2.flushUnlocked (BP2.fuelOf s1) R s1 with ⟨s2, e | _⟩
        · rfl
        · simp only [BP2.mod, BP2.get, BP2.bind_def, BP2.attempt]
          split
          · rcases hf : BP2.flushUnlocked (BP2.fuelOf { s2 with writeBuf := s2.writeBuf ++ b }) R
                { s2 with writeBuf := s2.writeBuf ++ b } with ⟨s4, e | _⟩
            · simp only [BP2.get, BP2.bind_def, attempt_def, hf]
              by_cases hb : BP2.excIsInst s4.raw.excMro e "BlockingIOError" = true
              · by_cases ho : s4.writeBuf.length > s4.size
                · simp [hb, ho, BP2.thr, BP2.pure_def, BP2.mod, BP2.bind_def, BP2.get]
                · simp [hb, ho, BP2.thr, BP2.pure_def, BP2.mod, BP2.bind_def, BP2.get]
              · simp [hb, BP2.thr]
            · simp only [BP2.bind_def, attempt_def, hf]; rfl
          · rfl
      · simp only [hp, ite_false, BP2.pure_def, BP2.bind_def, BP2.mod, BP2.get, BP2.attempt]
        split
        · rcases hf : BP2.flushUnlocked (BP2.fuelOf { s1 with writeBuf := s1.writeBuf ++ b }) R
              { s1 with writeBuf := s1.writeBuf ++ b } with ⟨s4, e | _⟩
          · simp only [BP2.get, BP2.bind_def, attempt_def, hf]
            by_cases hb : BP2.excIsInst s4.raw.excMro e "BlockingIOError" = true
            · by_cases ho : s4.writeBuf.length > s4.size
              · simp [hb, ho, BP2.thr, BP2.pure_def, BP2.mod, BP2.bind_def, BP2.get]
              · simp [hb, ho, BP2.thr, BP2.pure_def, BP2.mod, BP2.bind_def, BP2.get]
            · simp [hb, BP2.thr]
          · simp only [BP2.bind_def, attempt_def, hf]; rfl
        · rfl
    · rfl

end PyLean.PyIO
