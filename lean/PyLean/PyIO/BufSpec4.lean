import PyLean.PyIO.BufSpec3

/-!
`Lib/_pyio.py`, buffered streams: `close` (the mixin's, :813-819, and
`BufferedWriter.close`, :1327-1340) and `_BufferedIOMixin.detach` (:821-827), for every
state and every scripted, lying, raising or re-entrant raw stream. Same conventions as
`PyIO/BufSpec2.lean`.
-/

namespace PyLean.PyIO

open PyLean

/-- One call `self.raw.close()` (`AttributeError` after a re-entrant `detach`): its
exception propagates. -/
def RawCloseAns (R : PH) (s : BufP) : BufP × Py Unit :=
  match BP2.onRaw "close" .close Raw.close R s with
  | (s1, .error e) => (s1, .error e)
  | (s1, .ok (.error e)) => (s1, .error e)
  | (s1, .ok (.ok ())) => (s1, .ok ())

theorem rawClose_eq (R : PH) (s : BufP) : BP2.rawClose R s = RawCloseAns R s := by
  simp only [BP2.rawClose, RawCloseAns, BP2.bind_def]
  rcases BP2.onRaw "close" .close Raw.close R s with ⟨s1, e | (e | _)⟩ <;> rfl

/-- `try: self.flush() finally: self.raw.close()` once the flush answered `fl`: the close
always runs; its exception wins over the flush's; else the flush's propagates; else
`None`. -/
def closeTail (fl : Py Val) (p : BufP × Py Unit) : BufP × Py Val :=
  match p with
  | (s3, .error e) => (s3, .error e)
  | (s3, .ok ()) =>
    match fl with
    | .error e => (s3, .error e)
    | .ok _ => (s3, .ok .none)

/-- `close()`, for every state and raw stream. A `BufferedReader` (the mixin's,
:813-819): after `detach` (`self.raw is None`) nothing, `None`; otherwise `self.closed`
once (its exception propagates; true gives `None` with no call); false runs `self.flush()`
(`BufFlushSpec`) and then, whatever the flush did, one call `self.raw.close()` (after a
re-entrant `detach` in the flush, `AttributeError`): the close's exception wins, else the
flush's propagates, else `None`. A `BufferedWriter` or `BufferedRandom`
(:1327-1340): under the write lock (held already: the thread hangs), `self.raw is None or
self.closed` (no `closed` read after `detach`; its exception propagates with the lock
released); true gives `None`; otherwise, with the lock released, `self.flush()`, then
under the lock again (held by a re-entered call: the thread hangs) one call
`self.raw.close()`, with the same outcome rule. -/
def BufCloseSpec : Prop := ∀ (R : PH) (s : BufP),
  BP2.close R s =
    if s.kind = 0 then
      if s.detached then (s, .ok .none) else
      match BP2.closed R s with
      | (s1, .error e) => (s1, .error e)
      | (s1, .ok true) => (s1, .ok .none)
      | (s1, .ok false) =>
        match BP2.flush R s1 with
        | (s2, fl) => closeTail fl (RawCloseAns R s2)
    else
      if s.wl then ({ s with hung := true }, .error hangErr) else
      match (if s.detached then ({ s with wl := true }, .ok true) else BP2.closed R { s with wl := true }
          : BufP × Py Bool) with
      | (s1, .error e) => ({ s1 with wl := false }, .error e)
      | (s1, .ok true) => ({ s1 with wl := false }, .ok .none)
      | (s1, .ok false) =>
        match BP2.flush R { s1 with wl := false } with
        | (s2, fl) =>
          if s2.wl then ({ s2 with hung := true }, .error hangErr) else
          match RawCloseAns R { s2 with wl := true } with
          | (s3, r) => closeTail fl ({ s3 with wl := false }, r)

theorem bufCloseSpec_proven : BufCloseSpec := by
  intro R s
  simp only [BP2.close, BP2.bind_def, BP2.get]
  by_cases hk : s.kind = 0
  · simp only [hk, ite_true]
    by_cases hd : s.detached = true
    · simp [hd, BP2.pure_def]
    · simp only [hd, Bool.false_eq_true, ite_false, BP2.bind_def]
      rcases BP2.closed R s with ⟨s1, e | (_ | _)⟩
      · rfl
      · simp only [Bool.false_eq_true, ite_false, BP2.bind_def, attempt_def, rawClose_eq]
        rcases BP2.flush R s1 with ⟨s2, fl⟩
        simp only []
        rcases RawCloseAns R s2 with ⟨s3, e | _⟩
        · rfl
        · rcases fl with e | v <;> rfl
      · rfl
  · obtain ⟨raw, det, kind, size, rb, rp, wb, rl, wl, hung, wsub⟩ := s
    simp only at hk
    cases wl
    · cases det
      · rcases hc : BP2.closed R ⟨raw, false, kind, size, rb, rp, wb, rl, true, hung, wsub⟩ with
          ⟨s1, e | (_ | _)⟩
        · simp [BP2.close, hk, withLock_w, hc, BP2.bind_def, BP2.get, BP2.pure_def, BP2.thr]
        · rcases hf : BP2.flush R { s1 with wl := false } with ⟨s2, fl⟩
          by_cases h2 : s2.wl = true
          · simp [BP2.close, hk, withLock_w, hc, hf, h2, BP2.bind_def, BP2.get, BP2.pure_def,
              BP2.thr, attempt_def, closeTail]
          · rcases hr : RawCloseAns R { s2 with wl := true } with ⟨s3, r⟩
            simp only [BP2.close, hk, withLock_w, hc, hf, h2, hr, rawClose_eq, BP2.bind_def,
              BP2.get, BP2.pure_def, attempt_def, Bool.false_eq_true, ite_false, if_false]
            rcases r with e | _ <;> rcases fl with e' | v <;> rfl
        · simp [BP2.close, hk, withLock_w, hc, BP2.bind_def, BP2.get, BP2.pure_def]
      · simp [BP2.close, hk, withLock_w, BP2.bind_def, BP2.get, BP2.pure_def]
    · simp [BP2.close, hk, withLock_w, BP2.bind_def, BP2.get]

/-- `_BufferedIOMixin.detach()` (:821-827), for every state and raw stream: after
`detach` (`self.raw is None`) `ValueError('raw stream already detached')` with no call;
otherwise `self.flush()` (`BufFlushSpec`), whose exception propagates with the stream still
attached; then `raw = self._raw; self._raw = None; return raw`: the stream is detached and
the answer is the raw object (`.bool true`, the harness's `is raw` test), or `None` when
the flush re-entered `detach` and left `self._raw` `None` already. -/
def BufDetachSpec : Prop := ∀ (R : PH) (s : BufP),
  BP2.detach R s =
    if s.detached then (s, .error (.valueError "raw stream already detached")) else
    match BP2.flush R s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok _) => ({ s1 with detached := true }, .ok (if s1.detached then .none else .bool true))

theorem bufDetachSpec_proven : BufDetachSpec := by
  intro R s
  simp only [BP2.detach, BP2.bind_def, BP2.get]
  by_cases hd : s.detached = true
  · simp [hd, BP2.thr, BP2.bind_def]
  · simp only [hd, Bool.false_eq_true, ite_false, BP2.bind_def]
    rcases BP2.flush R s with ⟨s1, e | v⟩
    · rfl
    · simp only [BP2.get, BP2.mod, BP2.bind_def, BP2.pure_def]

end PyLean.PyIO
