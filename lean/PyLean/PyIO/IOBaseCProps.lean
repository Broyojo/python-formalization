import PyLean.PyIO.BaseStubs

/-! Properties of the C `_io._IOBase.readline`, `__next__`, `writelines` and
`_io._RawIOBase.read`/`readall`/`readinto`/`write` (iobase.c, 3.15.2) over the scripted
`UObj` model of `PyIO/Base.lean`, each against its `_pyio` twin (`BP`). -/

namespace PyLean.PyIO

open PyLean

/-- A `read()`/`peek()` answer both twins handle alike: `bytes`, or an exception that is not
`InterruptedError` (which C retries, `_PyIO_trap_eintr`). -/
def OkAns (r : Ret) : Prop := (∃ b, r = .bytes b) ∨ (∃ c m, r = .raise c m ∧ BC.trapEintr c = false)

/-- `read` is overridden (not `RawIOBase.read` over `readinto`) and it and `peek` answer only
`OkAns` values. -/
structure TypedRL (u : UObj) : Prop where
  raw : u.rawRead = false
  reads : ∀ r ∈ u.reads, OkAns r
  peeks : ∀ ps, u.peeks = some ps → ∀ r ∈ ps, OkAns r

theorem typedRL_read {u : UObj} (h : TypedRL u) (n : Int) (r : Ret) (rs : List Ret)
    (hr : u.reads = r :: rs) :
    TypedRL { u with log := u.log ++ [Call.read n], reads := rs } :=
  ⟨h.raw, fun x hx => h.reads x (by rw [hr]; exact List.mem_cons_of_mem _ hx), h.peeks⟩

theorem typedRL_log {u : UObj} (h : TypedRL u) (c : Call) :
    TypedRL { u with log := u.log ++ [c] } := ⟨h.raw, h.reads, h.peeks⟩

theorem typedRL_peek {u : UObj} (h : TypedRL u) (n : Int) (r : Ret) (ps : List Ret)
    (hp : u.peeks = some (r :: ps)) :
    TypedRL { u with log := u.log ++ [Call.peek n], peeks := some ps } :=
  ⟨h.raw, h.reads, fun qs hq x hx => by
    simp only [Option.some.injEq] at hq; subst hq
    exact h.peeks _ hp x (List.mem_cons_of_mem _ hx)⟩

/-- The read stage of one iteration: both loops call `read(n)` and treat its answer alike. -/
theorem readStage_twin (limit : Int) (f : Nat)
    (ih : ∀ u res, TypedRL u → BC.readlineLoop limit u res f = BP.readlineLoop limit u res f)
    (u : UObj) (res : List Nat) (n : Nat) (hT : TypedRL u) :
    (match BC.readCall u n with
      | (u, .raise c m) => if BC.trapEintr c then BC.readlineLoop limit u res f else (u, .error (excOf c m))
      | (u, .bytes b) =>
        if b = [] then (u, .ok res) else
        let res := res ++ b
        if res.getLast? = some 10 then (u, .ok res) else BC.readlineLoop limit u res f
      | (u, r) => (u, .error (osError s!"read() should have returned a bytes object, not '{r.typeName}'"))) =
    (match BP.readCall u n with
      | (u, .raise c m) => (u, .error (excOf c m))
      | (u, .none) | (u, .int 0) | (u, .bytes []) => (u, .ok res)
      | (u, .int _) => (u, .error (.typeError "can't concat int to bytearray"))
      | (u, .bytes b) =>
        let res := res ++ b
        if res.getLast? = some 10 then (u, .ok res) else BP.readlineLoop limit u res f) := by
  have hraw := hT.raw
  simp only [BC.readCall, BP.readCall, hraw, Bool.false_eq_true, ↓reduceIte, UObj.callRead]
  rcases hr : u.reads with _ | ⟨r, rs⟩
  · simp
  · have hT' := typedRL_read hT n r rs hr
    have hok := hT.reads r (by rw [hr]; exact List.mem_cons_self ..)
    rcases hok with ⟨b, rfl⟩ | ⟨c, m, rfl, hc⟩
    · simp only
      by_cases hb : b = []
      · subst hb; simp
      · obtain ⟨x, xs, rfl⟩ : ∃ x xs, b = x :: xs := by cases b <;> simp_all
        simp only [reduceCtorEq, ↓reduceIte]
        split
        · rfl
        · exact ih _ _ ⟨rfl, hT'.2, hT'.3⟩
    · simp [hc]

/-- Both loops of `readline` are equal over `TypedRL` objects. -/
theorem readlineLoop_twin (limit : Int) : ∀ (f : Nat) (u : UObj) (res : List Nat), TypedRL u →
    BC.readlineLoop limit u res f = BP.readlineLoop limit u res f := by
  intro f
  induction f with
  | zero => intro u res _; rfl
  | succ f ih =>
    intro u res hT
    simp only [BC.readlineLoop, BP.readlineLoop]
    by_cases hc : limit < 0 ∨ (res.length : Int) < limit
    · simp only [hc, ↓reduceIte]
      cases hpk : u.peekOk
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact readStage_twin limit f ih u res 1 hT
      have hps : u.peeks.isSome = true := by
        simp only [UObj.peekOk, Bool.and_eq_true] at hpk; exact hpk.2
      simp only [↓reduceIte]
      rcases hp : u.peeks with _ | ⟨_ | ⟨r, ps⟩⟩
      · simp [hp] at hps
      · simp only [UObj.callPeek, hp]
        simp only [BC.readahead, BP.nreadahead, List.length_nil, Nat.lt_irrefl, ↓reduceIte]
        exact readStage_twin limit f ih _ res 1
          ⟨hT.raw, hT.reads, fun qs hq x hx => by simp only [Option.some.injEq] at hq; subst hq; simp at hx⟩
      · simp only [UObj.callPeek, hp]
        have hT' := typedRL_peek hT 1 r ps hp
        have hok := hT.peeks _ hp r (List.mem_cons_self ..)
        rcases hok with ⟨b, rfl⟩ | ⟨c, m, rfl, he⟩
        · by_cases hb : b = []
          · subst hb
            simp only [BC.readahead, BP.nreadahead, List.length_nil, Nat.lt_irrefl, ↓reduceIte]
            exact readStage_twin limit f ih _ res 1 hT'
          · obtain ⟨hlt, hneg⟩ := readlineReadahead_proven limit res.length b hb
            have e : BP.nreadahead limit res.length (.bytes b) = .ok (BC.readahead limit res.length b) := by
              rcases hc with hc | hc
              · rw [(hneg hc).2, (hneg hc).1]
              · exact (hlt hc).2
            simp only [e]
            exact readStage_twin limit f ih _ res _ hT'
        · simp [he, BP.nreadahead]
    · simp only [hc, ↓reduceIte]

/-! ## `_io__IOBase_readline_impl` -/

/-- `_IOBase.readline(size)` (iobase.c:569-677, 3.15.2), for every object:
* a `size` outside `Py_ssize_t` raises `OverflowError` before any call (the clinic converter),
  even when looking up `peek` would raise;
* then looking up `self.peek` (:577-579): an exception other than `AttributeError` propagates,
  with no call; an `AttributeError` means the class has no `peek`;
* a `peek()` that answers anything but `bytes` raises `OSError('peek() should have returned a
  bytes object, not ...')` after that one call, and a `read()` that does the same raises
  `OSError('read() should have returned a bytes object, not ...')`;
* a `peek()` or `read()` raising `InterruptedError` is called again (the rest is what the
  object without that answer gives); with no usable `peek` (none, or its lookup raised
  `AttributeError`), `read(1)` is called;
* for every object whose `read` is overridden and whose `read`/`peek` answer `bytes` or raise
  something else (and whatever looking up `peek` does), the whole result, state and call log
  are those of `_pyio`'s `IOBase.readline` (_pyio.py:513-553), for every `size` in
  `Py_ssize_t` or `None`. -/
def IOBaseReadlineC : Prop := ∀ u : UObj,
  (∀ n, ¬InSsize n → BC.step u (.readline (some n)) =
    (u, .error (.overflowError "cannot fit 'int' into an index-sized integer"))) ∧
  (∀ l e, (l = none ∨ ∃ n, l = some n ∧ InSsize n) → u.peekLookupErr = some e →
    BC.step u (.readline l) = (u, .error e)) ∧
  (∀ c m, u.peekAttr = some (c, m) → (u.peekLookupErr = none ↔ c = "AttributeError")) ∧
  (∀ l, (l = none ∨ ∃ n, l = some n ∧ InSsize n ∧ n ≠ 0) →
    (u.peekAttr = none → ∀ r ps, u.peeks = some (r :: ps) → (r = .none ∨ ∃ k, r = .int k) →
      BC.step u (.readline l) = ({ u with log := u.log ++ [Call.peek 1], peeks := some ps },
        .error (osError s!"peek() should have returned a bytes object, not '{r.typeName}'"))) ∧
    (u.peekAttr = none → ∀ c m ps, u.peeks = some (.raise c m :: ps) → BC.trapEintr c = true →
      BC.step u (.readline l) = BC.step { u with log := u.log ++ [Call.peek 1], peeks := some ps } (.readline l)) ∧
    (u.peekLookupErr = none → u.peekOk = false → u.rawRead = false →
      (∀ r rs, u.reads = r :: rs → (r = .none ∨ ∃ k, r = .int k) →
        BC.step u (.readline l) = ({ u with log := u.log ++ [Call.read 1], reads := rs },
          .error (osError s!"read() should have returned a bytes object, not '{r.typeName}'"))) ∧
      (∀ c m rs, u.reads = .raise c m :: rs → BC.trapEintr c = true →
        BC.step u (.readline l) = BC.step { u with log := u.log ++ [Call.read 1], reads := rs } (.readline l)))) ∧
  (TypedRL u → ∀ l, (l = none ∨ ∃ n, l = some n ∧ InSsize n) →
    BC.step u (.readline l) = BP.step u (.readline l))

theorem optSsize_none_or (l : Option Int) (h : l = none ∨ ∃ n, l = some n ∧ InSsize n ∧ n ≠ 0) :
    ∃ lim, optSsize (-1) l = .ok lim ∧ (lim < 0 ∨ (0 : Int) < lim) ∧ l.getD (-1) = lim := by
  rcases h with rfl | ⟨n, rfl, hs, hn⟩
  · exact ⟨-1, rfl, by omega, rfl⟩
  · refine ⟨n, by simp [optSsize, hs], by omega, rfl⟩

theorem iobaseReadlineC_proven : IOBaseReadlineC := by
  intro u
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn; simp [BC.step, BC.readline, optSsize, hn]
  · intro l e hl he
    have hopt : ∃ lim, optSsize (-1) l = .ok lim := by
      rcases hl with rfl | ⟨n, rfl, hs⟩
      · exact ⟨-1, rfl⟩
      · exact ⟨n, by simp [optSsize, hs]⟩
    obtain ⟨lim, hopt⟩ := hopt
    simp only [BC.step, BC.readline, hopt, he]
  · intro c m hpa
    simp only [UObj.peekLookupErr, hpa]
    by_cases hc : c = "AttributeError" <;> simp [hc]
  · intro l hl
    obtain ⟨lim, hopt, hlim, -⟩ := optSsize_none_or l hl
    have hc : lim < 0 ∨ (([] : List Nat).length : Int) < lim := by simp; omega
    refine ⟨?_, ?_, ?_⟩
    · intro hpa r ps hp hr
      have hf : BC.fuelOf u = (BC.fuelOf u - 1) + 1 := by simp [BC.fuelOf]
      simp only [BC.step, BC.readline, hopt, UObj.peekLookupErr, hpa]
      rw [hf, BC.readlineLoop]
      rcases hr with rfl | ⟨k, rfl⟩ <;> simp [hlim, hp, hpa, UObj.peekOk, UObj.callPeek, Ret.typeName]
    · intro hpa c m ps hp he
      have hf : BC.fuelOf u = BC.fuelOf { u with log := u.log ++ [Call.peek 1], peeks := some ps } + 1 := by
        simp [BC.fuelOf, hp]; omega
      simp only [BC.step, BC.readline, hopt, UObj.peekLookupErr, hpa]
      rw [hf, BC.readlineLoop]
      simp [hlim, hp, hpa, UObj.peekOk, UObj.callPeek, he]
    · intro hpe hpk hraw
      have hpk' : (u.peekAttr.isNone && u.peeks.isSome) = false := hpk
      refine ⟨?_, ?_⟩
      · intro r rs hr hr'
        have hf : BC.fuelOf u = (BC.fuelOf u - 1) + 1 := by simp [BC.fuelOf]
        simp only [BC.step, BC.readline, hopt, hpe]
        rw [hf, BC.readlineLoop]
        rcases hr' with rfl | ⟨k, rfl⟩ <;>
          simp [hlim, UObj.peekOk, hpk', BC.readCall, hraw, UObj.callRead, hr, Ret.typeName]
      · intro c m rs hr he
        have hf : BC.fuelOf u = BC.fuelOf { u with log := u.log ++ [Call.read 1], reads := rs } + 1 := by
          simp [BC.fuelOf, hr]; omega
        have hpe' : ({ u with log := u.log ++ [Call.read 1], reads := rs } : UObj).peekLookupErr = none := hpe
        simp only [BC.step, BC.readline, hopt, hpe, hpe']
        rw [hf, BC.readlineLoop]
        simp [hlim, UObj.peekOk, hpk', BC.readCall, hraw, UObj.callRead, hr, he]
  · intro hT l hl
    have hopt : ∃ lim, optSsize (-1) l = .ok lim ∧ l.getD (-1) = lim := by
      rcases hl with rfl | ⟨n, rfl, hs⟩
      · exact ⟨-1, rfl, rfl⟩
      · exact ⟨n, by simp [optSsize, hs], rfl⟩
    obtain ⟨lim, hopt, hget⟩ := hopt
    simp only [BC.step, BP.step, BC.readline, BP.readline, hopt, hget]
    cases u.peekLookupErr with
    | some e => rfl
    | none => simp only; rw [readlineLoop_twin lim _ u [] hT]

/-- `readline()` gives the same result in C and `_pyio` for every object. -/
def IOBaseReadlineTwins : Prop := ∀ u : UObj, BC.step u (.readline none) = BP.step u (.readline none)

/-- A `read()` answering `b'a'` and then `None` (a non-blocking stream with no more data):
C raises `OSError('read() should have returned a bytes object, not 'NoneType'')`, `_pyio`
returns `b'a'`. -/
theorem iobaseReadlineTwins_refuted : ¬IOBaseReadlineTwins := by
  intro h
  have := h { (default : UObj) with reads := [.bytes [97], .none] }
  revert this
  decide

/-! ## `iobase_iternext` -/

/-- `next()` (iobase.c:689-703) on every object:
* through an overriding `readline()` (called once, logged): its exception propagates,
  non-empty `bytes` is returned, `b''` ends the iteration, and `None` or an int raise
  `TypeError("object of type ... has no len()")` from `PyObject_Size`; `_pyio`'s `__next__`
  (_pyio.py:559-563) gives the same outcome exactly when the answer is `bytes` or an
  exception;
* through the base `readline()`: its outcome, with `b''` ending the iteration, which is
  `_pyio`'s outcome whenever `readline()`'s is (`IOBaseReadlineC`). -/
def IOBaseIternextC : Prop := ∀ u : UObj,
  (∀ r rs, u.readlineOv = some (r :: rs) →
    let u' := { u with log := u.log ++ [Call.readline], readlineOv := some rs }
    BC.step u .next = (u', match r with
      | .raise c m => .error (excOf c m)
      | .bytes b => if b = [] then .error .stopIteration else .ok (.bytes b)
      | .none => .error (.typeError "object of type 'NoneType' has no len()")
      | .int _ => .error (.typeError "object of type 'int' has no len()")) ∧
    (BC.step u .next = BP.step u .next ↔ ((∃ b, r = .bytes b) ∨ ∃ c m, r = .raise c m))) ∧
  (u.readlineOv = some [] →
    BC.step u .next = ({ u with log := u.log ++ [Call.readline] }, .error .stopIteration) ∧
    BP.step u .next = BC.step u .next) ∧
  (u.readlineOv = none →
    BC.step u .next = (match BC.step u (.readline none) with
      | (u', .error e) => (u', .error e)
      | (u', .ok v) => if v.bytesOf = [] then (u', .error .stopIteration) else (u', .ok v)) ∧
    (TypedRL u → BC.step u .next = BP.step u .next))

theorem iobaseIternextC_proven : IOBaseIternextC := by
  intro u
  refine ⟨?_, ?_, ?_⟩
  · intro r rs hr
    simp only [BC.step, BP.step, BC.next, BP.next, hr, UObj.callReadline]
    refine ⟨?_, ?_⟩
    · cases r with
      | bytes b => by_cases hb : b = [] <;> simp [BC.sizeCheck, hb]
      | _ => rfl
    · cases r with
      | bytes b => simp [BC.sizeCheck, BP.truthCheck]
      | raise c m => simp [BC.sizeCheck, BP.truthCheck]
      | none => simp [BC.sizeCheck, BP.truthCheck]
      | int k =>
        by_cases hk : k = 0 <;> simp [BC.sizeCheck, BP.truthCheck, hk]
  · intro hr
    simp [BC.step, BP.step, BC.next, BP.next, hr, UObj.callReadline, BC.sizeCheck, BP.truthCheck]
  · intro hr
    refine ⟨?_, ?_⟩
    · simp only [BC.step, BC.next, hr]; rfl
    · intro hT
      have e := (iobaseReadlineC_proven u).2.2.2.2 hT none (Or.inl rfl)
      simp only [BC.step, BP.step] at e
      simp only [BC.step, BP.step, BC.next, BP.next, hr, e]

/-- `next()` gives the same outcome in C and `_pyio` for every object. -/
def IOBaseIternextTwins : Prop := ∀ u : UObj, BC.step u .next = BP.step u .next

/-- An overriding `readline()` answering `None`: C raises `TypeError("object of type
'NoneType' has no len()")`, `_pyio` ends the iteration. -/
theorem iobaseIternextTwins_refuted : ¬IOBaseIternextTwins := by
  intro h
  have := h { (default : UObj) with readlineOv := some [.none] }
  revert this
  decide

/-! ## `_io__IOBase_writelines` -/

theorem writelinesLoop_twin (stop : Option (String × String)) :
    ∀ (ls : List (List Nat)) (u : UObj) (fuel : Nat),
      (∀ c m, Ret.raise c m ∈ u.writes → BC.trapEintr c = false) → ls.length < fuel →
      BC.writelinesLoop stop u ls fuel = BP.writelinesLoop stop u ls := by
  intro ls
  induction ls with
  | nil =>
    intro u fuel _ hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    rfl
  | cons l ls ih =>
    intro u fuel hw hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [BC.writelinesLoop, BP.writelinesLoop, UObj.callWrite]
    rcases hws : u.writes with _ | ⟨r, rs⟩
    · simp only
      exact ih _ _ (by intro c m h; simp [hws] at h) (by simp at hf; omega)
    · have hw' : ∀ c m, Ret.raise c m ∈ rs → BC.trapEintr c = false :=
        fun c m h => hw c m (by rw [hws]; exact List.mem_cons_of_mem _ h)
      cases r with
      | raise c m =>
        have := hw c m (by rw [hws]; exact List.mem_cons_self ..)
        simp [this]
      | _ => exact ih _ _ hw' (by simp at hf; omega)

/-- `_IOBase.writelines(lines)` (iobase.c:792-828) on every object and every argument:
* `_checkClosed` first (a `closed` raising `AttributeError` counts as open, any other
  exception or a true value stops it before any `write`, even when `lines` is not iterable);
* then `iter(lines)` (:800-802): when it fails (`lines` not iterable, or its `__iter__`
  raising or returning a non-iterator) its exception propagates with no `write`, as in
  `_pyio`'s `for line in lines`; otherwise, over the lines `ls` after which the iterator ends
  or raises `stop`:
* a `write()` raising `InterruptedError` is called again with the same line;
* when no `write()` raises `InterruptedError` and `closed` does not raise `AttributeError`,
  the whole outcome, state and call log are `_pyio`'s `IOBase.writelines` (_pyio.py:583-591),
  which `BaseWritelines` characterises (lines written in order up to the first raising
  `write`, whose exception propagates, else the iterator's outcome). -/
def IOBaseWritelinesC : Prop := ∀ (u : UObj) (ls : List (List Nat)) (stop : Option (String × String)),
  (∀ e, BC.checkClosed u = .error e → BC.step u (.writelines ls stop) = (u, .error e) ∧
    ∀ g, BC.step u (.writelinesBad g) = (u, .error e)) ∧
  (BC.checkClosed u = .ok () → ∀ g, BC.step u (.writelinesBad g) = (u, .error g.exc)) ∧
  (∀ t, (IterFail.notIter t).exc = .typeError s!"'{String.ofList (iterTrunc 200 t.toList)}' object is not iterable") ∧
  ((∀ m, u.readClosed ≠ .raise "AttributeError" m) → ∀ g,
    BC.step u (.writelinesBad g) = BP.step u (.writelinesBad g)) ∧
  (BC.checkClosed u = .ok () → ∀ c m ws l rest, ls = l :: rest → u.writes = .raise c m :: ws →
    BC.trapEintr c = true →
    BC.step u (.writelines ls stop) =
      BC.step { u with log := u.log ++ [Call.write l], writes := ws } (.writelines ls stop)) ∧
  ((∀ m, u.readClosed ≠ .raise "AttributeError" m) →
    (∀ c m, Ret.raise c m ∈ u.writes → BC.trapEintr c = false) →
    BC.step u (.writelines ls stop) = BP.step u (.writelines ls stop))

theorem iobaseWritelinesC_proven : IOBaseWritelinesC := by
  intro u ls stop
  have hcc : (∀ m, u.readClosed ≠ .raise "AttributeError" m) → BC.checkClosed u = BP.checkClosed u none := by
    intro ha
    unfold BC.checkClosed BP.checkClosed
    generalize hr : u.readClosed = r at ha
    cases r with
    | raise c m =>
      by_cases hca : c = "AttributeError"
      · subst hca; exact absurd rfl (ha m)
      · simp
    | _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; exact ⟨by simp [BC.step, he], fun g => by simp [BC.step, he]⟩
  · intro hc g; simp [BC.step, hc]
  · intro t; rfl
  · intro ha g
    simp only [BC.step, BP.step, ← hcc ha]
    try (cases BC.checkClosed u <;> rfl)
  · intro hc c m ws l rest hls hw he
    have hc' : BC.checkClosed { u with log := u.log ++ [Call.write l], writes := ws } = .ok () := hc
    simp only [BC.step, hc, hc', hls, hw, List.length_cons]
    rw [show rest.length + 1 + (ws.length + 1) + 1 = (rest.length + 1 + ws.length + 1) + 1 by omega]
    simp [BC.writelinesLoop, UObj.callWrite, hw, he]
  · intro ha hw
    simp only [BC.step, BP.step, ← hcc ha]
    cases BC.checkClosed u with
    | error e => rfl
    | ok _ => exact writelinesLoop_twin stop ls u _ hw (by omega)

/-! ## `_io__RawIOBase_read_impl` -/

/-- What C's `RawIOBase.read(n)` returns once `readinto` stored `d` and answered `r`, for
`0 <= n` (iobase.c:937-960): the count is checked against the original `n` (:947), then the
bytearray `b` (what `readinto` left in it, over memory that held `junk`) is resized to `k`
(:953), exposing uninitialised memory past `len(b)`. -/
def rawReadOutC (u : UObj) (n : Nat) (d : List Nat) (r : Ret) : Py Val :=
  match r with
  | .raise c m => .error (excOf c m)
  | .none => .ok .none
  | .int k =>
    if ¬InSsize k then .error (.valueError "cannot fit 'int' into an index-sized integer")
    else if k < 0 ∨ k > n then .error (.valueError s!"readinto returned {k} outside buffer size {n}")
    else if u.keepView then .error bufferError
    else .ok (.bytes (regrow (intoBuf u.intoResize (junkBytes u.junk n) n d) u.junk k.toNat))
  | .bytes _ => .error (.typeError "'bytes' object cannot be interpreted as an integer")

/-- What `_pyio`'s `RawIOBase.read(n)` returns once `readinto` stored `d` and answered `r`
(_pyio.py:621-627), as `RawReadSpec` states it: the count is checked against `len(b)` after
the call. -/
def rawReadOutP (u : UObj) (n : Nat) (d : List Nat) (r : Ret) : Py Val :=
  match r with
  | .raise c m => .error (excOf c m)
  | .none => .ok .none
  | .int k =>
    let b := intoBuf u.intoResize (List.replicate n 0) n d
    if k < 0 ∨ k > b.length then .error (.valueError s!"readinto returned {k} outside buffer size {b.length}")
    else if u.keepView then .error bufferError
    else .ok (.bytes (b.take k.toNat))
  | .bytes _ => .error (.typeError "'<' not supported between instances of 'bytes' and 'int'")

theorem junkBytes_length (junk : List Nat) (n : Nat) : (junkBytes junk n).length = n := by
  simp [junkBytes]

/-- `regrow`: `k` bytes, `buf`'s first ones, then (past `buf`) the uninitialised memory. -/
theorem regrow_spec (buf junk : List Nat) (k : Nat) :
    (regrow buf junk k).length = k ∧
    (k ≤ buf.length → regrow buf junk k = buf.take k) ∧
    (buf.length ≤ k → (regrow buf junk k).take buf.length = buf ∧
      (regrow buf junk k).drop buf.length = (junkBytes junk k).drop buf.length) := by
  unfold regrow
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_take, List.length_append, List.length_drop, junkBytes_length]; omega
  · intro hk; rw [List.take_append_of_le_length hk]
  · intro hk
    have hl : (buf ++ (junkBytes junk k).drop buf.length).length = k := by
      simp only [List.length_append, List.length_drop, junkBytes_length]; omega
    have e : (buf ++ (junkBytes junk k).drop buf.length).take k = buf ++ (junkBytes junk k).drop buf.length :=
      List.take_of_length_le (by omega)
    rw [e]
    simp

/-- `b` after `readinto`, its first `k` bytes, when `k` is at most what `readinto` stored and
at most `len(b)`: what `readinto` stored, whatever `b` held before. -/
theorem intoBuf_take (r : Option Nat) (init : List Nat) (n : Nat) (d : List Nat) (k : Nat)
    (hk : k ≤ (d.take n).length) (hr : k ≤ r.getD n) :
    (intoBuf r init n d).take k = (d.take n).take k := by
  have h1 : (d.take n ++ init.drop (d.take n).length).take k = (d.take n).take k :=
    List.take_append_of_le_length hk
  cases r with
  | none => simpa [intoBuf] using h1
  | some L =>
    simp only [Option.getD_some] at hr
    have hl : k ≤ ((d.take n ++ init.drop (d.take n).length).take L).length := by
      rw [List.length_take, List.length_append]; omega
    simp only [intoBuf]
    rw [List.take_append_of_le_length hl, List.take_take, show min k L = k by omega, h1]

theorem rawReadOut_rel (u : UObj) (n : Nat) (d : List Nat) (r : Ret) (hn : (n : Int) ≤ ssizeMax) :
    (u.intoResize = none →
      (∀ e, rawReadOutC u n d r = .error e → ∃ e', rawReadOutP u n d r = .error e' ∧ e'.className = e.className) ∧
      (∀ v, rawReadOutC u n d r = .ok v → ∃ v', rawReadOutP u n d r = .ok v')) ∧
    (∀ k, r = .int k → 0 ≤ k → k ≤ n → k ≤ u.intoResize.getD n → k ≤ (d.take n).length →
      rawReadOutC u n d r = rawReadOutP u n d r) := by
  have hlenP : (intoBuf u.intoResize (List.replicate n 0) n d).length = u.intoResize.getD n :=
    intoBuf_length _ _ _ _ (by simp)
  have hlenC : (intoBuf u.intoResize (junkBytes u.junk n) n d).length = u.intoResize.getD n :=
    intoBuf_length _ _ _ _ (junkBytes_length _ _)
  refine ⟨fun hres => ?_, fun k hk h0 hkn hkL hks => ?_⟩
  · have hP : (intoBuf u.intoResize (List.replicate n 0) n d).length = n := by rw [hlenP, hres]; rfl
    cases r with
    | raise c m => exact ⟨fun e h => ⟨e, h, rfl⟩, fun v h => by simp [rawReadOutC] at h⟩
    | none => exact ⟨fun e h => by simp [rawReadOutC] at h, fun v h => ⟨_, rfl⟩⟩
    | bytes b =>
      refine ⟨fun e h => ?_, fun v h => by simp [rawReadOutC] at h⟩
      simp only [rawReadOutC, Except.error.injEq] at h; subst h
      exact ⟨_, rfl, rfl⟩
    | int k =>
      by_cases hks : InSsize k
      · by_cases hr : k < 0 ∨ k > n
        · have hr' : k < 0 ∨ k > ((intoBuf u.intoResize (List.replicate n 0) n d).length : Int) := by
            rw [hP]; exact hr
          refine ⟨fun e h => ?_, fun v h => ?_⟩
          · simp only [rawReadOutC, hks, hr, not_true_eq_false, ↓reduceIte, Except.error.injEq] at h
            subst h
            refine ⟨.valueError s!"readinto returned {k} outside buffer size {n}", ?_, rfl⟩
            simp only [rawReadOutP]; rw [if_pos hr', hP]
          · simp [rawReadOutC, hks, hr] at h
        · have hr' : ¬(k < 0 ∨ k > ((intoBuf u.intoResize (List.replicate n 0) n d).length : Int)) := by
            rw [hP]; exact hr
          cases hkv : u.keepView
          · refine ⟨fun e h => by simp [rawReadOutC, hks, hr, hkv] at h, fun v h => ?_⟩
            refine ⟨.bytes ((intoBuf u.intoResize (List.replicate n 0) n d).take k.toNat), ?_⟩
            simp only [rawReadOutP]; rw [if_neg hr']; simp [hkv]
          · refine ⟨fun e h => ?_, fun v h => by simp [rawReadOutC, hks, hr, hkv] at h⟩
            simp only [rawReadOutC, hks, hr, hkv, not_true_eq_false, ↓reduceIte, Except.error.injEq] at h
            subst h
            refine ⟨bufferError, ?_, rfl⟩
            simp only [rawReadOutP]; rw [if_neg hr']; simp [hkv]
      · have hr : k < 0 ∨ k > n := by
          unfold InSsize at hks; simp only [ssizeMin, ssizeMax] at hks hn; omega
        have hr' : k < 0 ∨ k > ((intoBuf u.intoResize (List.replicate n 0) n d).length : Int) := by
          rw [hP]; exact hr
        refine ⟨fun e h => ?_, fun v h => by simp [rawReadOutC, hks] at h⟩
        simp only [rawReadOutC, hks, not_false_eq_true, ↓reduceIte, Except.error.injEq] at h
        subst h
        refine ⟨.valueError s!"readinto returned {k} outside buffer size {n}", ?_, rfl⟩
        simp only [rawReadOutP]; rw [if_pos hr', hP]
  · subst hk
    have hks' : InSsize k := by unfold InSsize at *; simp only [ssizeMin, ssizeMax] at hn ⊢; omega
    have hr : ¬(k < 0 ∨ k > n) := by omega
    have hr' : ¬(k < 0 ∨ k > ((intoBuf u.intoResize (List.replicate n 0) n d).length : Int)) := by
      rw [hlenP]; omega
    have hkC : k.toNat ≤ (intoBuf u.intoResize (junkBytes u.junk n) n d).length := by rw [hlenC]; omega
    simp only [rawReadOutC, rawReadOutP, hks', hr, not_true_eq_false, ↓reduceIte]
    rw [if_neg hr']
    cases u.keepView
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [(regrow_spec _ u.junk k.toNat).2.1 hkC,
        intoBuf_take _ _ _ _ _ (by omega) (by omega), intoBuf_take _ _ _ _ _ (by omega) (by omega)]
    · rfl

/-- The twin difference when `readinto` resizes `b` to `L` bytes and answers `k` (no view
kept): C checks `k` against the original size `n`, `_pyio` against `L`. With `L < k <= n`, C
returns `k` bytes whose first `L` are `b` and the rest uninitialised memory, where `_pyio`
raises `ValueError`; with `n < k <= L`, C raises `ValueError` where `_pyio` returns `b[:k]`. -/
theorem rawReadOut_resized (u : UObj) (n L : Nat) (d : List Nat) (k : Int) (hn : (n : Int) ≤ ssizeMax)
    (hL : u.intoResize = some L) (hkv : u.keepView = false) :
    ((L : Int) < k → k ≤ n →
      (∃ v, rawReadOutC u n d (.int k) = .ok (.bytes v) ∧ v.length = k.toNat ∧
        v.take L = intoBuf (some L) (junkBytes u.junk n) n d ∧
        v.drop L = (junkBytes u.junk k.toNat).drop L) ∧
      rawReadOutP u n d (.int k) = .error (.valueError s!"readinto returned {k} outside buffer size {L}")) ∧
    ((n : Int) < k → k ≤ L → InSsize k →
      rawReadOutC u n d (.int k) = .error (.valueError s!"readinto returned {k} outside buffer size {n}") ∧
      rawReadOutP u n d (.int k) = .ok (.bytes ((intoBuf (some L) (List.replicate n 0) n d).take k.toNat))) := by
  have hlenP : (intoBuf (some L) (List.replicate n 0) n d).length = L := intoBuf_length _ _ _ _ (by simp)
  have hlenC : (intoBuf (some L) (junkBytes u.junk n) n d).length = L :=
    intoBuf_length _ _ _ _ (junkBytes_length _ _)
  refine ⟨fun h1 h2 => ?_, fun h1 h2 hks => ?_⟩
  · have hks : InSsize k := by unfold InSsize; simp only [ssizeMin, ssizeMax] at hn ⊢; omega
    have hr : ¬(k < 0 ∨ k > n) := by omega
    obtain ⟨g1, -, g3⟩ := regrow_spec (intoBuf (some L) (junkBytes u.junk n) n d) u.junk k.toNat
    rw [hlenC] at g3
    obtain ⟨g3a, g3b⟩ := g3 (by omega)
    refine ⟨⟨_, by simp [rawReadOutC, hks, hr, hkv, hL], g1, g3a, g3b⟩, ?_⟩
    simp only [rawReadOutP, hL]
    rw [hlenP, if_pos (by omega)]
  · have hr : k < 0 ∨ k > n := by omega
    refine ⟨by simp [rawReadOutC, hks, hr], ?_⟩
    simp only [rawReadOutP, hL]
    rw [hlenP, if_neg (by omega)]
    simp [hkv]

/-- `_RawIOBase.read(size)` (iobase.c:923-961 with its clinic converter, clinic/iobase.c.h:401-429,
3.15.2), for every object and every argument (the class does not override `readall`):
* an omitted or negative size is `self.readall()`; `None` and a float raise
  `TypeError("'...' object cannot be interpreted as an integer")` from `_PyNumber_Index`, with
  no call (`_pyio` reads all for `None` and a negative float, and fails `__index__` with
  `AttributeError` for another float); a size outside `Py_ssize_t` raises `OverflowError`;
* the bytearray `bytearray(size)` refuses a size above `PY_SSIZE_T_MAX - 33` with
  `OverflowError` and one of `2 ** 47` bytes or more with `MemoryError`, with no call;
* otherwise `readinto(b)` is called once with `len(b) == size`, and `rawReadOutC` is the
  result: its exception, `None`, `ValueError` for a count beyond `Py_ssize_t` or outside
  `[0, size]` (the original size, whatever `readinto` did to `b`), `TypeError` for `bytes`,
  `BufferError` when `readinto` kept a view, else `b` resized to the count: its first bytes,
  then whatever memory lies past what `readinto` left in it (`junkBytes`);
* `_pyio`'s `RawIOBase.read` (_pyio.py:610-627) leaves the same state; when `readinto` did not
  resize `b` it raises an exception of the same class whenever C raises and succeeds whenever
  C succeeds; and it returns the same bytes whenever the count is at most what `readinto`
  stored and at most `len(b)` (`rawReadOut_rel`); when `readinto` resized `b`, the two checks
  disagree as `rawReadOut_resized` states. -/
def IOBaseRawReadC : Prop := ∀ (u : UObj) (n : Int),
  BC.step u (.rawRead none) = BC.step u .rawReadall ∧
  BC.step u .rawReadNone = (u, .error (.typeError "'NoneType' object cannot be interpreted as an integer")) ∧
  (∀ neg, BC.step u (.rawReadFloat neg) = (u, .error (.typeError "'float' object cannot be interpreted as an integer"))) ∧
  (¬InSsize n → BC.step u (.rawRead (some n)) =
    (u, .error (.overflowError "Python int too large to convert to C ssize_t"))) ∧
  (InSsize n → n < 0 → BC.step u (.rawRead (some n)) = BC.step u .rawReadall) ∧
  (0 ≤ n → InSsize n → ¬(n ≤ ssizeMax - 33 ∧ n < memLimit) →
    BC.step u (.rawRead (some n)) = (u, match allocBytes n with | .error e => .error e | .ok () => .ok .none)) ∧
  (0 ≤ n → n ≤ ssizeMax - 33 → n < memLimit →
    let x : List Nat × Ret × List (List Nat × Ret) := match u.intos with
      | [] => ([], .int 0, [])
      | (d, r) :: t => (d, r, t)
    let u' := { u with log := u.log ++ [Call.readinto n], intos := x.2.2 }
    BC.step u (.rawRead (some n)) = (u', rawReadOutC u n.toNat x.1 x.2.1) ∧
    BP.step u (.rawRead (some n)) = (u', rawReadOutP u n.toNat x.1 x.2.1)) ∧
  (∀ (m : Nat) (d : List Nat) (r : Ret), (m : Int) ≤ ssizeMax →
    (u.intoResize = none →
      (∀ e, rawReadOutC u m d r = .error e → ∃ e', rawReadOutP u m d r = .error e' ∧ e'.className = e.className) ∧
      (∀ v, rawReadOutC u m d r = .ok v → ∃ v', rawReadOutP u m d r = .ok v')) ∧
    (∀ k, r = .int k → 0 ≤ k → k ≤ m → k ≤ u.intoResize.getD m → k ≤ (d.take m).length →
      rawReadOutC u m d r = rawReadOutP u m d r)) ∧
  (∀ (m L : Nat) (d : List Nat) (k : Int), (m : Int) ≤ ssizeMax →
    u.intoResize = some L → u.keepView = false →
    ((L : Int) < k → k ≤ m →
      (∃ v, rawReadOutC u m d (.int k) = .ok (.bytes v) ∧ v.length = k.toNat ∧
        v.take L = intoBuf (some L) (junkBytes u.junk m) m d ∧
        v.drop L = (junkBytes u.junk k.toNat).drop L) ∧
      rawReadOutP u m d (.int k) = .error (.valueError s!"readinto returned {k} outside buffer size {L}")) ∧
    ((m : Int) < k → k ≤ L → InSsize k →
      rawReadOutC u m d (.int k) = .error (.valueError s!"readinto returned {k} outside buffer size {m}") ∧
      rawReadOutP u m d (.int k) = .ok (.bytes ((intoBuf (some L) (List.replicate m 0) m d).take k.toNat))))

theorem iobaseRawReadC_proven : IOBaseRawReadC := by
  intro u n
  refine ⟨rfl, rfl, fun _ => rfl, ?_, ?_, ?_, ?_,
    fun m d r hm => rawReadOut_rel u m d r hm,
    fun m L d k hm hL hkv => rawReadOut_resized u m L d k hm hL hkv⟩
  · intro hn; simp [BC.step, hn]
  · intro hs hn; simp [BC.step, hs, hn]
  · intro h0 hs hbad
    have hn0 : ¬ n < 0 := by omega
    simp only [BC.step, Option.getD_some, hs, not_true_eq_false, decide_false, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, hn0]
    have : ∃ e, allocBytes n = .error e := by
      unfold allocBytes
      by_cases h1 : n > ssizeMax - 33
      · exact ⟨_, if_pos h1⟩
      · have h2 : n ≥ memLimit := by omega
        exact ⟨_, by rw [if_neg h1, if_pos h2]⟩
    obtain ⟨e, he⟩ := this
    simp [he]
  · intro h0 hs hm
    have hsz : InSsize n := by unfold InSsize ssizeMin; constructor <;> omega
    have hn0 : ¬ n < 0 := by omega
    have ha : allocBytes n = .ok () := by
      unfold allocBytes; simp only [show ¬ n > ssizeMax - 33 by omega, show ¬ n ≥ (memLimit : Int) by omega, ↓reduceIte]
    have hmx : max n 0 = n := by omega
    have hn : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg h0
    have hP := (rawReadSpec_proven u n).2.2.2.2.2.2.2.2 h0 hm
    dsimp only at hP ⊢
    have hC : BC.step u (.rawRead (some n)) = BC.rawReadN u n.toNat := by
      simp [BC.step, hsz, hn0, ha]
    rw [hC]
    rcases hi : u.intos with _ | ⟨⟨d, r⟩, t⟩
    · simp only [hi] at hP ⊢
      refine ⟨?_, ?_⟩
      · have hk0 : InSsize (0 : Int) := by unfold InSsize ssizeMin ssizeMax; omega
        simp only [BC.rawReadN, UObj.callInto, hi, rawReadOutC]
        cases hkv : u.keepView <;> simp [hk0, hkv, hmx, hn0, hn]
      · rw [hP]; simp [rawReadOutP, hn]
    · simp only [hi] at hP ⊢
      refine ⟨?_, ?_⟩
      · simp only [BC.rawReadN, UObj.callInto, hi, rawReadOutC]
        cases r with
        | int k =>
          by_cases hks : InSsize k <;> by_cases hr : k < 0 ∨ k > n <;> cases hkv : u.keepView <;>
            simp [hks, hr, hkv, hmx, hn]
        | _ => simp [hmx]
      · rw [hP]; cases r <;> simp [rawReadOutP, hn]

/-- `RawIOBase.read(size)` gives the same outcome in C and `_pyio` for every object and size. -/
def IOBaseRawReadTwins : Prop := ∀ (u : UObj) (n : Option Int), BC.step u (.rawRead n) = BP.step u (.rawRead n)

/-- `readinto` stores `b'abcd'` into the 4-byte buffer, shrinks it with `del b[1:]` and answers
3: C checks 3 against the original 4 and regrows the bytearray, returning `b'a'` and two bytes
past the shrunk buffer, whatever its memory holds (the shrink's NUL and stale bytes `readinto`
wrote on CPython's allocator; zeros in this model's memory); `_pyio` raises `ValueError('readinto
returned 3 outside buffer size 1')`. -/
theorem iobaseRawReadTwins_refuted : ¬IOBaseRawReadTwins := by
  intro h
  have := h { (default : UObj) with rawRead := true, intos := [([97, 98, 99, 100], .int 3)], intoResize := some 1 }
    (some 4)
  revert this
  decide

/-- `RawIOBase.read(None)` gives the same outcome in C and `_pyio` for every object. -/
def IOBaseRawReadNoneTwins : Prop := ∀ u : UObj, BC.step u .rawReadNone = BP.step u .rawReadNone

/-- C raises `TypeError("'NoneType' object cannot be interpreted as an integer")`; `_pyio`
calls `readall()` (here `b''` from an exhausted script). -/
theorem iobaseRawReadNoneTwins_refuted : ¬IOBaseRawReadNoneTwins := by
  intro h
  have := h (default : UObj)
  revert this
  decide

/-! ## `_io__RawIOBase_readall_impl` -/

/-- A `read()` answer both `readall`s handle alike: `bytes`, `None`, or an exception that is
not `InterruptedError`. -/
def OkAnsRA (r : Ret) : Prop := r = .none ∨ OkAns r

theorem readallLoop_twin : ∀ (fuel : Nat) (u : UObj) (acc : List Nat) (any : Bool),
    u.rawRead = false → (∀ r ∈ u.reads, OkAnsRA r) → (any = true ↔ acc ≠ []) →
    BC.readallLoop u acc any fuel = BP.readallLoop u acc fuel := by
  intro fuel
  induction fuel with
  | zero => intro u acc any _ _ _; rfl
  | succ f ih =>
    intro u acc any hraw hr hany
    simp only [BC.readallLoop, BP.readallLoop, BC.readCall, BP.readCall, hraw, Bool.false_eq_true,
      ↓reduceIte, UObj.callRead]
    rcases hrs : u.reads with _ | ⟨r, rs⟩
    · simp
    · have hr' : ∀ x ∈ rs, OkAnsRA x := fun x hx => hr x (by rw [hrs]; exact List.mem_cons_of_mem _ hx)
      have hok := hr r (by rw [hrs]; exact List.mem_cons_self ..)
      rcases hok with rfl | ⟨b, rfl⟩ | ⟨c, m, rfl, hc⟩
      · simp only
        cases any <;> simp_all
      · simp only
        by_cases hb : b = []
        · simp [hb]
        · simp only [hb, ↓reduceIte]
          exact ih _ _ _ (by first | rfl | exact hraw) hr' (by simp [hb])
      · simp [hc]

/-- `_RawIOBase.readall()` (iobase.c:971-1020, 3.15.2) on every object:
* `read(DEFAULT_BUFFER_SIZE)` raising `InterruptedError` is called again;
* a first answer `None` is returned; an int raises `TypeError('read() should return bytes')`;
* when every answer is `bytes`, `None` or another exception (and `read` is overridden), the
  whole outcome, state and log are `_pyio`'s `RawIOBase.readall` (_pyio.py:629-638), which
  `RawReadallSpec` characterises (the chunks joined up to the first `b''`/`None`, or the first
  exception). -/
def IOBaseReadallC : Prop := ∀ u : UObj,
  (u.rawRead = false →
    (∀ c m rs, u.reads = .raise c m :: rs → BC.trapEintr c = true →
      BC.step u .rawReadall = BC.step { u with log := u.log ++ [Call.read bufSize], reads := rs } .rawReadall) ∧
    (∀ rs, u.reads = .none :: rs →
      BC.step u .rawReadall = ({ u with log := u.log ++ [Call.read bufSize], reads := rs }, .ok .none)) ∧
    (∀ k rs, u.reads = .int k :: rs →
      BC.step u .rawReadall = ({ u with log := u.log ++ [Call.read bufSize], reads := rs },
        .error (.typeError "read() should return bytes"))) ∧
    ((∀ r ∈ u.reads, OkAnsRA r) → BC.step u .rawReadall = BP.step u .rawReadall))

theorem iobaseReadallC_proven : IOBaseReadallC := by
  intro u hraw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c m rs hr he
    simp only [BC.step, hr, List.length_cons]
    rw [show u.intos.length + (rs.length + 1) + 2 = (u.intos.length + rs.length + 2) + 1 by omega]
    simp [BC.readallLoop, BC.readCall, hraw, UObj.callRead, hr, he]
  · intro rs hr
    simp only [BC.step, hr, List.length_cons]
    rw [show u.intos.length + (rs.length + 1) + 2 = (u.intos.length + rs.length + 1) + 1 + 1 by omega]
    simp [BC.readallLoop, BC.readCall, hraw, UObj.callRead, hr]
  · intro k rs hr
    simp only [BC.step, hr, List.length_cons]
    rw [show u.intos.length + (rs.length + 1) + 2 = (u.intos.length + rs.length + 1) + 1 + 1 by omega]
    simp [BC.readallLoop, BC.readCall, hraw, UObj.callRead, hr]
  · intro hr
    simp only [BC.step, BP.step]
    exact readallLoop_twin _ u [] false hraw hr (by simp)

/-- `readall()` gives the same outcome in C and `_pyio` for every object. -/
def IOBaseReadallTwins : Prop := ∀ u : UObj, BC.step u .rawReadall = BP.step u .rawReadall

/-- A `read()` answering `0`: C raises `TypeError('read() should return bytes')`, `_pyio`
returns `0` (it only tests truth). -/
theorem iobaseReadallTwins_refuted : ¬IOBaseReadallTwins := by
  intro h
  have := h { (default : UObj) with reads := [.int 0] }
  revert this
  decide

/-! ## `rawiobase_readinto`, `rawiobase_write` -/

/-- `_RawIOBase.readinto(*args)` and `.write(*args)` (iobase.c:1022-1034, `METH_VARARGS` at
:1039-1040) raise a bare `NotImplementedError()` on every object, for any number of
arguments, calling nothing and changing nothing; `_pyio`'s `RawIOBase.readinto(b)`/`write(b)`
(_pyio.py:640-654) bind exactly one argument (`TypeError` otherwise) and then raise
`UnsupportedOperation('<class>.readinto() not supported')`, so the twins never agree. -/
def IOBaseRawStubsC : Prop := ∀ (u : UObj) (w : Bool) (k : Nat),
  BC.step u (.rawStub w k) = (u, .error (.named "NotImplementedError" "")) ∧
  BC.step u (.rawStub w k) = BC.step u (if w then .rawWrite else .rawReadinto) ∧
  BP.step u (.rawStub w 1) = (u, .error (pyUnsupported u.name (if w then "write" else "readinto"))) ∧
  BP.step u (.rawStub w 0) = (u, .error (.typeError
    s!"RawIOBase.{if w then "write" else "readinto"}() missing 1 required positional argument: 'b'")) ∧
  (2 ≤ k → BP.step u (.rawStub w k) = (u, .error (.typeError
    s!"RawIOBase.{if w then "write" else "readinto"}() takes 2 positional arguments but {k + 1} were given"))) ∧
  (BC.step u (.rawStub w k)).2 ≠ (BP.step u (.rawStub w k)).2

theorem iobaseRawStubsC_proven : IOBaseRawStubsC := by
  intro u w k
  refine ⟨rfl, by cases w <;> rfl, by cases w <;> rfl, rfl, ?_, ?_⟩
  · intro hk
    simp [BP.step, show k ≠ 1 by omega, show k ≠ 0 by omega]
  · by_cases h1 : k = 1
    · subst h1; cases w <;> simp [BC.step, BP.step, BP.unsupported, pyUnsupported, unsupportedOp]
    · by_cases h0 : k = 0 <;> simp [BC.step, BP.step, h1, h0]

/-- `RawIOBase.readinto(b)` and `write(b)` raise the same exception in C and `_pyio`. -/
def IOBaseRawStubsTwins : Prop := ∀ (u : UObj) (w : Bool), BC.step u (.rawStub w 1) = BP.step u (.rawStub w 1)

/-- C raises `NotImplementedError()`, `_pyio` `UnsupportedOperation('S.readinto() not supported')`. -/
theorem iobaseRawStubsTwins_refuted : ¬IOBaseRawStubsTwins := by
  intro h
  have := h (default : UObj) false
  revert this
  decide

end PyLean.PyIO
