import PyLean.PyIO.BufCRows
import PyLean.PyIO.BufLock

/-!
Whole-body statements for the attribute forwarders and small methods of
`Modules/_io/bufferedio.c` (3.15.2) over the C model `BC2`: the `name` and `mode` getters,
`fileno()`, `isatty()`, `buffered_repr`, `__sizeof__` and `_dealloc_warn`, with the
`_pyio` twins of the forwarders (`Lib/_pyio.py:845-875`).

The raw stream is the harness raw of `PyIO/BufRaw.lean`. Its `name`, `mode`, `fileno()`,
`isatty()` and `_dealloc_warn` answer from scripts (`AStep`): any harness object, an
exception of any class (with its MRO), or an object whose `__repr__` re-enters
`repr(buffered)`; a statement over the script is a statement over every answer.
-/

namespace PyLean.PyIO

open PyLean

set_option linter.unusedSimpArgs false

/-- The logged call of scripted attribute `k` (0 `name`, 1 `mode`, 2 `fileno`). -/
def attrCall (k : Nat) : RCall := if k = 0 then .name else if k = 1 then .mode else .fileno

/-- What reading the scripted attribute `k` of an attached raw `r` with no hooks does: a spent
script is the lookup failure `d`, with no call; otherwise one logged call, answered by the
script's next step as it is (an object, or the step's exception with its MRO recorded). -/
def attrOutR (r : Raw) (k : Nat) (d : PyExc) : Raw × Py AStep :=
  match r.attrS k with
  | [] => (r, .error d)
  | a :: t => ((r.enter (attrCall k)).1.setAttrS k t).astep a

/-- `attrOutR` on the raw of a buffered object. -/
def attrOut (s : BufS) (k : Nat) (d : PyExc) : BufS × Py AStep :=
  ({ s with raw := (attrOutR s.raw k d).1 }, (attrOutR s.raw k d).2)

namespace BC2

theorem enter_attrS (r : Raw) (c : RCall) (k : Nat) : (r.enter c).1.attrS k = r.attrS k := by
  simp only [Raw.enter, Raw.attrS]

theorem rawAttr_nohook (k : Nat) (d : PyExc) (R : CH) (s : BufS) (hd : s.rawNull = false)
    (hh : s.raw.hooks = []) : rawAttr k d R s = attrOut s k d := by
  cases s
  simp only at hd hh
  subst hd
  unfold rawAttr attrOut attrOutR
  rw [bind_of_ok (get_apply R _)]
  simp only [Bool.false_eq_true, ite_false]
  cases hs : Raw.attrS _ k with
  | nil =>
    simp only [List.isEmpty_nil, ite_true]
    exact bind_err rfl
  | cons a t =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    show (callback (attrCall k) >>= _) R _ = _
    rw [bind_of_ok (callback_nohook _ R _ hh), bind_of_ok (get_apply R _)]
    simp only [enter_attrS, hs]
    rfl

theorem checkInit_ok (R : CH) (s : BufS) (hk : s.ok = true) : checkInit R s = (s, .ok ()) := by
  simp [checkInit, bind_def, get_apply, hk, pure_apply]

theorem checkInit_err (R : CH) (s : BufS) (hk : s.ok = false) :
    checkInit R s = (s, .error (initErr s)) := by
  simp [checkInit, bind_def, get_apply, hk, thr]

end BC2

/-! ## `name`, `mode`, `fileno()`, `isatty()` -/

/-- `_io__Buffered_name_get_impl` (bufferedio.c:681-686), `_io__Buffered_mode_get_impl`
(:695-700), `_io__Buffered_fileno_impl` (:710-715) and `_io__Buffered_isatty_impl` (:723-728),
for every state:

1. before `__init__` succeeded, or after `detach`, each raises the `CHECK_INITIALIZED`
   `ValueError` (:684, :698, :713, :726) with no call and no change;
2. otherwise, with an attached raw that has no hooks, each makes one access on the raw with
   no closed check and no lock, and returns what it answered as it is, or its exception:
   `name`/`mode` read the attribute (`PyObject_GetAttr`, :685, :699): a raw without it is
   `AttributeError("'Raw' object has no attribute 'name'")` with no call; `fileno()` calls
   `raw.fileno()` (:714), `RawIOBase.fileno`'s `UnsupportedOperation('fileno')` when the raw
   has none of its own; `isatty()` calls `raw.isatty()` (:727) and returns its object (an int,
   a str, `None`: not converted to `bool`).

Wrong functions that fail: an `isatty` returning `bool(raw.isatty())` (2, an `obj (.int 5)`
answer must come back as 5); a getter that skips `CHECK_INITIALIZED` (1); one that checks
`closed` first (2: the log holds only the one access); one that swallows the raw's exception
(2, a `raise` step); one that reads `mode` for `name` (2, the scripts are separate). -/
def ForwardAttrCSpec : Prop :=
  (∀ (R : CH) (s : BufS), s.ok = false →
    BC2.stepOp .name R s = (s, .error (BC2.initErr s)) ∧
    BC2.stepOp .mode R s = (s, .error (BC2.initErr s)) ∧
    BC2.stepOp .fileno R s = (s, .error (BC2.initErr s)) ∧
    BC2.stepOp .isatty R s = (s, .error (BC2.initErr s))) ∧
  (∀ (R : CH) (s : BufS), s.ok = true → s.rawNull = false → s.raw.hooks = [] →
    BC2.stepOp .name R s =
      ((attrOut s 0 (BC2.rawNoAttr "name")).1, (attrOut s 0 (BC2.rawNoAttr "name")).2.map BC2.astepVal) ∧
    BC2.stepOp .mode R s =
      ((attrOut s 1 (BC2.rawNoAttr "mode")).1, (attrOut s 1 (BC2.rawNoAttr "mode")).2.map BC2.astepVal) ∧
    BC2.stepOp .fileno R s =
      ((attrOut s 2 (unsupportedOp "fileno")).1, (attrOut s 2 (unsupportedOp "fileno")).2.map BC2.astepVal) ∧
    BC2.stepOp .isatty R s =
      (let r := (s.raw.enter .isatty).1.isattyObj; ({ s with raw := r.1 }, r.2.map BC2.astepVal)))

theorem forwardAttrCSpec_proven : ForwardAttrCSpec := by
  constructor
  · intro R s hk
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [BC2.stepOp, BC2.nameGet, BC2.modeGet, BC2.filenoC, BC2.isattyC, BC2.checkInit,
        BC2.bind_def, BC2.get, BC2.thr, hk]
  · intro R s hk hd hh
    have hci := BC2.checkInit_ok R s hk
    have hra := fun k d => BC2.rawAttr_nohook k d R s hd hh
    have hon := BC2.onRaw_nohook .isatty Raw.isattyObj R s hd hh
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [BC2.stepOp, BC2.nameGet, BC2.bind_def, BC2.get_apply, hci, hra]
      rcases attrOut s 0 (BC2.rawNoAttr "name") with ⟨s1, e | a⟩ <;> rfl
    · simp only [BC2.stepOp, BC2.modeGet, BC2.bind_def, BC2.get_apply, hci, hra]
      rcases attrOut s 1 (BC2.rawNoAttr "mode") with ⟨s1, e | a⟩ <;> rfl
    · simp only [BC2.stepOp, BC2.filenoC, BC2.bind_def, BC2.get_apply, hci, hra]
      rcases attrOut s 2 (unsupportedOp "fileno") with ⟨s1, e | a⟩ <;> rfl
    · simp only [BC2.stepOp, BC2.isattyC, BC2.bind_def, BC2.get_apply, hci, hon]
      rcases (s.raw.enter .isatty).1.isattyObj with ⟨r, e | a⟩ <;> rfl

namespace BP2

theorem bind_ok' {α β : Type} {m : PM α} {f : α → PM β} {R : PH} {s s1 : BufP} {a : α}
    (h : m R s = (s1, .ok a)) : (m >>= f) R s = f a R s1 := by
  show (match m R s with
    | (s', Except.ok a) => f a R s' | (s', Except.error e) => (s', Except.error e)) = _
  rw [h]

theorem bind_err' {α β : Type} {m : PM α} {f : α → PM β} {R : PH} {s s1 : BufP} {e : PyExc}
    (h : m R s = (s1, .error e)) : (m >>= f) R s = (s1, .error e) := by
  show (match m R s with
    | (s', Except.ok a) => f a R s' | (s', Except.error e) => (s', Except.error e)) = _
  rw [h]

theorem callback_nohook (c : RCall) (R : PH) (p : BufP) (hh : p.raw.hooks = []) :
    callback c R p = ({ p with raw := (p.raw.enter c).1 }, .ok ()) := by
  unfold callback Raw.enter; simp [hh]

theorem rawAttr_nohook (k : Nat) (attr : String) (d : PyExc) (R : PH) (p : BufP)
    (hd : p.detached = false) (hh : p.raw.hooks = []) :
    rawAttr k attr d R p = ({ p with raw := (attrOutR p.raw k d).1 }, (attrOutR p.raw k d).2) := by
  cases p
  simp only at hd hh
  subst hd
  unfold rawAttr attrOutR
  rw [bind_ok' rfl]
  simp only [Bool.false_eq_true, ite_false]
  cases hs : Raw.attrS _ k with
  | nil =>
    simp only [List.isEmpty_nil, ite_true]
    exact bind_err' rfl
  | cons a t =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    show (callback (attrCall k) >>= _) R _ = _
    rw [bind_ok' (callback_nohook _ R _ hh), bind_ok' rfl]
    simp only [BC2.enter_attrS, hs]
    rfl

theorem onRaw_nohook {α : Type} (attr : String) (c : RCall) (f : Raw → Raw × α) (R : PH) (p : BufP)
    (hd : p.detached = false) (hh : p.raw.hooks = []) :
    onRaw attr c f R p = ({ p with raw := (f (p.raw.enter c).1).1 }, .ok (f (p.raw.enter c).1).2) := by
  cases p
  simp only at hd hh
  subst hd
  unfold onRaw
  rw [bind_ok' rfl]
  simp only [Bool.false_eq_true, ite_false]
  rw [bind_ok' (callback_nohook _ R _ hh), bind_ok' rfl]
  rfl

end BP2

/-- The forwarders against `_pyio`'s `_BufferedIOMixin` (`name`/`mode` properties,
`fileno()`, `isatty()`, Lib/_pyio.py:845-875), narrowed: for an initialized C object and an
attached `_pyio` object over the same raw stream with no hooks, `name`, `mode` and
`isatty()` give the same answer (object or exception) and leave the raw the same, and so does
`fileno()` while the raw has a `fileno` of its own (a spent script runs the raw base class's
`fileno`, `io.RawIOBase`'s `UnsupportedOperation('fileno')` or `_pyio.RawIOBase`'s
`UnsupportedOperation('Raw.fileno() not supported')`, which differ as the raws' classes do).

The rest of the broad twin is outside the narrowing on purpose: before `__init__` or after
`detach` C raises the `CHECK_INITIALIZED` `ValueError` where `_pyio` raises
`AttributeError("'NoneType' object has no attribute 'name'")` from `self.raw` being `None`
(Lib/_pyio.py:836-847), the long-standing difference of every forwarder (as for `closed`). -/
def ForwardAttrTwins : Prop :=
  ∀ (R : CH) (R' : PH) (s : BufS) (p : BufP), s.ok = true → s.rawNull = false → s.raw.hooks = [] →
    p.detached = false → p.raw = s.raw →
    ((BC2.stepOp .name R s).2 = (BP2.stepOp .name R' p).2 ∧
      (BC2.stepOp .name R s).1.raw = (BP2.stepOp .name R' p).1.raw) ∧
    ((BC2.stepOp .mode R s).2 = (BP2.stepOp .mode R' p).2 ∧
      (BC2.stepOp .mode R s).1.raw = (BP2.stepOp .mode R' p).1.raw) ∧
    ((BC2.stepOp .isatty R s).2 = (BP2.stepOp .isatty R' p).2 ∧
      (BC2.stepOp .isatty R s).1.raw = (BP2.stepOp .isatty R' p).1.raw) ∧
    (s.raw.filenoS ≠ [] → (BC2.stepOp .fileno R s).2 = (BP2.stepOp .fileno R' p).2 ∧
      (BC2.stepOp .fileno R s).1.raw = (BP2.stepOp .fileno R' p).1.raw)

theorem noRawAttr_eq (a : String) : noRawAttr a = BC2.rawNoAttr a := rfl

theorem forwardAttrTwins_proven : ForwardAttrTwins := by
  intro R R' s p hk hd hh hpd hr
  obtain ⟨hn, hm, hf, hi⟩ := forwardAttrCSpec_proven.2 R s hk hd hh
  have hh' : p.raw.hooks = [] := hr ▸ hh
  have hra := fun k a d => BP2.rawAttr_nohook k a d R' p hpd hh'
  have hon := BP2.onRaw_nohook "isatty" .isatty Raw.isattyObj R' p hpd hh'
  rw [hn, hm, hf, hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [BP2.stepOp, BP2.bind_def, BP2.get, hra, attrOut, hr, noRawAttr_eq]
    generalize attrOutR s.raw 0 (BC2.rawNoAttr "name") = o
    rcases o with ⟨r, e | a⟩ <;> exact ⟨rfl, rfl⟩
  · simp only [BP2.stepOp, BP2.bind_def, BP2.get, hra, attrOut, hr, noRawAttr_eq]
    generalize attrOutR s.raw 1 (BC2.rawNoAttr "mode") = o
    rcases o with ⟨r, e | a⟩ <;> exact ⟨rfl, rfl⟩
  · simp only [BP2.stepOp, BP2.bind_def, BP2.get, hon, hr]
    generalize (s.raw.enter .isatty).1.isattyObj = o
    rcases o with ⟨r, e | a⟩ <;> exact ⟨rfl, rfl⟩
  · intro hne
    rcases hs : s.raw.filenoS with _ | ⟨a, t⟩
    · exact absurd hs hne
    · have h2 : s.raw.attrS 2 = a :: t := by simp [Raw.attrS, hs]
      simp only [BP2.stepOp, BP2.bind_def, BP2.get, hra, attrOut, hr, attrOutR, h2]
      generalize ((s.raw.enter (attrCall 2)).1.setAttrS 2 t).astep a = o
      rcases o with ⟨r, e | b⟩ <;> exact ⟨rfl, rfl⟩

/-! ## `buffered_repr` -/

namespace BC2

theorem attempt_nocrash {α : Type} (m : BM α) (R : CH) (s s1 : BufS) (r : Py α)
    (h : m R s = (s1, r)) (hc : s1.crashed = false) : attempt m R s = (s1, .ok r) := by
  simp [attempt, h, hc]

theorem nameGet_nohook (R : CH) (s : BufS) (hk : s.ok = true) (hd : s.rawNull = false)
    (hh : s.raw.hooks = []) : nameGet R s = attrOut s 0 (rawNoAttr "name") := by
  unfold nameGet
  rw [bind_of_ok (checkInit_ok R s hk), rawAttr_nohook _ _ R s hd hh]

theorem nameGet_uninit (R : CH) (s : BufS) (hk : s.ok = false) :
    nameGet R s = (s, .error (initErr s)) := by
  unfold nameGet
  rw [bind_err (checkInit_err R s hk)]

end BC2

theorem astep_hooks (r : Raw) (a : AStep) : (r.astep a).1.hooks = r.hooks := by
  cases a <;> rfl

theorem attrOutR_hooks (r : Raw) (k : Nat) (d : PyExc) : (attrOutR r k d).1.hooks = r.hooks := by
  unfold attrOutR
  split
  · rfl
  · rw [astep_hooks]
    unfold Raw.setAttrS Raw.enter
    split <;> (try split) <;> rfl

namespace BC2

/-- `<_io.Cls>` and `<_io.Cls name=t>`. -/
def reprPlain (s : BufS) : List Nat := nats "<" ++ nats s!"_io.{className s}" ++ nats ">"
def reprNamed (s : BufS) (t : List Nat) : List Nat :=
  nats "<" ++ nats s!"_io.{className s}" ++ nats " name=" ++ t ++ nats ">"
def reentrantRepr (s : BufS) : PyExc :=
  .named "RuntimeError" s!"reentrant call inside _io.{className s}.__repr__"

/-- One `buffered_repr` body over a raw with no hooks: the name read is `attrOut`. -/
def reprBodyOut (s : BufS) (inRepr : Bool) (k : BufS → AStep → BufS × Py (List Nat)) :
    BufS × Py (List Nat) :=
  match attrOut s 0 (rawNoAttr "name") with
  | (s1, .error e) =>
    if excIs s1 e "AttributeError" then (s1, .ok (reprPlain s))
    else if excIs s1 e "ValueError" then (s1, .ok (reprPlain s))
    else (s1, .error e)
  | (s1, .ok a) =>
    if inRepr then (s1, .error (reentrantRepr s))
    else match k s1 a with
      | (s2, .ok t) => (s2, .ok (reprNamed s t))
      | (s2, .error e) => (s2, .error e)

theorem attrOut_fst (s : BufS) (k : Nat) (d : PyExc) :
    (attrOut s k d).1 = { s with raw := (attrOutR s.raw k d).1 } := rfl

theorem reprBody_nohook (b : Bool) (fmt : AStep → BM (List Nat)) (R : CH) (s : BufS)
    (hk : s.ok = true) (hd : s.rawNull = false) (hh : s.raw.hooks = []) (hc : s.crashed = false) :
    reprBody b fmt R s = reprBodyOut s b (fun s1 a => fmt a R s1) := by
  unfold reprBody reprBodyOut
  rcases hA : attrOut s 0 (rawNoAttr "name") with ⟨s1, r1⟩
  have hs1 : s1 = { s with raw := (attrOutR s.raw 0 (rawNoAttr "name")).1 } := by
    rw [← attrOut_fst, hA]
  have hc1 : s1.crashed = false := by rw [hs1]; exact hc
  have hn : nameGet R s = (s1, r1) := (nameGet_nohook R s hk hd hh).trans hA
  rw [bind_of_ok (attempt_nocrash _ R s s1 _ hn hc1), bind_of_ok (get_apply R s1)]
  have hcls : className s1 = className s := by rw [hs1]; rfl
  rcases r1 with e | a
  · dsimp only
    cases h1 : excIs s1 e "AttributeError" <;> cases h2 : excIs s1 e "ValueError" <;>
      simp [h1, h2, bind_def, pure_apply, thr, hcls, reprPlain]
  · dsimp only
    rw [bind_of_ok (pure_apply _ R s1)]
    cases b
    · simp only [Bool.false_eq_true, ite_false, hcls, bind_def, pure_apply, reprNamed]
      rcases fmt a R s1 with ⟨s2, e | t⟩ <;> rfl
    · simp [thr, hcls, reentrantRepr]

end BC2

/-- `repr()` of a C buffered object whose raw has no hooks (`buffered_repr`, bufferedio.c:1541-1572):
the `name` getter reads the raw's `name` once (`attrOut`); an exception that is an instance of
`AttributeError` (no name, :1546) or of `ValueError` (cleared, :1547-1551) gives `<_io.Cls>`,
any other propagates; a name object gives `<_io.Cls name={repr(name)}>`; a name whose `__repr__`
returns `repr(self)` runs `buffered_repr` again inside the first (`reprBodyOut s1 true`): it
reads `name` again, and if that finds a name `Py_ReprEnter` refuses it with
`RuntimeError('reentrant call inside _io.Cls.__repr__')` (:1564-1567), which propagates out of
the outer `%R`; if it finds none the inner repr is `<_io.Cls>`. -/
def reprOut (s : BufS) : BufS × Py (List Nat) :=
  BC2.reprBodyOut s false (fun s1 a => match a with
    | .obj x => (s1, .ok (BC2.reprAtom x))
    | .reprSelf => BC2.reprBodyOut s1 true (fun s2 _ => (s2, .ok []))
    | .raise _ _ _ => (s1, .ok []))

/-- `buffered_repr` (bufferedio.c:1541-1572), for every state of a live process:

1. before `__init__` succeeded or after `detach`, the getter's `CHECK_INITIALIZED`
   `ValueError` is cleared (:1547-1551) and the result is `<_io.Cls>`, with no call;
2. with an attached raw that has no hooks, exactly `reprOut`: one read of `raw.name` (two when
   the name's `__repr__` re-enters), `AttributeError` and `ValueError` instances (by the MRO of
   their class: `MyAttributeError`, `UnsupportedOperation` count) cleared, any other exception
   propagated, the name's `repr` embedded, and the re-entrant `repr` refused by `Py_ReprEnter`.

`_pyio`'s `__repr__` (Lib/_pyio.py:851-859) differs on purpose in two places: it lets a
`ValueError` from `name` propagate (only `AttributeError` is caught) and it has no
`Py_ReprEnter` guard, so a name whose `__repr__` re-enters is formatted again
(`BP2.reprP`; both compared by the difftest).

Wrong functions that fail: `_pyio`'s (2, a `ValueError` from `name` must give `<_io.Cls>`; a
re-entering name must raise `RuntimeError`), one that ignores the name (2, an `obj` step), one
that catches every exception (2, a `LookupError` must propagate), one that converts the name
with `str` instead of `repr` (2, a str name is quoted), one that reads `name` from the raw
without the getter's `CHECK_INITIALIZED` (1, no call). -/
def ReprCSpec : Prop :=
  (∀ (R : CH) (s : BufS), s.ok = false → s.crashed = false →
    BC2.reprM R s = (s, .ok (BC2.nats "<" ++ BC2.nats s!"_io.{BC2.className s}" ++ BC2.nats ">"))) ∧
  (∀ (R : CH) (s : BufS), s.ok = true → s.rawNull = false → s.raw.hooks = [] → s.crashed = false →
    BC2.reprM R s = reprOut s)

theorem reprCSpec_proven : ReprCSpec := by
  constructor
  · intro R s hk hc
    unfold BC2.reprM BC2.reprBody
    rw [BC2.bind_of_ok (BC2.attempt_nocrash _ R s s _ (BC2.nameGet_uninit R s hk) hc),
      BC2.bind_of_ok (BC2.get_apply R s)]
    simp [BC2.excIs, BC2.initErr, PyExc.className, BC2.pure_apply, BC2.bind_def]
  · intro R s hk hd hh hc
    unfold BC2.reprM reprOut
    rw [BC2.reprBody_nohook _ _ R s hk hd hh hc]
    unfold BC2.reprBodyOut
    rcases hA : attrOut s 0 (BC2.rawNoAttr "name") with ⟨s1, r1⟩
    rcases r1 with e | a
    · rfl
    · have hs1 : s1 = { s with raw := (attrOutR s.raw 0 (BC2.rawNoAttr "name")).1 } := by
        rw [← BC2.attrOut_fst, hA]
      dsimp only
      cases a with
      | obj x => rfl
      | raise c m mro => rfl
      | reprSelf =>
        simp only [Bool.false_eq_true, ite_false]
        unfold BC2.reprInner
        rw [BC2.reprBody_nohook _ _ R s1 (by rw [hs1]; exact hk) (by rw [hs1]; exact hd)
          (by rw [hs1]; simp only [attrOutR_hooks]; exact hh) (by rw [hs1]; exact hc)]
        rfl

/-! ## `__sizeof__` and `_dealloc_warn` -/

/-- `_io__Buffered___sizeof___impl` (bufferedio.c:454-462), for every state and every
`_PyObject_SIZE(Py_TYPE(self))` (`basic`, the type's `__basicsize__`, below `2**64`):

1. the result is `size_t` arithmetic: `basic`, plus `(size_t)self->buffer_size` while a buffer
   is allocated (`self->buffer`, :458), wrapped modulo `2**64`; there is no `CHECK_INITIALIZED`
   and no call, and nothing changes;
2. with an allocated buffer and a size in `0 <= size` and `basic + size < 2**64`, the sum;
3. with an allocated buffer and `buffer_size == -1`, `basic - 1`: what a refused
   `__init__(raw, -1)` leaves (it stores the size before checking it,
   bug `pyio-buffered-reentrant-init-size0`): the object reports less than its own
   `__basicsize__` while its old buffer is still allocated (measured on 3.15.2: 151 for 152).

`_pyio`'s objects have no `__sizeof__` of their own (`object.__sizeof__`, `basic`).

Wrong functions that fail: one that adds the size with no buffer (1, `hasBuf = false`); one that
always returns `basic` (2, the `_pyio` answer); one that saturates or raises on a negative size
instead of wrapping (3); one that checks `self->ok` (1, a state with `ok = false`). -/
def SizeofCSpec : Prop :=
  (∀ (R : CH) (s : BufS) (basic : Nat),
    BC2.stepOp (.sizeof basic) R s =
      (s, .ok (.int ((basic + (if s.hasBuf then s.size % 2 ^ 64 else 0)) % 2 ^ 64)))) ∧
  (∀ (R : CH) (s : BufS) (basic : Nat), s.hasBuf = true → 0 ≤ s.size → basic + s.size < 2 ^ 64 →
    BC2.stepOp (.sizeof basic) R s = (s, .ok (.int (basic + s.size)))) ∧
  (∀ (R : CH) (s : BufS) (basic : Nat), s.hasBuf = true → s.size = -1 → 1 ≤ basic → basic < 2 ^ 64 →
    BC2.stepOp (.sizeof basic) R s = (s, .ok (.int (basic - 1))))

theorem sizeofCSpec_proven : SizeofCSpec := by
  have h1 : ∀ (R : CH) (s : BufS) (basic : Nat),
      BC2.stepOp (.sizeof basic) R s =
        (s, .ok (.int ((basic + (if s.hasBuf then s.size % 2 ^ 64 else 0)) % 2 ^ 64))) := by
    intro R s basic
    simp only [BC2.stepOp, BC2.sizeofC, BC2.bind_def, BC2.get_apply, BC2.pure_apply]
  refine ⟨h1, ?_, ?_⟩
  · intro R s basic hb h0 hl
    rw [h1, hb]
    simp only [ite_true]
    rw [Int.emod_eq_of_lt h0 (by omega), Int.emod_eq_of_lt (by omega) hl]
  · intro R s basic hb hm h1b hl
    rw [h1, hb, hm]
    simp only [ite_true]
    have : ((basic : Int) + (-1) % 2 ^ 64) % 2 ^ 64 = basic - 1 := by omega
    rw [this]

/-- `_io__Buffered__dealloc_warn_impl` (bufferedio.c:486-498), for every state:

1. before `__init__` succeeded, or with `self->raw == NULL` (:489), `None` with no call;
2. a raw with no `_dealloc_warn`: the lookup's `AttributeError` is cleared (:494-495), `None`
   with no call and no change;
3. a raw with one, no hooks: one logged call `raw._dealloc_warn(source)` (:491), whose answer is
   dropped (:492-493) and whose exception, of any class, is cleared (:494-495): `None`, with the
   raw left as the call left it.

`_pyio`'s `_dealloc_warn` (Lib/_pyio.py:863-865) lets the call's exception propagate, so the twins
agree exactly when the call does not raise (`DeallocWarnTwins`).

Wrong functions that fail: `_pyio`'s (3, a `raise` step must give `None`); one that skips the
call (3, the log); one that checks `closed` or `detached` instead of `ok` (1); one that
returns the call's answer (3, an `obj` step gives `None`). -/
def DeallocWarnCSpec : Prop :=
  (∀ (R : CH) (s : BufS), (s.ok = false ∨ s.rawNull = true) →
    BC2.stepOp .deallocWarn R s = (s, .ok .none)) ∧
  (∀ (R : CH) (s : BufS), s.raw.dwarn = none → BC2.stepOp .deallocWarn R s = (s, .ok .none)) ∧
  (∀ (R : CH) (s : BufS) (a : AStep) (t : List AStep), s.ok = true → s.rawNull = false →
    s.raw.hooks = [] → s.raw.dwarn = some (a :: t) →
    BC2.stepOp .deallocWarn R s =
      ({ s with raw := (({ (s.raw.enter .deallocWarn).1 with dwarn := some t } : Raw).astep a).1 },
        .ok .none))

theorem enter_dwarn (r : Raw) (c : RCall) : (r.enter c).1.dwarn = r.dwarn := by
  simp only [Raw.enter]

theorem deallocWarnCSpec_proven : DeallocWarnCSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro R s h
    rcases h with h | h <;>
      simp [BC2.stepOp, BC2.deallocWarn, BC2.bind_def, BC2.get_apply, BC2.pure_apply, h]
  · intro R s h
    simp [BC2.stepOp, BC2.deallocWarn, BC2.bind_def, BC2.get_apply, BC2.pure_apply, h]
  · intro R s a t hk hd hh hw
    simp only [BC2.stepOp, BC2.deallocWarn, BC2.bind_def, BC2.get_apply, hk, hd, hw,
      Bool.not_false, Bool.and_self, ite_true]
    rw [BC2.callback_nohook _ R s hh]
    simp only [BC2.get_apply, enter_dwarn, hw, BC2.mod, BC2.pure_apply, BC2.bind_def]
    rw [hk, hd]

end PyLean.PyIO
