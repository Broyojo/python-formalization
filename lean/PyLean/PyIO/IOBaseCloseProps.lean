import PyLean.PyIO.IOBaseClose

/-! Properties of `flush`, `close`, `__exit__` and finalization of `_io._IOBase` against
`_pyio.IOBase`, over the `KObj` model of `PyIO/IOBaseClose.lean`. -/

namespace PyLean.PyIO

open PyLean

@[simp] theorem KObj.core_log (u : KObj) (l : List KCall) : { u with log := l }.core = u.core := rfl
@[simp] theorem KObj.core_fin (u : KObj) (b : Bool) : { u with finalizing := b }.core = u.core := rfl

theorem KObj.setAttr_core (u : KObj) (a : String) : (u.setAttr a).1.core = u.core := by
  rcases h : u.setFail with _ | ⟨c, m⟩ <;> simp [KObj.setAttr, h, KObj.core]

theorem KObj.setAttr_snd (u v : KObj) (a b : String) (h : u.core = v.core) :
    (u.setAttr a).2 = (v.setAttr b).2 := by
  have hs : u.setFail = v.setFail := by
    simp only [KObj.core, Prod.mk.injEq] at h; exact h.2.2.2.2.1
  rcases hv : v.setFail with _ | ⟨c, m⟩ <;> simp [KObj.setAttr, hs, hv]

theorem core_eq_fields {u v : KObj} (h : u.core = v.core) :
    u.flag = v.flag ∧ u.closedProp = v.closedProp ∧ u.flushes = v.flushes ∧ u.closes = v.closes ∧
    u.setFail = v.setFail ∧ u.keeps = v.keeps ∧ u.kept = v.kept := by
  simp only [KObj.core, Prod.mk.injEq] at h; exact h

/-- C and `_pyio` close alike, step for step, from states that agree on everything but the log
and `_finalizing`, as long as their base `flush` agrees wherever it can be reached: on an object
whose `flush` is not overridden and whose `closed` is the base property. -/
theorem closeSim (b1 b2 : KObj → KRes) (a1 a2 : String)
    (hb : ∀ u v, u.core = v.core → u.flushes = none → u.closedProp = none → b1 u = b2 v) :
    ∀ f,
      (∀ u v, u.core = v.core → (u.flushes = none → u.closedProp = none) →
        (closeG b1 a1 f u).1.core = (closeG b2 a2 f v).1.core ∧
        (closeG b1 a1 f u).2 = (closeG b2 a2 f v).2) ∧
      (∀ u v, u.core = v.core → (u.flushes = none → u.closedProp = none) →
        (flushCallG b1 a1 f u).1.core = (flushCallG b2 a2 f v).1.core ∧
        (flushCallG b1 a1 f u).2 = (flushCallG b2 a2 f v).2) ∧
      (∀ u v, u.core = v.core → (u.flushes = none → u.closedProp = none) →
        (closeCallG b1 a1 f u).1.core = (closeCallG b2 a2 f v).1.core ∧
        (closeCallG b1 a1 f u).2 = (closeCallG b2 a2 f v).2) := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intro u v h _ <;>
      simp only [closeG, flushCallG, closeCallG, fuelOut] <;> exact ⟨h, trivial⟩
  | succ f ih =>
    obtain ⟨ihc, ihf, ihk⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro u v h hi
      obtain ⟨hfl, -, -, -, -, -, -⟩ := core_eq_fields h
      cases hflag : u.flag
      · have hv : v.flag = false := hfl ▸ hflag
        simp only [closeG, hflag, hv, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2⟩ := ihf u v h hi
        generalize flushCallG b1 a1 f u = p at h1 h2
        generalize flushCallG b2 a2 f v = q at h1 h2
        obtain ⟨u1, r1⟩ := p
        obtain ⟨v1, s1⟩ := q
        simp only at h1 h2 ⊢
        subst h2
        have e2 := KObj.setAttr_snd u1 v1 a1 a2 h1
        have c1 := KObj.setAttr_core u1 a1
        have c2 := KObj.setAttr_core v1 a2
        generalize u1.setAttr a1 = x at e2 c1
        generalize v1.setAttr a2 = y at e2 c2
        obtain ⟨u2, e⟩ := x
        obtain ⟨v2, e'⟩ := y
        simp only at e2 c1 c2 ⊢
        subst e2
        refine ⟨?_, rfl⟩
        have hc : u2.core = v2.core := by rw [c1, c2, h1]
        obtain ⟨_, h2', h3', h4', h5', h6', h7'⟩ := core_eq_fields hc
        cases e <;> simp [KObj.core, h2', h3', h4', h5', h6', h7'] <;> exact (core_eq_fields hc).1
      · have hv : v.flag = true := hfl ▸ hflag
        simp only [closeG, hflag, hv, ↓reduceIte]; first | exact ⟨h, rfl⟩ | exact h | simp_all
    · intro u v h hi
      obtain ⟨g1, g2, hfs, g4, g5, g6, g7⟩ := core_eq_fields h
      cases hu : u.flushes with
      | none =>
        have hv : v.flushes = none := hfs ▸ hu
        simp only [flushCallG, hu, hv]
        exact ⟨h, hb u v h hu (hi hu)⟩
      | some l =>
        have hv : v.flushes = some l := hfs ▸ hu
        cases l with
        | nil =>
          simp only [flushCallG, hu, hv]
          first | exact ⟨by simp [KObj.core, g1, g2, g4, g5, g6, g7], rfl⟩ | simp [KObj.core, g1, g2, g4, g5, g6, g7]
        | cons a as =>
          simp only [flushCallG, hu, hv]
          have h' : { u with log := u.log ++ [KCall.flush], flushes := some as }.core =
              { v with log := v.log ++ [KCall.flush], flushes := some as }.core := by
            simp [KObj.core, g1, g2, g4, g5, g6, g7]
          cases a.reclose
          · simp only [Bool.false_eq_true, ↓reduceIte]; first | exact ⟨h', rfl⟩ | exact h' | exact ⟨h', trivial⟩
          · simp only [↓reduceIte]
            obtain ⟨k1, k2⟩ := ihk _ _ h' (by intro hn; simp at hn)
            generalize closeCallG b1 a1 f _ = p at k1 k2
            generalize closeCallG b2 a2 f _ = q at k1 k2
            obtain ⟨u1, r1⟩ := p
            obtain ⟨v1, s1⟩ := q
            simp only at k1 k2 ⊢
            subst k2
            cases r1 <;> exact ⟨k1, rfl⟩
    · intro u v h hi
      obtain ⟨g1, g2, g3, hcl, g5, g6, g7⟩ := core_eq_fields h
      cases hu : u.closes with
      | none =>
        have hv : v.closes = none := hcl ▸ hu
        simp only [closeCallG, hu, hv]
        exact ihc u v h hi
      | some l =>
        have hv : v.closes = some l := hcl ▸ hu
        cases l with
        | nil =>
          simp only [closeCallG, hu, hv]
          first | exact ⟨by simp [KObj.core, g1, g2, g3, g5, g6, g7], rfl⟩ | simp [KObj.core, g1, g2, g3, g5, g6, g7]
        | cons r rs =>
          simp only [closeCallG, hu, hv]
          first | exact ⟨by simp [KObj.core, g1, g2, g3, g5, g6, g7], rfl⟩ | simp [KObj.core, g1, g2, g3, g5, g6, g7]

/-- The two base `flush`es agree on an object whose `closed` is the base property. -/
theorem flushBase_agree (u v : KObj) (h : u.core = v.core) (hp : u.closedProp = none) :
    KC.flushBase u = KP.flushBase v := by
  obtain ⟨g1, g2, -, -, -, -, -⟩ := core_eq_fields h
  unfold KC.flushBase KP.flushBase KObj.readClosed
  rw [← g2, hp, ← g1]
  cases u.flag <;> rfl

/-! ## `_io__IOBase_flush_impl` -/

/-- `_IOBase.flush()` (iobase.c:171-185) on every object: it reads only the private flag (not
the `closed` property) and changes nothing: `None` when the flag is unset, `ValueError('I/O
operation on closed file.')` when set. `_pyio`'s `IOBase.flush` (_pyio.py:380-385) is
`_checkClosed()`: the `closed` property's exception, `ValueError` for a true value, else
`None`. The two agree whenever `closed` is the base property (`flushBase_agree`). -/
def IOBaseFlushC : Prop := ∀ u : KObj,
  KC.flushBase u = (if u.flag then .error ⟨.valueError "I/O operation on closed file.", none⟩ else .ok .none) ∧
  KP.flushBase u = (match u.readClosed with
    | .raise c m => .error ⟨excOf c m, none⟩
    | r => if r.truthy then .error ⟨.valueError "I/O operation on closed file.", none⟩ else .ok .none) ∧
  (u.closedProp = none → KC.flushBase u = KP.flushBase u)

theorem iobaseFlushC_proven : IOBaseFlushC := by
  intro u
  exact ⟨rfl, rfl, fun hp => flushBase_agree u u rfl hp⟩

/-- `flush()` gives the same outcome in C and `_pyio` on every object. -/
def IOBaseFlushTwins : Prop := ∀ u : KObj, KC.flushBase u = KP.flushBase u

/-- A class whose `closed` property answers `True` on an open object: C's `flush()` returns
`None`, `_pyio`'s raises `ValueError`. -/
theorem iobaseFlushTwins_refuted : ¬IOBaseFlushTwins := by
  intro h
  have := h { closedProp := some (.bool true) }
  simp [KC.flushBase, KP.flushBase, KObj.readClosed, IRet.truthy] at this

/-! ## `_io__IOBase_close_impl` -/

/-- `_IOBase.close()` (iobase.c:270-291), for every object and every fuel:
* with the private flag set it returns `None` and calls nothing (the doc's "no effect if the
  file is already closed");
* otherwise it calls `self.flush()` once (which may re-enter `close()`: the flag is still
  unset, so the inner `close()` flushes again), then sets the flag through `__setattr__`: when
  that succeeds the flag is set whatever `flush()` did and `flush()`'s exception propagates,
  else the `__setattr__` exception propagates with `flush()`'s exception as its `__context__`
  and the flag stays unset;
* it agrees step for step with `_pyio`'s `IOBase.close` (same outcome, same state but for the
  log) whenever the base `flush` cannot tell them apart: `flush` is overridden, or `closed` is
  the base property. -/
def IOBaseCloseC : Prop := ∀ (f : Nat) (u : KObj),
  (u.flag = true → KC.close (f + 1) u = (u, .ok .none)) ∧
  (u.flag = false →
    let p := KC.flushCall f u
    let q := p.1.setAttr "__IOBase_closed"
    KC.close (f + 1) u =
      (match q.2 with
       | none => ({ q.1 with flag := true }, match p.2 with | .error k => .error k | .ok _ => .ok .none)
       | some e => (q.1, .error ⟨e, p.2.exc?⟩))) ∧
  ((u.flushes = none → u.closedProp = none) →
    (KC.close f u).2 = (KP.close f u).2 ∧ (KC.close f u).1.core = (KP.close f u).1.core)

theorem iobaseCloseC_proven : IOBaseCloseC := by
  intro f u
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [KC.close, closeG, h]
  · intro h
    simp only [KC.close, KC.flushCall, closeG, h, Bool.false_eq_true, ↓reduceIte]
    generalize flushCallG KC.flushBase "__IOBase_closed" f u = p
    obtain ⟨u1, r1⟩ := p
    simp only
    generalize u1.setAttr "__IOBase_closed" = q
    obtain ⟨u2, e⟩ := q
    cases e <;> simp [chain] <;> rfl
  · intro hi
    have := (closeSim KC.flushBase KP.flushBase "__IOBase_closed" "_IOBase__closed"
      (fun u v h _ hp => flushBase_agree u v h hp) f).1 u u rfl hi
    exact ⟨this.2, this.1⟩

/-- `close()` gives the same outcome in C and `_pyio` on every object. -/
def IOBaseCloseTwins : Prop := ∀ (f : Nat) (u : KObj), (KC.close f u).2 = (KP.close f u).2

/-- An open object whose `closed` property answers `True` and whose `flush` is the base one:
C's `close()` returns `None`, `_pyio`'s raises `ValueError` from its base `flush()`. -/
theorem iobaseCloseTwins_refuted : ¬IOBaseCloseTwins := by
  intro h
  have := h 3 { closedProp := some (.bool true) }
  simp [KC.close, KP.close, closeG, flushCallG, KC.flushBase, KP.flushBase, KObj.readClosed,
    IRet.truthy, KObj.setAttr, chain, KRes.exc?] at this

/-! ## `iobase_exit` -/

/-- `__exit__(*args)` (iobase.c:507-511) is `self.close()` through the method table and
returns what `close()` returned, any object; `_pyio`'s (_pyio.py:487-489) returns `None`
after the same call. The two agree exactly when `close()` raised or returned `None`. -/
def IOBaseExitC : Prop := ∀ (f : Nat) (u : KObj),
  KC.exit f u = KC.closeCall f u ∧
  KP.exit f u = (match KP.closeCall f u with
    | (u', .error k) => (u', .error k)
    | (u', .ok _) => (u', .ok .none)) ∧
  ((u.flushes = none → u.closedProp = none) →
    ((KC.exit f u).2 = (KP.exit f u).2 ↔
      ((KC.closeCall f u).2 = .ok .none ∨ ∃ k, (KC.closeCall f u).2 = .error k)))

theorem iobaseExitC_proven : IOBaseExitC := by
  intro f u
  refine ⟨rfl, rfl, ?_⟩
  intro hi
  have := (closeSim KC.flushBase KP.flushBase "__IOBase_closed" "_IOBase__closed"
    (fun u v h _ hp => flushBase_agree u v h hp) f).2.2 u u rfl hi
  have e : (KC.closeCall f u).2 = (KP.closeCall f u).2 := this.2
  simp only [KC.exit, KP.exit]
  generalize hq : KP.closeCall f u = q at e
  obtain ⟨u', r⟩ := q
  simp only at e ⊢
  rw [e]
  cases r with
  | error k => simp
  | ok v =>
    simp only [Except.ok.injEq, reduceCtorEq, exists_false, or_false]

/-- `__exit__` returns the same value in C and `_pyio` (so a `with` block ends the same way). -/
def IOBaseExitTwins : Prop := ∀ (f : Nat) (u : KObj), (KC.exit f u).2 = (KP.exit f u).2

/-- A class whose `close()` returns `1`: C's `__exit__` returns `1`, which tells the `with`
statement to suppress the exception of its body; `_pyio`'s returns `None`. -/
theorem iobaseExitTwins_refuted : ¬IOBaseExitTwins := by
  intro h
  have := h 2 { closes := some [.int 1] }
  simp [KC.exit, KP.exit, KC.closeCall, KP.closeCall, closeCallG, retRes] at this
  exact absurd this (by decide)

/-! ## `iobase_finalize` -/

/-- `iobase_finalize` (iobase.c:295-333), for every object:
* if `closed` raises (any exception, not only `AttributeError`) or is true, nothing happens:
  no call, no report, nothing propagates;
* otherwise `self._finalizing = True` is set first (a refusal is ignored), then `self.close()`
  is called once and its exception goes to `sys.unraisablehook` (logged with its class), never
  to the caller;
* that `close()` has the same outcome as the one `_pyio`'s `IOBase.__del__` (_pyio.py:401-418)
  makes on the same object, from which the exception propagates instead (to the finalizer's
  own unraisable report), whenever the base `flush` cannot tell the twins apart. -/
def IOBaseFinalizeC : Prop := ∀ (f : Nat) (u : KObj),
  ((∃ c m, u.readClosed = .raise c m) ∨ u.readClosed.truthy = true → KC.finalize f u = u) ∧
  ((∀ c m, u.readClosed ≠ .raise c m) → u.readClosed.truthy = false →
    let s := u.setAttr "_finalizing"
    let u1 := if s.2.isNone then { s.1 with finalizing := true } else s.1
    KC.finalize f u = (match KC.closeCall f u1 with
      | (u', .error k) => { u' with log := u'.log ++ [.unraisable k.e.className] }
      | (u', .ok _) => u') ∧
    ((u.flushes = none → u.closedProp = none) →
      (KC.closeCall f u1).2 = (KP.closeCall f u).2 ∧
      (KP.del f u).2 = (match (KP.closeCall f u).2 with | .error k => .error k | .ok _ => .ok .none)))

theorem iobaseFinalizeC_proven : IOBaseFinalizeC := by
  intro f u
  refine ⟨?_, ?_⟩
  · intro h
    unfold KC.finalize
    rcases h with ⟨c, m, h⟩ | h
    · rw [h]
    · generalize u.readClosed = r at h ⊢
      cases r <;> simp_all
  · intro hr ht
    have hu1 : ∀ x : KObj × Option PyExc,
        (if x.2.isNone then { x.1 with finalizing := true } else x.1).core = x.1.core := by
      intro x; split <;> rfl
    refine ⟨?_, ?_⟩
    · unfold KC.finalize
      generalize hrc : u.readClosed = r at hr ht
      cases r with
      | raise c m => exact absurd rfl (hr c m)
      | _ => simp only [ht, Bool.false_eq_true, ↓reduceIte]; rfl
    · intro hi
      have hc : (if (u.setAttr "_finalizing").2.isNone then
            { (u.setAttr "_finalizing").1 with finalizing := true }
          else (u.setAttr "_finalizing").1).core = u.core := by
        rw [hu1, KObj.setAttr_core]
      have sim := (closeSim KC.flushBase KP.flushBase "__IOBase_closed" "_IOBase__closed"
        (fun u v h _ hp => flushBase_agree u v h hp) f).2.2 _ u hc
        (by
          intro hn
          obtain ⟨-, h2, h3, -, -, -, -⟩ := core_eq_fields hc
          rw [h2]; exact hi (h3 ▸ hn))
      refine ⟨sim.2, ?_⟩
      unfold KP.del
      generalize hrc : u.readClosed = r at hr ht
      cases r with
      | raise c m => exact absurd rfl (hr c m)
      | _ =>
        simp only [ht, Bool.false_eq_true, ↓reduceIte]
        generalize KP.closeCall f u = q
        obtain ⟨u', r⟩ := q
        cases r <;> rfl

/-! ## `_PyIOBase_finalize` and `iobase_dealloc` -/

/-- The object's lifetime (iobase.c:335-393, with Objects/object.c:578-631), for every
object:
* the finalizer (`iobase_finalize`) runs at most once through `_PyIOBase_finalize`: once the
  object is marked finalized, `_PyIOBase_finalize` changes nothing and returns `0`, from a
  destructor or not;
* otherwise it runs `iobase_finalize` and marks the object; from a destructor it returns `-1`
  exactly when that `close()` kept a new reference to `self` (resurrection);
* `iobase_dealloc` stops after a resurrection, leaving the object alive with its weak
  references; otherwise it clears the weak references (their callbacks run) after everything
  the finalizer did, and frees the object. -/
def IOBaseLifeC : Prop := ∀ (f : Nat) (l : Life) (z : Bool),
  (l.finalized = true →
    pyioFinalize f z l = ((if z then { l with o := { l.o with kept := false } } else l), 0)) ∧
  (l.finalized = false →
    let l0 := if z then { l with o := { l.o with kept := false } } else l
    let l1 := { l0 with o := KC.finalize f l0.o, finalized := true }
    pyioFinalize f z l = (l1, if z ∧ l1.o.kept = true then -1 else 0)) ∧
  dealloc f l =
    (if l.finalized then
      { l with o := { l.o with kept := false, log := l.o.log ++ [.weakrefs] }, freed := true }
    else
      let o1 := KC.finalize f { l.o with kept := false }
      if o1.kept then { l with o := o1, finalized := true }
      else { l with o := { o1 with log := o1.log ++ [.weakrefs] }, finalized := true, freed := true })

theorem iobaseLifeC_proven : IOBaseLifeC := by
  intro f l z
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases z <;> simp [pyioFinalize, callFinalizer, h]
  · intro h
    cases z <;> simp [pyioFinalize, callFinalizer, h] <;> split <;> simp_all
  · cases h : l.finalized
    · simp only [dealloc, pyioFinalize, callFinalizer, h, ↓reduceIte, Bool.false_eq_true]
      cases hk : (KC.finalize f { l.o with kept := false }).kept <;> simp [hk]
    · simp [dealloc, pyioFinalize, callFinalizer, h]

end PyLean.PyIO
