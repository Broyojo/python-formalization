import PyLean.TypeObj.ObjProto

/-!
Specifications of the bodies in `TypeObj/ObjProto.lean`. Each is a predicate on candidate
functions, so that the registered statement is the predicate at the mirror, and
`TypeObj/ObjProtoWrong.lean` can refute it for wrong functions. Each fixes its function
completely (`..._unique`).
-/

namespace PyLean.TypeObj.ObjProto

open PyLean PyLean.TypeObj

/-! ## `PyObject_Repr`, `PyObject_Str` -/

/-- What the two functions share once the slot `f` is known: the check of the C stack, one call
of the slot, and the check of its result. `must` and `doing` are the texts of the two errors. -/
def SlotOutcome {σ α : Type} (w : World σ α) (s1 : σ) (v : Ref α)
    (f : σ → Ref α → Res σ α (Ref α)) (must doing : String) (out : Res σ α (Out α)) : Prop :=
  (∀ kb, w.stack s1 = some kb →
    out = (s1, .error { cls := "RecursionError", msg := s!"Stack overflow (used {kb} kB){doing}" })) ∧
  (w.stack s1 = .none →
    (∀ s2 x, f s1 v = (s2, .error x) → out = (s2, .error x)) ∧
    (∀ s2 r, f s1 v = (s2, .ok r) → w.isStr r = true → out = (s2, .ok (.ref r))) ∧
    (∀ s2 r, f s1 v = (s2, .ok r) → w.isStr r = false →
      out = (s2, .error { cls := "TypeError", msg := s!"{w.typeT s2 (w.typeOf s2 v)}{must}{w.typeT s2 (w.typeOf s2 r)}" })))

/-- `PyObject_Repr(v)` for every `v` and every `tp_repr`: an exception of a signal handler comes
first; `NULL` gives `<NULL>`; a type without `tp_repr` gives `<name object at 0x...>`; else
`tp_repr` is called once, after the check of the C stack: its exception is passed on, a `str`
(an instance of a subclass too) is returned as the object it is, and any other result is the
`TypeError` that names both types. -/
def ReprSpec (F : ∀ {σ α : Type}, World σ α → σ → Option (Ref α) → Res σ α (Out α)) : Prop :=
  ∀ (σ α : Type) (w : World σ α) (s s1 : σ),
    (∀ v x, w.signals s = (s1, some x) → F w s v = (s1, .error x)) ∧
    (w.signals s = (s1, .none) →
      F w s .none = (s1, .ok (.str "<NULL>")) ∧
      ∀ v,
        (w.tpRepr s1 (w.typeOf s1 v) = .none →
          F w s (some v) = (s1, .ok (.str s!"<{w.tpName s1 (w.typeOf s1 v)} object at {hexAddr (w.addr v)}>"))) ∧
        ∀ f, w.tpRepr s1 (w.typeOf s1 v) = some f →
          SlotOutcome w s1 v f ".__repr__() must return a str, not " " while getting the repr of an object" (F w s (some v)))

/-- `PyObject_Str(v)`: as `PyObject_Repr`, with `tp_str`; an exact `str` is returned itself with
no slot called, and a type without `tp_str` gives `PyObject_Repr(v)`. -/
def StrSpec (F : ∀ {σ α : Type}, World σ α → σ → Option (Ref α) → Res σ α (Out α)) : Prop :=
  ∀ (σ α : Type) (w : World σ α) (s s1 : σ),
    (∀ v x, w.signals s = (s1, some x) → F w s v = (s1, .error x)) ∧
    (w.signals s = (s1, .none) →
      F w s .none = (s1, .ok (.str "<NULL>")) ∧
      ∀ v,
        (w.isStrExact v = true → F w s (some v) = (s1, .ok (.ref v))) ∧
        (w.isStrExact v = false →
          (w.tpStr s1 (w.typeOf s1 v) = .none → F w s (some v) = pyObjectRepr w s1 (some v)) ∧
          ∀ f, w.tpStr s1 (w.typeOf s1 v) = some f →
            SlotOutcome w s1 v f ".__str__() must return a str, not " " while getting the str of an object" (F w s (some v))))

def ObjectReprAny : Prop := ReprSpec pyObjectRepr
def ObjectStrAny : Prop := StrSpec pyObjectStr

theorem slotOutcome_unique {σ α : Type} {w : World σ α} {s1 : σ} {v : Ref α}
    {f : σ → Ref α → Res σ α (Ref α)} {m d : String} {a b : Res σ α (Out α)}
    (ha : SlotOutcome w s1 v f m d a) (hb : SlotOutcome w s1 v f m d b) : a = b := by
  cases hs : w.stack s1 with
  | some kb => rw [ha.1 kb hs, hb.1 kb hs]
  | none =>
    rcases hf : f s1 v with ⟨s2, x | r⟩
    · rw [(ha.2 hs).1 _ _ hf, (hb.2 hs).1 _ _ hf]
    · cases hr : w.isStr r
      · rw [(ha.2 hs).2.2 _ _ hf hr, (hb.2 hs).2.2 _ _ hf hr]
      · rw [(ha.2 hs).2.1 _ _ hf hr, (hb.2 hs).2.1 _ _ hf hr]

theorem objectReprAny_proven : ObjectReprAny := by
  intro σ α w s s1
  refine ⟨fun v x h => by simp [pyObjectRepr, h], fun h => ⟨by simp [pyObjectRepr, h], fun v => ⟨fun hn => by simp [pyObjectRepr, h, hn], fun f hf => ⟨?_, fun hs => ⟨?_, ?_, ?_⟩⟩⟩⟩⟩
  · intro kb hk; simp [pyObjectRepr, h, hf, hk, stackErr]
  · intro s2 x hx; simp [pyObjectRepr, h, hf, hs, hx]
  · intro s2 r hx hr; simp [pyObjectRepr, h, hf, hs, hx, hr]
  · intro s2 r hx hr; simp [pyObjectRepr, h, hf, hs, hx, hr, typeErr]

theorem objectStrAny_proven : ObjectStrAny := by
  intro σ α w s s1
  refine ⟨fun v x h => by simp [pyObjectStr, h], fun h => ⟨by simp [pyObjectStr, h], fun v => ⟨fun hn => by simp [pyObjectStr, h, hn], fun he => ⟨fun hn => by simp [pyObjectStr, h, hn, he], fun f hf => ⟨?_, fun hs => ⟨?_, ?_, ?_⟩⟩⟩⟩⟩⟩
  · intro kb hk; simp [pyObjectStr, h, he, hf, hk, stackErr]
  · intro s2 x hx; simp [pyObjectStr, h, he, hf, hs, hx]
  · intro s2 r hx hr; simp [pyObjectStr, h, he, hf, hs, hx, hr]
  · intro s2 r hx hr; simp [pyObjectStr, h, he, hf, hs, hx, hr, typeErr]

theorem repr_unique {F : ∀ {σ α : Type}, World σ α → σ → Option (Ref α) → Res σ α (Out α)}
    (hF : ReprSpec F) {σ α : Type} (w : World σ α) (s : σ) (v : Option (Ref α)) :
    F w s v = pyObjectRepr w s v := by
  rcases hs : w.signals s with ⟨s1, _ | x⟩
  · have a := (hF σ α w s s1).2 hs
    have b := (objectReprAny_proven σ α w s s1).2 hs
    cases v with
    | none => exact a.1.trans b.1.symm
    | some v =>
      cases hf : w.tpRepr s1 (w.typeOf s1 v) with
      | none => exact ((a.2 v).1 hf).trans ((b.2 v).1 hf).symm
      | some f => exact slotOutcome_unique ((a.2 v).2 f hf) ((b.2 v).2 f hf)
  · exact ((hF σ α w s s1).1 v x hs).trans ((objectReprAny_proven σ α w s s1).1 v x hs).symm

theorem str_unique {F : ∀ {σ α : Type}, World σ α → σ → Option (Ref α) → Res σ α (Out α)}
    (hF : StrSpec F) {σ α : Type} (w : World σ α) (s : σ) (v : Option (Ref α)) :
    F w s v = pyObjectStr w s v := by
  rcases hs : w.signals s with ⟨s1, _ | x⟩
  · have a := (hF σ α w s s1).2 hs
    have b := (objectStrAny_proven σ α w s s1).2 hs
    cases v with
    | none => exact a.1.trans b.1.symm
    | some v =>
      cases he : w.isStrExact v
      · cases hf : w.tpStr s1 (w.typeOf s1 v) with
        | none => exact (((a.2 v).2 he).1 hf).trans (((b.2 v).2 he).1 hf).symm
        | some f => exact slotOutcome_unique (((a.2 v).2 he).2 f hf) (((b.2 v).2 he).2 f hf)
      · exact ((a.2 v).1 he).trans ((b.2 v).1 he).symm
  · exact ((hF σ α w s s1).1 v x hs).trans ((objectStrAny_proven σ α w s s1).1 v x hs).symm

/-! ## `do_richcompare` -/

inductive Side where
  | left
  | right

/-- Asking one operand in the state `s`: the left one with `op`, the right one with the
reflected operator and itself as first argument. `none`: its type has no `tp_richcompare`, or
the slot answered `NotImplemented`; `some r`: any other answer, or an exception. -/
def ask {σ α : Type} (w : World σ α) (v u : Ref α) (op : CmpOp) (s : σ) :
    Side → σ × Option (Except (Exn α) (Ref α))
  | .left => verdict (w.tpRichcompare s (w.typeOf s v)) fun f => f s v u op
  | .right => verdict (w.tpRichcompare s (w.typeOf s u)) fun f => f s u v op.swapped
where
  verdict {φ : Type} (slot : Option φ) (call : φ → Res σ α (Ref α)) :
      σ × Option (Except (Exn α) (Ref α)) :=
    match slot with
    | .none => (s, .none)
    | some f =>
      match call f with
      | (s, .ok .notImpl) => (s, .none)
      | (s, r) => (s, some r)

/-- The right operand is asked first: its type is another one, a subtype of the left operand's,
and has the slot. -/
def RightFirst {σ α : Type} (w : World σ α) (s : σ) (v u : Ref α) : Prop :=
  w.typeOf s v ≠ w.typeOf s u ∧ w.isSubtype s (w.typeOf s u) (w.typeOf s v) = true ∧
    (w.tpRichcompare s (w.typeOf s u)).isSome = true

/-- The result `out` when `a` is asked first and then `b`. -/
def TwoQuestions {σ α : Type} (w : World σ α) (s : σ) (v u : Ref α) (op : CmpOp) (a b : Side)
    (out : Res σ α (Ref α)) : Prop :=
  (∀ s1 r, ask w v u op s a = (s1, some r) → out = (s1, r)) ∧
  ∀ s1, ask w v u op s a = (s1, .none) →
    (∀ s2 r, ask w v u op s1 b = (s2, some r) → out = (s2, r)) ∧
    ∀ s2, ask w v u op s1 b = (s2, .none) →
      (op = .eq → v = u → out = (s2, .ok (.bool true))) ∧
      (op = .eq → v ≠ u → out = (s2, .ok (.bool false))) ∧
      (op = .ne → v = u → out = (s2, .ok (.bool false))) ∧
      (op = .ne → v ≠ u → out = (s2, .ok (.bool true))) ∧
      (op ≠ .eq → op ≠ .ne → out = (s2, .error { cls := "TypeError", msg :=
        s!"'{op.str}' not supported between instances of '{trunc 100 (w.tpName s2 (w.typeOf s2 v))}' and '{trunc 100 (w.tpName s2 (w.typeOf s2 u))}'" }))

/-- `do_richcompare(v, u, op)` for every pair of objects and slots. Two questions at most, the
right operand first exactly when `RightFirst`, each in the state the one before left. The first
answer other than `NotImplemented`, or the first exception, is the result and ends it. Without
one, `==` and `!=` compare the identity, and the four orderings raise the `TypeError` naming
both types (as they are then), each name cut at 100 bytes. -/
def DoRichcompareSpec (F : ∀ {σ α : Type} [DecidableEq α], World σ α → σ → Ref α → Ref α → CmpOp → Res σ α (Ref α)) : Prop :=
  ∀ (σ α : Type) [DecidableEq α] (w : World σ α) (s : σ) (v u : Ref α) (op : CmpOp),
    (RightFirst w s v u → TwoQuestions w s v u op .right .left (F w s v u op)) ∧
    (¬ RightFirst w s v u → TwoQuestions w s v u op .left .right (F w s v u op))

def DoRichcompareAny : Prop := DoRichcompareSpec doRichcompare

theorem twoQuestions_unique {σ α : Type} {w : World σ α} {s : σ} {v u : Ref α} {op : CmpOp}
    {a b : Side} {x y : Res σ α (Ref α)} (hx : TwoQuestions w s v u op a b x)
    (hy : TwoQuestions w s v u op a b y) : x = y := by
  rcases h1 : ask w v u op s a with ⟨s1, _ | r⟩
  · rcases h2 : ask w v u op s1 b with ⟨s2, _ | r⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := (hx.2 _ h1).2 _ h2
      obtain ⟨b1, b2, b3, b4, b5⟩ := (hy.2 _ h1).2 _ h2
      by_cases e : op = .eq
      · by_cases i : v = u
        · rw [a1 e i, b1 e i]
        · rw [a2 e i, b2 e i]
      · by_cases n : op = .ne
        · by_cases i : v = u
          · rw [a3 n i, b3 n i]
          · rw [a4 n i, b4 n i]
        · rw [a5 e n, b5 e n]
    · rw [(hx.2 _ h1).1 _ _ h2, (hy.2 _ h1).1 _ _ h2]
  · rw [hx.1 _ _ h1, hy.1 _ _ h1]

/-- The mirror as two questions. -/
def twoQ {σ α : Type} [DecidableEq α] (w : World σ α) (s : σ) (v u : Ref α) (op : CmpOp)
    (a b : Side) : Res σ α (Ref α) :=
  match ask w v u op s a with
  | (s, some r) => (s, r)
  | (s, .none) =>
    match ask w v u op s b with
    | (s, some r) => (s, r)
    | (s, .none) =>
      match op with
      | .eq => (s, .ok (.bool (v = u)))
      | .ne => (s, .ok (.bool (v ≠ u)))
      | op => (s, .error (typeErr s!"'{op.str}' not supported between instances of '{trunc 100 (w.tpName s (w.typeOf s v))}' and '{trunc 100 (w.tpName s (w.typeOf s u))}'"))

theorem twoQ_spec {σ α : Type} [DecidableEq α] (w : World σ α) (s : σ) (v u : Ref α) (op : CmpOp)
    (a b : Side) : TwoQuestions w s v u op a b (twoQ w s v u op a b) := by
  refine ⟨fun s1 r h => by simp [twoQ, h], fun s1 h => ⟨fun s2 r h' => by simp [twoQ, h, h'], fun s2 h' => ?_⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl rfl; simp [twoQ, h, h']
  · rintro rfl e; simp [twoQ, h, h', e]
  · rintro rfl rfl; simp [twoQ, h, h']
  · rintro rfl e; simp [twoQ, h, h', e]
  · intro e n; cases op <;> simp_all [twoQ, typeErr]

theorem doRichcompare_twoQ {σ α : Type} [DecidableEq α] (w : World σ α) (s : σ) (v u : Ref α)
    (op : CmpOp) :
    (RightFirst w s v u → doRichcompare w s v u op = twoQ w s v u op .right .left) ∧
    (¬ RightFirst w s v u → doRichcompare w s v u op = twoQ w s v u op .left .right) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp h3
    unfold doRichcompare twoQ ask ask.verdict
    simp only [hf, ite_eq_left (And.intro h1 h2)]
    rcases e : f s u v op.swapped with ⟨t, x | _ | b | _ | a⟩ <;> try rfl
    simp only []
    cases g : w.tpRichcompare t (w.typeOf t v) with
    | none => rfl
    | some k =>
      simp only []
      rcases e : k t v u op with ⟨t, x | _ | b | _ | a⟩ <;> rfl
  · intro h
    by_cases c : w.typeOf s v ≠ w.typeOf s u ∧ w.isSubtype s (w.typeOf s u) (w.typeOf s v) = true
    · cases g : w.tpRichcompare s (w.typeOf s u) with
      | some f => exact absurd ⟨c.1, c.2, by simp [g]⟩ h
      | none =>
        unfold doRichcompare twoQ
        simp only [ite_eq_left c, g, ask, ask.verdict]
        cases g1 : w.tpRichcompare s (w.typeOf s v) with
        | none => simp only [g, Bool.false_eq_true, ite_false]; rfl
        | some f =>
          simp only []
          rcases e : f s v u op with ⟨t, x | _ | b | _ | a⟩ <;> try rfl
          simp only [Bool.false_eq_true, ite_false]
          cases g : w.tpRichcompare t (w.typeOf t u) with
          | none => rfl
          | some k =>
            simp only []
            rcases e : k t u v op.swapped with ⟨t, x | _ | b | _ | a⟩ <;> rfl
    · unfold doRichcompare twoQ
      simp only [ite_eq_right c, ask, ask.verdict]
      cases g1 : w.tpRichcompare s (w.typeOf s v) with
      | none =>
        simp only [Bool.false_eq_true, ite_false]
        cases g : w.tpRichcompare s (w.typeOf s u) with
        | none => rfl
        | some k =>
          simp only []
          rcases e : k s u v op.swapped with ⟨t, x | _ | b | _ | a⟩ <;> rfl
      | some f =>
        simp only []
        rcases e : f s v u op with ⟨t, x | _ | b | _ | a⟩ <;> try rfl
        simp only [Bool.false_eq_true, ite_false]
        cases g : w.tpRichcompare t (w.typeOf t u) with
        | none => rfl
        | some k =>
          simp only []
          rcases e : k t u v op.swapped with ⟨t, x | _ | b | _ | a⟩ <;> rfl

theorem doRichcompareAny_proven : DoRichcompareAny := by
  intro σ α _ w s v u op
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (doRichcompare_twoQ w s v u op).1 h
    simp only [this]; exact twoQ_spec w s v u op _ _
  · have := (doRichcompare_twoQ w s v u op).2 h
    simp only [this]; exact twoQ_spec w s v u op _ _

/-- The specification fixes the function. -/
theorem doRichcompare_unique {F : ∀ {σ α : Type} [DecidableEq α], World σ α → σ → Ref α → Ref α → CmpOp → Res σ α (Ref α)}
    (hF : DoRichcompareSpec F) {σ α : Type} [DecidableEq α] (w : World σ α) (s : σ) (v u : Ref α)
    (op : CmpOp) : F w s v u op = doRichcompare w s v u op := by
  by_cases h : RightFirst w s v u
  · exact twoQuestions_unique ((hF σ α w s v u op).1 h) ((doRichcompareAny_proven σ α w s v u op).1 h)
  · exact twoQuestions_unique ((hF σ α w s v u op).2 h) ((doRichcompareAny_proven σ α w s v u op).2 h)

/-! ## `PyObject_RichCompare`, `PyObject_IsTrue`, `PyObject_RichCompareBool` -/

/-- `PyObject_RichCompare(v, u, op)`: a `NULL` operand gives `SystemError` with the file and line
of the check, unless an exception is set already, which then stays; past the C stack's limit it
raises the `RecursionError`; else it is `do_richcompare(v, u, op)`, value, exception and state. -/
def RichCompareSpec (F : ∀ {σ α : Type} [DecidableEq α], World σ α → σ → Option (Exn α) →
    Option (Ref α) → Option (Ref α) → CmpOp → Res σ α (Ref α)) : Prop :=
  ∀ (σ α : Type) [DecidableEq α] (w : World σ α) (s : σ) (op : CmpOp),
    (∀ v u, v = none ∨ u = none →
      (∀ x, F w s (some x) v u op = (s, .error x)) ∧
      F w s none v u op =
        (s, .error { cls := "SystemError", msg := s!"{w.file}:1107: bad argument to internal function" })) ∧
    ∀ (p : Option (Exn α)) (v u : Ref α),
      (∀ kb, w.stack s = some kb → F w s p (some v) (some u) op =
        (s, .error { cls := "RecursionError", msg := s!"Stack overflow (used {kb} kB) in comparison" })) ∧
      (w.stack s = none → F w s p (some v) (some u) op = doRichcompare w s v u op)

def ObjectRichCompareAny : Prop := RichCompareSpec pyObjectRichCompare

/-- The answer `out` of a truth test that ends with the slot `f`: `f` is called once, its
exception is passed on, and its number counts as true when it is positive. -/
def AsksSlot {σ α : Type} (f : σ → Ref α → Res σ α Nat) (s : σ) (v : Ref α) (out : Res σ α Bool) : Prop :=
  (∀ s1 x, f s v = (s1, .error x) → out = (s1, .error x)) ∧
  (∀ s1, f s v = (s1, .ok 0) → out = (s1, .ok false)) ∧
  (∀ s1 n, f s v = (s1, .ok (n + 1)) → out = (s1, .ok true))

/-- `PyObject_IsTrue(v)` for every object: `True` is true, `False` and `None` are false, with no
slot looked at; any other object is decided by the first slot its type has among `nb_bool`,
`mp_length` and `sq_length`, and no other slot is asked, not even when that one raises; an object
with none of them is true. -/
def IsTrueSpec (F : ∀ {σ α : Type}, World σ α → σ → Ref α → Res σ α Bool) : Prop :=
  ∀ (σ α : Type) (w : World σ α) (s : σ),
    F w s (.bool true) = (s, .ok true) ∧ F w s (.bool false) = (s, .ok false) ∧
    F w s .none = (s, .ok false) ∧
    ∀ v, v ≠ .bool true → v ≠ .bool false → v ≠ .none →
      (∀ f, w.nbBool s (w.typeOf s v) = some f → AsksSlot f s v (F w s v)) ∧
      (w.nbBool s (w.typeOf s v) = none →
        (∀ f, w.mpLength s (w.typeOf s v) = some f → AsksSlot f s v (F w s v)) ∧
        (w.mpLength s (w.typeOf s v) = none →
          (∀ f, w.sqLength s (w.typeOf s v) = some f → AsksSlot f s v (F w s v)) ∧
          (w.sqLength s (w.typeOf s v) = none → F w s v = (s, .ok true))))

def ObjectIsTrueAny : Prop := IsTrueSpec pyObjectIsTrue

/-- `PyObject_RichCompareBool(v, u, op)`: one object with itself is equal and not unequal, with
no slot called. Otherwise (the four orderings of an object with itself included) it is the truth
of what `PyObject_RichCompare` returns: its exception is passed on, `True` and `False` are read
directly, and any other object is given to `PyObject_IsTrue`, whose exception is passed on. -/
def RichCompareBoolSpec (F : ∀ {σ α : Type} [DecidableEq α], World σ α → σ → Option (Exn α) →
    Option (Ref α) → Option (Ref α) → CmpOp → Res σ α Bool) : Prop :=
  ∀ (σ α : Type) [DecidableEq α] (w : World σ α) (s : σ) (p : Option (Exn α)) (v u : Option (Ref α)),
    (v = u → F w s p v u .eq = (s, .ok true) ∧ F w s p v u .ne = (s, .ok false)) ∧
    ∀ op, ¬ (v = u ∧ (op = .eq ∨ op = .ne)) →
      (∀ s1 x, pyObjectRichCompare w s p v u op = (s1, .error x) → F w s p v u op = (s1, .error x)) ∧
      (∀ s1 b, pyObjectRichCompare w s p v u op = (s1, .ok (.bool b)) → F w s p v u op = (s1, .ok b)) ∧
      (∀ s1 r, pyObjectRichCompare w s p v u op = (s1, .ok r) → (∀ b, r ≠ .bool b) →
        F w s p v u op = pyObjectIsTrue w s1 r)

def ObjectRichCompareBoolAny : Prop := RichCompareBoolSpec pyObjectRichCompareBool

theorem objectRichCompareAny_proven : ObjectRichCompareAny := by
  intro σ α _ w s op
  refine ⟨?_, ?_⟩
  · intro v u h
    cases v <;> cases u <;> simp_all [pyObjectRichCompare]
  · intro p v u
    refine ⟨?_, ?_⟩
    · intro kb h; simp only [pyObjectRichCompare, h, stackErr, String.append_assoc]; rfl
    · intro h; simp only [pyObjectRichCompare, h]

theorem objectIsTrueAny_proven : ObjectIsTrueAny := by
  intro σ α w s
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro v h1 h2 h3
  have hv : (∃ a, v = .obj a) ∨ v = .notImpl := by
    cases v with
    | none => exact absurd rfl h3
    | bool b => cases b <;> simp_all
    | notImpl => exact .inr rfl
    | obj a => exact .inl ⟨a, rfl⟩
  have ak : ∀ f : σ → Ref α → Res σ α Nat, AsksSlot f s v (match f s v with
      | (s, .error x) => (s, .error x)
      | (s, .ok n) => (s, .ok (decide (n > 0)))) := by
    intro f
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all
  rcases hv with ⟨a, rfl⟩ | rfl <;>
  · refine ⟨?_, fun hb => ⟨?_, fun hm => ⟨?_, fun hq => ?_⟩⟩⟩
    · intro f hf; simp only [pyObjectIsTrue, hf]; exact ak f
    · intro f hf; simp only [pyObjectIsTrue, hb, hf]; exact ak f
    · intro f hf; simp only [pyObjectIsTrue, hb, hm, hf]; exact ak f
    · simp only [pyObjectIsTrue, hb, hm, hq]

theorem objectRichCompareBoolAny_proven : ObjectRichCompareBoolAny := by
  intro σ α _ w s p v u
  refine ⟨fun h => by simp [pyObjectRichCompareBool, h], fun op h => ?_⟩
  have e : pyObjectRichCompareBool w s p v u op =
      truthOfCompare w (pyObjectRichCompare w s p v u op) := by
    unfold pyObjectRichCompareBool
    by_cases i : v = u
    · rw [ite_eq_left i]
      cases op
      case eq => exact absurd ⟨i, .inl rfl⟩ h
      case ne => exact absurd ⟨i, .inr rfl⟩ h
      all_goals rfl
    · rw [ite_eq_right i]
  simp only [e]
  refine ⟨fun s1 x h => by simp [truthOfCompare, h], fun s1 b h => by simp [truthOfCompare, h], fun s1 r h hr => ?_⟩
  rw [h]
  cases r <;> simp_all [truthOfCompare]

theorem richCompare_unique {F : ∀ {σ α : Type} [DecidableEq α], World σ α → σ → Option (Exn α) →
    Option (Ref α) → Option (Ref α) → CmpOp → Res σ α (Ref α)} (hF : RichCompareSpec F)
    {σ α : Type} [DecidableEq α] (w : World σ α) (s : σ) (p : Option (Exn α))
    (v u : Option (Ref α)) (op : CmpOp) : F w s p v u op = pyObjectRichCompare w s p v u op := by
  have a := hF σ α w s op
  have b := objectRichCompareAny_proven σ α w s op
  by_cases h : v = none ∨ u = none
  · cases p with
    | none => exact ((a.1 v u h).2).trans ((b.1 v u h).2).symm
    | some x => exact ((a.1 v u h).1 x).trans ((b.1 v u h).1 x).symm
  · cases v with
    | none => simp at h
    | some v =>
      cases u with
      | none => simp at h
      | some u =>
        cases hk : w.stack s with
        | none => exact ((a.2 p v u).2 hk).trans ((b.2 p v u).2 hk).symm
        | some kb => exact ((a.2 p v u).1 kb hk).trans ((b.2 p v u).1 kb hk).symm

theorem asksSlot_unique {σ α : Type} {f : σ → Ref α → Res σ α Nat} {s : σ} {v : Ref α}
    {x y : Res σ α Bool} (hx : AsksSlot f s v x) (hy : AsksSlot f s v y) : x = y := by
  rcases h : f s v with ⟨s1, e | _ | n⟩
  · rw [hx.1 _ _ h, hy.1 _ _ h]
  · rw [hx.2.1 _ h, hy.2.1 _ h]
  · rw [hx.2.2 _ _ h, hy.2.2 _ _ h]

theorem isTrue_unique {F : ∀ {σ α : Type}, World σ α → σ → Ref α → Res σ α Bool} (hF : IsTrueSpec F)
    {σ α : Type} (w : World σ α) (s : σ) (v : Ref α) : F w s v = pyObjectIsTrue w s v := by
  obtain ⟨a1, a2, a3, a⟩ := hF σ α w s
  obtain ⟨b1, b2, b3, b⟩ := objectIsTrueAny_proven σ α w s
  by_cases h1 : v = .bool true
  · subst h1; exact a1.trans b1.symm
  by_cases h2 : v = .bool false
  · subst h2; exact a2.trans b2.symm
  by_cases h3 : v = .none
  · subst h3; exact a3.trans b3.symm
  have a := a v h1 h2 h3
  have b := b v h1 h2 h3
  cases hb : w.nbBool s (w.typeOf s v) with
  | some f => exact asksSlot_unique (a.1 f hb) (b.1 f hb)
  | none =>
    have a := a.2 hb
    have b := b.2 hb
    cases hm : w.mpLength s (w.typeOf s v) with
    | some f => exact asksSlot_unique (a.1 f hm) (b.1 f hm)
    | none =>
      have a := a.2 hm
      have b := b.2 hm
      cases hq : w.sqLength s (w.typeOf s v) with
      | some f => exact asksSlot_unique (a.1 f hq) (b.1 f hq)
      | none => exact (a.2 hq).trans (b.2 hq).symm

theorem richCompareBool_unique {F : ∀ {σ α : Type} [DecidableEq α], World σ α → σ → Option (Exn α) →
    Option (Ref α) → Option (Ref α) → CmpOp → Res σ α Bool} (hF : RichCompareBoolSpec F)
    {σ α : Type} [DecidableEq α] (w : World σ α) (s : σ) (p : Option (Exn α))
    (v u : Option (Ref α)) (op : CmpOp) :
    F w s p v u op = pyObjectRichCompareBool w s p v u op := by
  have a := hF σ α w s p v u
  have b := objectRichCompareBoolAny_proven σ α w s p v u
  by_cases h : v = u ∧ (op = .eq ∨ op = .ne)
  · obtain ⟨i, rfl | rfl⟩ := h
    · exact ((a.1 i).1).trans ((b.1 i).1).symm
    · exact ((a.1 i).2).trans ((b.1 i).2).symm
  · have a := a.2 op h
    have b := b.2 op h
    rcases hr : pyObjectRichCompare w s p v u op with ⟨s1, x | r⟩
    · exact (a.1 _ _ hr).trans (b.1 _ _ hr).symm
    · by_cases hb : ∃ b, r = .bool b
      · obtain ⟨c, rfl⟩ := hb
        exact (a.2.1 _ _ hr).trans (b.2.1 _ _ hr).symm
      · have hb' : ∀ b, r ≠ .bool b := fun b e => hb ⟨b, e⟩
        exact (a.2.2 _ _ hr hb').trans (b.2.2 _ _ hr hb').symm

end PyLean.TypeObj.ObjProto
