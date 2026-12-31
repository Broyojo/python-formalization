import PyLean.CoreLibs.Oat.Proofs

/-! What the laws of Oat mean for a program -/

namespace PyLean.CoreLibs.Oat

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

/-- An object with a dict of its own: `get s v n` is what v has under the name n. Storing puts it there and leaves the rest, and deleting takes it away. Deleting what is not there is a KeyError, as from a dict, or the AttributeError with the name and the object itself, as _PyObject_StoreInstanceAttribute() makes it for values in the object (Objects/dictobject.c:7453-7459). -/
structure Plain {O E S : Type} (W : World O E S) (get : S → O → List Nat → Option O) (Ok : S → O → Prop) : Prop where
  usual : ∀ s v, Ok s v → W.isReady (W.typeOf v s) s = true ∧ W.inlineValues (W.typeOf v s) s = true
  store : ∀ s v name x, Ok s v → ∃ s', W.storeInline v name (some x) s = (.ok (), s') ∧ Ok s' v ∧ ∀ n, get s' v n = if n = W.chars name s then some x else get s v n
  drop : ∀ s v name x, Ok s v → get s v (W.chars name s) = some x → ∃ s', W.storeInline v name none s = (.ok (), s') ∧ Ok s' v ∧ ∀ n, get s' v n = if n = W.chars name s then none else get s v n
  absent : ∀ s v name, Ok s v → get s v (W.chars name s) = none → ∃ e s', W.storeInline v name none s = (.error e, s') ∧ (∀ n, get s' v n = get s v n) ∧ (W.keyErr e s' = true ∨ W.keyErr e s' = false ∧ MissingAt (β := Unit) W (W.typeOf v s) v name "'" s (.error (.out e), s'))

structure Deep (F : Fns) : Prop where
  /-- A name that the class does not have: `x.a = v` stores v and changes no other attribute, `del x.a` takes it away, and without it is the AttributeError "'C' object has no attribute 'a'" with the name and the object. -/
  kept : ∀ {O E S : Type} (W : World O E S) get Ok, Plain W get Ok → ∀ v name s, Ok s v → W.isStr name s = true → W.lookup (W.typeOf v s) name s = (none, s) →
    (∀ x, ∃ s', Gives (F.genericSet W v name (some x)) s (.ok (), s') ∧ Ok s' v ∧ ∀ n, get s' v n = if n = W.chars name s then some x else get s v n) ∧
    (∀ x, get s v (W.chars name s) = some x → ∃ s', Gives (F.genericSet W v name none) s (.ok (), s') ∧ Ok s' v ∧ ∀ n, get s' v n = if n = W.chars name s then none else get s v n) ∧
    (get s v (W.chars name s) = none → ∃ s', (∀ n, get s' v n = get s v n) ∧ ∀ y, MissingAt W (W.typeOf v s) v name "'" s' y ↔ Gives (F.genericSet W v name none) s y)
  /-- PyObject_HasAttr() answers what PyObject_HasAttrWithError() answers, and False where this raises. -/
  quiet : ∀ {O E S : Type} (W : World O E S) v name s, (∀ b t, Gives (F.hasE W v name) s (.ok b, t) → Gives (F.has W v name) s (.ok b, t)) ∧ ∀ e t, Gives (F.hasE W v name) s (.error e, t) → ∃ m, Gives (F.has W v name) s (.ok false, W.unraisable e m t)
  quietString : ∀ {O E S : Type} (W : World O E S) v name s, (∀ b t, Gives (F.hasStringE W v name) s (.ok b, t) → Gives (F.hasString W v name) s (.ok b, t)) ∧ ∀ e t, Gives (F.hasStringE W v name) s (.error e, t) → ∃ m, Gives (F.hasString W v name) s (.ok false, W.unraisable e m t)
  /-- An AttributeError without a name gets the name and the object, and it is the same exception. -/
  same : ∀ {O E S : Type} (W : World O E S) v name e s s1 s2, W.attrErr e s = true → W.errName e s = none → W.errObj e s = none → W.setErr e "name" name s = (.ok (), s1) → W.setErr e "obj" v s1 = (.ok (), s2) → Gives (F.context W v name e) s (.ok (false, e), s2)
  /-- The place of the dict is one for a pointer, when the object and tp_dictoffset are. -/
  aligned : ∀ {O E S : Type} (W : World O E S) v s p, W.addr v % 8 = 0 → W.dictOffset (W.typeOf v s) s % 8 = 0 → F.dictPtr W v s = some p → p % 8 = 0

theorem deep : Deep fns where
  kept W get Ok P v name s ok str l := by
    obtain ⟨r, i⟩ := P.usual s v ok
    have key (x : Option _) (y) : StoredAt W (W.typeOf v s) v name (W.storeInline v name x s) y ↔ Gives (genericSetDict_ W v name x none) s y := by
      refine Iff.trans ?_ genericSet_iff
      have st : StoreAt W (W.typeOf v s) v name x none none s y ↔ StoredAt W (W.typeOf v s) v name (W.storeInline v name x s) y :=
        ⟨fun h => (h.1 rfl).1 i, fun h => ⟨fun _ => ⟨fun _ => h, fun q => (by rw [i] at q; cases q)⟩, nofun⟩⟩
      constructor
      · intro h
        refine ⟨fun q => (by rw [str] at q; cases q), fun _ tp e => ?_⟩
        subst e
        refine ⟨fun _ => ?_, fun q => (by rw [r] at q; cases q)⟩
        intro d t e
        rw [l] at e; cases e
        exact ⟨fun _ => st.2 h, nofun⟩
      · intro h
        exact st.1 (((h.2 str _ rfl).1 r _ _ l).1 rfl)
    refine ⟨fun x => ?_, fun x g => ?_, fun g => ?_⟩
    · obtain ⟨s', a, b, c⟩ := P.store s v name x ok
      exact ⟨s', (key _ _).1 (by rw [a]; exact rfl), b, c⟩
    · obtain ⟨s', a, b, c⟩ := P.drop s v name x ok g
      exact ⟨s', (key _ _).1 (by rw [a]; exact rfl), b, c⟩
    · obtain ⟨e, s', a, c, k | ⟨k, m⟩⟩ := P.absent s v name ok g
      · refine ⟨s', c, fun y => Iff.trans ?_ (key _ _)⟩
        rw [a]
        exact ⟨fun h => ⟨fun _ => h, fun q => (by rw [k] at q; cases q)⟩, fun h => h.1 k⟩
      · refine ⟨s, fun _ => rfl, fun y => Iff.trans ?_ (key _ _)⟩
        rw [a]
        have one : ∀ {y}, MissingAt W (W.typeOf v s) v name "'" s y → y = (.error (.out e), s') := fun h => gives_one (missing_iff.1 h) (missing_iff.1 m)
        exact ⟨fun h => ⟨fun q => (by rw [k] at q; cases q), fun _ => one h⟩, fun h => by rw [h.2 k]; exact m⟩
  quiet _ _ _ _ := ⟨fun _ _ h => (quiet_run h).2 rfl, fun _ _ h => ⟨_, (quiet_run h).2 rfl⟩⟩
  quietString _ _ _ _ := ⟨fun _ _ h => (quiet_run h).2 rfl, fun _ _ h => ⟨_, (quiet_run h).2 rfl⟩⟩
  same W v name e s s1 s2 a b c d f := (law.context W v name e s _).1 ⟨fun q => (q.elim (fun q => by rw [a] at q; cases q) fun q => q.elim (absurd b) (absurd c)), fun _ _ _ => (by rw [d]; show Try (W.setErr e "obj" v s1) _ _; rw [f]; exact rfl)⟩
  aligned W v s p a o h := by
    have l := (law.dictPtr W v s (some p)).2 h.symm _ _ rfl rfl
    rcases Int.lt_trichotomy (W.dictOffset (W.typeOf v s) s) 0 with q | q | q
    · generalize hu : W.basicSize (W.typeOf v s) s + ((W.size v s).natAbs : Int) * W.itemSize (W.typeOf v s) s = u at l
      have := Option.some.inj (l.2.2 q (u + 7 - (u + 7) % 8) u rfl (by omega) (by omega) (by omega))
      omega
    · cases l.1 q
    · have := Option.some.inj (l.2.1 q); omega
end PyLean.CoreLibs.Oat
