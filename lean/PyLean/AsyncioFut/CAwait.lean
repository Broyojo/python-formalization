import PyLean.AsyncioFut.CValIter

/-!
# Who awaits a C future (`Modules/_asynciomodule.c:553-626, 1338-1360, 4162-4208`)

`fut_awaited_by` is `NULL`, one future or a set of futures, with a flag for the set. Futures have numbers; two are equal only if they are one
object. `hash` is `hash(f)` of a future: any function on the whole state, that may raise and call these functions first.
-/

namespace PyLean.AsyncioFut.CVal

open PyLean.AsyncioFut.Val (Status Ctx Exn Obj M pure_run bind_run)

section
variable {L V Fn R : Type}

/-- `x` in a set, once. -/
def insertNew (x : Nat) (l : List Nat) : List Nat := if x ∈ l then l else l ++ [x]

/-- The error of `PySet_Add(set, x)` for a set `x` (Objects/setobject.c, `set_unhashable_type`). -/
def setInSet : String := "cannot use 'set' as a set element (unhashable type: 'set')"

/-- `future_awaited_by_add` (`:553-593`). -/
def awaitedAdd (hash : Nat → C L V Fn R Unit) (thing : Nat) : C L V Fn R Unit := do
  let f := (← get).fut
  match f.awBy with
  | none => modFut fun f => { f with awBy := some (.inl thing) }
  | some _ =>
    if f.awSet then
      hash thing
      modFut fun f => { f with awBy := f.awBy.map (Sum.map id (insertNew thing)) }
    else
      hash thing
      match (← get).fut.awBy with
      | some (.inl x) => do
        hash x
        modFut fun f => { f with awBy := some (.inr (insertNew x [thing])), awSet := true }
      | some (.inr _) => raiseNew "TypeError" setInSet
      | none => raiseNew "<undefined>" "PySet_Add(set, NULL)"

/-- `future_awaited_by_discard` (`:595-626`). -/
def awaitedDiscard (hash : Nat → C L V Fn R Unit) (thing : Nat) : C L V Fn R Unit := do
  let f := (← get).fut
  match f.awBy with
  | none => pure ()
  | some b =>
    if b = .inl thing then modFut fun f => { f with awBy := none }
    else if f.awSet then
      hash thing
      modFut fun f => { f with awBy := f.awBy.map (Sum.map id (·.erase thing)) }
    else pure ()

/-- `_asyncio_Future__asyncio_awaited_by_get_impl` (`:1338-1360`): `None`, or the elements of a new frozenset. -/
def awaitedGet (hash : Nat → C L V Fn R Unit) : C L V Fn R (Option (List Nat)) := do
  let f := (← get).fut
  match f.awBy with
  | none => return none
  | some b =>
    if f.awSet then return some (match b with | .inr l => l | .inl x => [x])
    else match b with
      | .inl x => do hash x; return some [x]
      | .inr _ => raiseNew "TypeError" setInSet

/-- `_asyncio_future_add_to_awaited_by_impl` (`:4162-4179`) and `_asyncio_future_discard_from_awaited_by_impl` (`:4189-4208`): `fut` and `waiter`
say whether `TaskOrFuture_Check` holds, and `waiter` which future it is. The state is that of `fut`, if it is a future. -/
def addToAwaitedBy (hash : Nat → C L V Fn R Unit) (fut : Bool) (waiter : Option Nat) : C L V Fn R Unit :=
  match fut, waiter with
  | true, some w => awaitedAdd hash w
  | _, _ => pure ()
def discardFromAwaitedBy (hash : Nat → C L V Fn R Unit) (fut : Bool) (waiter : Option Nat) : C L V Fn R Unit :=
  match fut, waiter with
  | true, some w => awaitedDiscard hash w
  | _, _ => pure ()

/-- The futures that await this one. -/
def Fut.waiters (f : Fut L V Fn) : List Nat :=
  match f.awBy with
  | none => []
  | some (.inl x) => [x]
  | some (.inr l) => l

/-- What `Future()` and these functions keep: the flag is there exactly for a set. -/
def Fut.awOk (f : Fut L V Fn) : Prop :=
  match f.awBy with
  | none | some (.inl _) => f.awSet = false
  | some (.inr l) => f.awSet = true ∧ l.Nodup

/-- **The functions for hashes that behave**: `future_add_to_awaited_by(fut, w)` makes `w` one that awaits `fut`, once, and the others stay;
`future_discard_from_awaited_by(fut, w)` takes it away, and is no error if it is not there; the attribute is `None` for a
future that never had two and has none now, else a frozenset of them all. Only this field changes. Arguments that are no futures
do nothing.

**For any hash** the exception of `hash(w)` goes on: with nothing changed if there is one, and none is asked of the first one that awaits
the future, nor by a discard of the only one. -/
def AwaitedOf (add dis : (Nat → C L V Fn R Unit) → Bool → Option Nat → C L V Fn R Unit) (attr : (Nat → C L V Fn R Unit) → C L V Fn R (Option (List Nat))) : Prop :=
  (∀ (hash : Nat → C L V Fn R Unit) (s : St L V Fn R) (w : Nat), (∀ x, hash x s = (s, .ok ())) → s.fut.awOk →
    (∃ b flag, let s' := s.to { s.fut with awBy := b, awSet := flag }
      add hash true (some w) s = (s', .ok ()) ∧ s'.fut.awOk ∧ b ≠ none ∧ ∀ x, x ∈ s'.fut.waiters ↔ x = w ∨ x ∈ s.fut.waiters) ∧
    (∃ b, dis hash true (some w) s = (s.to { s.fut with awBy := b }, .ok ()) ∧ (s.to { s.fut with awBy := b }).fut.awOk ∧
      ∀ x, x ∈ (s.to { s.fut with awBy := b }).fut.waiters ↔ x ≠ w ∧ x ∈ s.fut.waiters) ∧
    attr hash s = (s, .ok (if s.fut.awBy = none then none else some s.fut.waiters))) ∧
  (∀ (hash : Nat → C L V Fn R Unit) (s : St L V Fn R) (w : Nat),
    (s.fut.awBy = none → add hash true (some w) s = (s.to { s.fut with awBy := some (.inl w) }, .ok ()) ∧ dis hash true (some w) s = (s, .ok ()) ∧
      attr hash s = (s, .ok none)) ∧
    (s.fut.awBy = some (.inl w) → dis hash true (some w) s = (s.to { s.fut with awBy := none }, .ok ())) ∧
    ∀ s1 e, hash w s = (s1, .error e) →
      (s.fut.awBy ≠ none → add hash true (some w) s = (s1, .error e)) ∧
      ((∃ l, s.fut.awBy = some (.inr l)) → s.fut.awSet = true → dis hash true (some w) s = (s1, .error e)) ∧
      (s.fut.awBy = some (.inl w) → s.fut.awSet = false → attr hash s = (s1, .error e))) ∧
  (∀ (hash : Nat → C L V Fn R Unit) (s s1 : St L V Fn R) (w : Nat), s.fut.awBy ≠ none → s.fut.awSet = false → hash w s = (s1, .ok ()) →
    (∀ x s2 e, s1.fut.awBy = some (.inl x) → hash x s1 = (s2, .error e) → add hash true (some w) s = (s2, .error e)) ∧
    (∀ x s2, s1.fut.awBy = some (.inl x) → hash x s1 = (s2, .ok ()) →
      add hash true (some w) s = (s2.to { s2.fut with awBy := some (.inr (if x = w then [w] else [w, x])), awSet := true }, .ok ())) ∧
    ∀ l, s1.fut.awBy = some (.inr l) → add hash true (some w) s = raised s1 "TypeError" "cannot use 'set' as a set element (unhashable type: 'set')") ∧
  (∀ (hash : Nat → C L V Fn R Unit) (s : St L V Fn R) (l : List Nat), s.fut.awBy = some (.inr l) → s.fut.awSet = false →
    attr hash s = raised s "TypeError" "cannot use 'set' as a set element (unhashable type: 'set')") ∧
  ∀ (hash : Nat → C L V Fn R Unit) (s : St L V Fn R) (f : Bool) (w : Option Nat), f = false ∨ w = none →
    add hash f w s = (s, .ok ()) ∧ dis hash f w s = (s, .ok ())

theorem mem_insertNew (x y : Nat) (l : List Nat) : x ∈ insertNew y l ↔ x = y ∨ x ∈ l := by
  unfold insertNew; split
  · constructor
    · exact .inr
    · rintro (rfl | h) <;> assumption
  · simp [or_comm]
theorem nodup_insertNew (y : Nat) (l : List Nat) (h : l.Nodup) : (insertNew y l).Nodup := by
  unfold insertNew; split
  · exact h
  · rename_i hy
    rw [List.nodup_append]; exact ⟨h, by simp, by intro a ha b hb; simp at hb; subst hb; rintro rfl; exact hy ha⟩

theorem awaited_spec : AwaitedOf (L := L) (V := V) (Fn := Fn) (R := R) addToAwaitedBy discardFromAwaitedBy awaitedGet := by
  refine ⟨fun hash s w hh hk => ⟨?_, ?_, ?_⟩, fun hash s w => ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ?_, fun s1 e he => ⟨fun h => ?_, fun h hf => ?_, fun h hf => ?_⟩⟩,
    fun hash s s1 w h hf hh => ⟨fun x s2 e h1 he => ?_, fun x s2 h1 he => ?_, fun l h1 => ?_⟩, fun hash s l h hf => ?_, fun hash s f w h => ?_⟩
  · unfold Fut.awOk at hk
    cases hb : s.fut.awBy with
    | none =>
      rw [hb] at hk
      exact ⟨some (.inl w), false, by simp [addToAwaitedBy, awaitedAdd, bind_run, hb, St.to, ← hk], by simp [Fut.awOk, St.to], by simp,
        by simp [Fut.waiters, St.to, hb]⟩
    | some b => cases b with
      | inl y =>
        rw [hb] at hk
        exact ⟨some (.inr (insertNew y [w])), true, by simp [addToAwaitedBy, awaitedAdd, bind_run, hb, hk, hh, St.to],
          ⟨rfl, nodup_insertNew _ _ (by simp)⟩, by simp, by intro x; simp [Fut.waiters, St.to, hb, mem_insertNew, or_comm]⟩
      | inr l =>
        rw [hb] at hk
        exact ⟨some (.inr (insertNew w l)), true, by simp [addToAwaitedBy, awaitedAdd, bind_run, hb, hk.1, hh, St.to, Sum.map],
          ⟨rfl, nodup_insertNew _ _ hk.2⟩, by simp, by intro x; simp [Fut.waiters, St.to, hb, mem_insertNew]⟩
  · unfold Fut.awOk at hk
    cases hb : s.fut.awBy with
    | none =>
      rw [hb] at hk
      refine ⟨none, ?_, by simp [Fut.awOk, St.to, hk], by simp [Fut.waiters, St.to, hb]⟩
      simp only [discardFromAwaitedBy, awaitedDiscard, bind_run, get_run, hb, pure_run, St.to]
      rw [← hb]
    | some b => cases b with
      | inl y =>
        rw [hb] at hk
        by_cases hy : y = w
        · subst hy
          exact ⟨none, by simp [discardFromAwaitedBy, awaitedDiscard, bind_run, hb, St.to], by simp [Fut.awOk, St.to, hk], by
            simp [Fut.waiters, St.to, hb]⟩
        · refine ⟨some (.inl y), ?_, by simp [Fut.awOk, St.to, hk], by
            intro x; simp only [Fut.waiters, St.to, hb, List.mem_singleton]; constructor
            · rintro rfl; exact ⟨hy, rfl⟩
            · exact (·.2)⟩
          simp only [discardFromAwaitedBy, awaitedDiscard, bind_run, get_run, hb, Sum.inl.injEq, hy, ite_false, hk, Bool.false_eq_true, pure_run, St.to]
          rw [← hb, ← hk]
      | inr l =>
        rw [hb] at hk
        exact ⟨some (.inr (l.erase w)), by simp [discardFromAwaitedBy, awaitedDiscard, bind_run, hb, hk.1, hh, St.to, Sum.map],
          ⟨hk.1, hk.2.erase _⟩, by intro x; simp [Fut.waiters, St.to, hb, hk.2.mem_erase_iff]⟩
  · unfold Fut.awOk at hk
    cases hb : s.fut.awBy with
    | none => simp [awaitedGet, bind_run, hb]
    | some b => cases b <;> rw [hb] at hk <;> simp [awaitedGet, bind_run, hb, hk, hh, Fut.waiters]
  · simp [addToAwaitedBy, awaitedAdd, bind_run, h, St.to]
  · simp [discardFromAwaitedBy, awaitedDiscard, bind_run, h]
  · simp [awaitedGet, bind_run, h]
  · simp [discardFromAwaitedBy, awaitedDiscard, bind_run, h, St.to]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
    cases hs : s.fut.awSet <;> simp [addToAwaitedBy, awaitedAdd, bind_run, hb, hs, he]
  · obtain ⟨l, hb⟩ := h
    simp [discardFromAwaitedBy, awaitedDiscard, bind_run, hb, hf, he]
  · simp [awaitedGet, bind_run, h, hf, he]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
    simp [addToAwaitedBy, awaitedAdd, bind_run, hb, hf, hh, h1, he]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
    by_cases hx : x = w
    · subst hx; simp [addToAwaitedBy, awaitedAdd, bind_run, hb, hf, hh, h1, he, St.to, insertNew]
    · simp [addToAwaitedBy, awaitedAdd, bind_run, hb, hf, hh, h1, he, St.to, insertNew, hx]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
    simp [addToAwaitedBy, awaitedAdd, bind_run, hb, hf, hh, h1, setInSet]
  · simp [awaitedGet, bind_run, h, hf, setInSet]
  · rcases h with rfl | rfl
    · simp [addToAwaitedBy, discardFromAwaitedBy]
    · cases f <;> simp [addToAwaitedBy, discardFromAwaitedBy]

end

/-- Who awaits a future. -/
def Awaited : Prop := ∀ L V Fn R : Type, AwaitedOf (L := L) (V := V) (Fn := Fn) (R := R) addToAwaitedBy discardFromAwaitedBy awaitedGet
theorem awaited_proven : Awaited := fun _ _ _ _ => awaited_spec

/-! ### Wrong functions -/

namespace Wrong

abbrev S1 := St Nat Nat Nat Unit
abbrev M1 := Val.M S1
def fresh1 (f : Fut Nat Nat Nat) : S1 := { fut := f, exns := [], cur := 0, rest := () }
def noHash : Nat → M1 Unit := fun _ s => (s, .ok ())
/-- Only the last one is kept. -/
def awLast (_ : Nat → M1 Unit) (_ : Bool) (w : Option Nat) : M1 Unit := modFut fun f => { f with awBy := w.map .inl }
/-- A discard forgets all of them. -/
def awForget (_ : Nat → M1 Unit) (f : Bool) (w : Option Nat) : M1 Unit := modFut fun x => if f ∧ w.isSome then { x with awBy := none, awSet := false } else x
/-- The attribute is an empty set for a future that nobody awaits. -/
def awEmpty (h : Nat → M1 Unit) : M1 (Option (List Nat)) := do return some ((← awaitedGet h).getD [])
/-- Something that is no future is put in too, as number 0. -/
def awAny (h : Nat → M1 Unit) (_ : Bool) (w : Option Nat) : M1 Unit := awaitedAdd h (w.getD 0)

theorem not_awLast : ¬ AwaitedOf awLast discardFromAwaitedBy awaitedGet := fun h => by
  obtain ⟨b, g, h1, -, -, h2⟩ := (h.1 noHash (fresh1 { awBy := some (.inl 3) }) 4 (fun _ => rfl) rfl).1
  have hb : b = some (.inl 4) := (congrArg (fun r => r.1.fut.awBy) h1).symm
  subst hb
  have := (h2 3).2 (.inr (by decide))
  simp [Fut.waiters, St.to] at this
theorem not_awForget : ¬ AwaitedOf addToAwaitedBy awForget awaitedGet := fun h => by
  obtain ⟨b, h1, -, h2⟩ := (h.1 noHash (fresh1 { awBy := some (.inr [3, 4]), awSet := true }) 4 (fun _ => rfl) ⟨rfl, by decide⟩).2.1
  have hb : b = none := (congrArg (fun r => r.1.fut.awBy) h1).symm
  subst hb
  exact absurd ((h2 3).2 (by decide)) (by decide)
theorem not_awEmpty : ¬ AwaitedOf addToAwaitedBy discardFromAwaitedBy awEmpty := fun h =>
  absurd (congrArg (fun r => r.2.toOption) ((h.2.1 noHash (fresh1 {}) 4).1 rfl).2.2) (by decide)
theorem not_awAny : ¬ AwaitedOf awAny discardFromAwaitedBy awaitedGet := fun h =>
  absurd (congrArg (fun r => r.1.fut.awBy) (h.2.2.2.2 noHash (fresh1 {}) true none (.inr rfl)).1) (by decide)

end Wrong

end PyLean.AsyncioFut.CVal
