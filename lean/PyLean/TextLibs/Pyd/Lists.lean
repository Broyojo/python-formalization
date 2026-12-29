import PyLean.TextLibs.Pyd.Serve

/-! Lists that are known by a number: the list n has its members under the name `list n`, so that a change of one list is seen by all who hold it, and a new list is another one than each that is there. The frame is that of Pdb/Out.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def slot (n : Nat) : T := cs "list " ++ Bd.num n
def itemsOf (v : V) (s : S) : Option (List V) := match v with | .obj n => (s.attrs (slot n)).bind V.members | _ => none
/-- The members of a list, as they are now -/
def itemsM (v : V) : M (List V) := fun _ s => match itemsOf v s with | some l => (.ok l, s) | none => (.error badShape, s)
def Items {β : Type} (v : V) (s : S) (y : R β) (K : List V → Prop) : Prop := (∀ l, itemsOf v s = some l → K l) ∧ (itemsOf v s = none → y = (.error badShape, s))
theorem items_iff {β : Type} {v} {s : S} {y : R β} {K} {k : List V → S → R β} {w} (h : ∀ l, K l ↔ y = k l s) : Items v s y K ↔ y = Then (itemsM v w s) k := by
  unfold Items itemsM
  cases itemsOf v s with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some m => exact ⟨fun l => (h m).1 (l.1 m rfl), fun l => ⟨fun _ q => (by cases q; exact (h m).2 l), fun q => by cases q⟩⟩
/-- `v[:] = l`: the members are other ones, and the list is the same. -/
def setItems (v : V) (l : List V) : M Unit := match v with | .obj n => fun _ s => (.ok (), s.put [(slot n, V.list l)]) | _ => raise badShape
def SetItems {β : Type} (v : V) (l : List V) (s : S) (y : R β) (K : S → Prop) : Prop := (∀ n, v = .obj n → K (s.put [(slot n, V.list l)])) ∧ ((∀ n, v ≠ .obj n) → y = (.error badShape, s))
theorem setItems_iff {β : Type} {v l} {s : S} {y : R β} {K} {k : S → R β} {w} (h : ∀ s, K s ↔ y = k s) : SetItems v l s y K ↔ y = Then (setItems v l w s) fun _ s => k s := by
  unfold SetItems
  cases v with
  | obj n => exact ⟨fun q => (h _).1 (q.1 n rfl), fun q => ⟨fun _ e => (by cases e; exact (h _).2 q), fun e => absurd rfl (e n)⟩⟩
  | _ => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- A new list: the outside says which number it gets, and this has no list yet. It has the members that v has then. -/
def copyM (v : V) : M Nat := do
  match ← call "new list" with
  | .obj n => fun w s => if s.attrs (slot n) = none then Then (itemsM v w s) fun l s => (.ok n, s.put [(slot n, V.list l)]) else (.error badShape, s)
  | _ => raise badShape
def Copied {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Nat → S → Prop) : Prop := On (w.ask "new list" [] s) y fun r s =>
  (∀ n, r = .obj n → (s.attrs (slot n) = none → Items v s y fun l => K n (s.put [(slot n, V.list l)])) ∧ (¬s.attrs (slot n) = none → y = (.error badShape, s))) ∧ ((∀ n, r ≠ .obj n) → y = (.error badShape, s))
theorem copied_iff {β : Type} {v w s} {y : R β} {K} {k : Nat → S → R β} (h : ∀ n s, K n s ↔ y = k n s) : Copied v w s y K ↔ y = Then (copyM v w s) k := by
  unfold copyM; rw [bind_run, then_then]
  refine on_iff fun r s => ?_
  cases r with
  | obj n =>
    have z : ((s.attrs (slot n) = none → Items v s y fun l => K n (s.put [(slot n, V.list l)])) ∧ (¬s.attrs (slot n) = none → y = (.error badShape, s))) ↔
        y = Then (if s.attrs (slot n) = none then Then (itemsM v w s) fun l s => (.ok n, s.put [(slot n, V.list l)]) else (.error badShape, s)) k := by
      rw [then_ite]; refine if_iff ?_ Iff.rfl
      rw [then_then]; exact items_iff (w := w) (k := fun l s => k n (s.put [(slot n, V.list l)])) fun _ => h _ _
    exact ⟨fun q => z.1 (q.1 n rfl), fun q => ⟨fun _ e => (by cases e; exact z.2 q), fun e => absurd rfl (e n)⟩⟩
  | _ => exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
