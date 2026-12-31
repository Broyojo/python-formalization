import PyLean.CoreLibs.Gal.Proofs

/-! How many steps the functions of Gal/Model.lean need: only the calls inside a call count, so a call with n levels ends within n steps. -/

namespace PyLean.CoreLibs.Gal

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

variable {A O E S α β : Type}

/-- The number of steps does not matter. -/
def Flat (p : L E S α) : Prop := ∀ n m s, p.run n s = p.run m s
theorem Flat.bind {p : L E S α} {k : α → L E S β} (h : Flat p) (g : ∀ a, Flat (k a)) : Flat (p >>= k) := fun n m s => by
  show bindR (p.run n s) (fun a s => (k a).run n s) = bindR (p.run m s) (fun a s => (k a).run m s)
  rw [h n m s]; rcases p.run m s with _ | ⟨x | a, s'⟩
  · rfl
  · rfl
  · exact g a n m s'
theorem Flat.withS {f : S → L E S α} (h : ∀ s, Flat (f s)) : Flat (withS f) := fun n m s => h s n m s
theorem Flat.ite {c : Prop} [Decidable c] {p q : L E S α} (h : Flat p) (g : Flat q) : Flat (if c then p else q) := by
  by_cases x : c
  · rw [ite_eq_left x]; exact h
  · rw [ite_eq_right x]; exact g
theorem levels_flat {B : (A → L E S α) → A → L E S α} (h : ∀ p, (∀ a, Flat (p a)) → ∀ a, Flat (B p a)) : ∀ n a, Flat (levels B n a)
  | 0, _ => fun _ _ _ => rfl
  | n + 1, a => h _ (levels_flat h n) a
/-- What a call with n levels gives, it gives within N steps for each N ≥ n. -/
theorem lv_run {P : (A → S → Res E S α → Prop) → A → S → Res E S α → Prop} {B : (A → L E S α) → A → L E S α} {g : Grow B} (h : ∀ R p, (∀ a s y, R a s y ↔ Gives (p a) s y) → ∀ a s y, P R a s y ↔ Gives (B p a) s y)
    (f : ∀ p, (∀ a, Flat (p a)) → ∀ a, Flat (B p a)) {n N : Nat} {a s y} (l : Lv P n a s y) (le : n ≤ N) : (fix B g a).run N s = some y := by
  obtain ⟨m, e⟩ := (lv_iff h n a s y).1 l
  rw [levels_flat f n a m N s] at e
  exact levels_le g le a _ _ _ e
macro "flat!" : term => `(fun _ _ _ => rfl)
section
variable [DecidableEq O] {W : World O E S}
theorem seal_flat {b : Buf O} : Flat (seal_ W b) := by unfold seal_; cases b.mapM id <;> exact flat!
theorem extend_flat {b : Buf O} {j l} : Flat (extend_ b j l : L E S _) := by unfold extend_; cases tupleExtend_ b j l <;> exact flat!
theorem find_flat {p : O → L E S O} (h : ∀ a, Flat (p a)) : ∀ l i b ip, Flat (findParams_ W p l i b ip)
  | [], _, _, _ => flat!
  | t :: l, i, b, ip => .withS fun s => .ite (find_flat h l _ _ _) (.bind flat! fun r => .ite (find_flat h l _ _ _) (.bind flat! fun sub => .bind (.withS fun s => .ite (.bind (h t) fun _ => flat!) flat!) fun sub => by
      cases sub with
      | none => exact find_flat h l _ _ _
      | some p => exact .withS fun s => .ite (find_flat h l _ _ _) (find_flat h l _ _ _)))
theorem make_flat (p : Nat × O → L E S O) (h : ∀ a, Flat (p a)) (a) : Flat (makeBody W p a) := .bind flat! fun _ => .bind (.withS fun _ => .ite flat! flat!) fun _ => .bind (find_flat (fun _ => h _) _ _ _ _) fun _ => seal_flat
theorem pick_flat {ps vs : List O} : ∀ l b j, Flat (pick_ W ps vs l b j)
  | [], _, _ => flat!
  | _ :: l, _, _ => .withS fun _ => .ite (.bind extend_flat fun _ => pick_flat l _ _) (pick_flat l _ _)
theorem tvars_flat {x : O} {ps vs : List O} : Flat (subsTvars_ W x ps vs) := .bind flat! fun p => by
  cases p with
  | none => exact flat!
  | some p => exact .withS fun _ => .ite (.bind (pick_flat _ _ _) fun _ => .bind seal_flat fun _ => flat!) flat!
theorem isUnpacked_flat {x : O} : Flat (isUnpacked_ W x) := .withS fun _ => .ite flat! (.bind flat! fun t => by cases t <;> exact flat!)
theorem unpackedArgs_flat {x : O} : Flat (unpackedArgs_ W x) := .withS fun _ => .ite flat! (.bind flat! fun t => by
  cases t with
  | none => exact flat!
  | some r => exact .ite flat! flat!)
theorem flat_flat : ∀ (l acc : List O), Flat (flat_ W l acc)
  | [], _ => flat!
  | x :: l, acc => .withS fun _ => .ite (flat_flat l _) (.bind unpackedArgs_flat fun r => by
      cases r with
      | none => exact flat_flat l _
      | some r => exact .withS fun _ => .ite (.bind flat! fun _ => flat_flat l _) (flat_flat l _))
theorem unpackArgs_flat {i : O} : Flat (unpackArgs_ W i) := .withS fun _ => .bind (flat_flat _ _) fun _ => flat!
theorem prepare_flat {self : O} : ∀ (l : List O) i, Flat (prepare_ W self l i)
  | [], _ => flat!
  | p :: l, i => .bind flat! fun f => by
      cases f with
      | none => exact prepare_flat l _
      | some f => exact .ite (prepare_flat l _) (.bind (.withS fun _ => .ite flat! flat!) fun _ => .bind flat! fun _ => prepare_flat l _)
theorem value_flat {ps vs : List O} {x : O} : Flat (value_ W ps vs x) := .bind flat! fun f => by
  cases f with
  | none => exact tvars_flat
  | some f => exact .ite (.bind flat! fun _ => flat!) flat!
theorem replace_flat {p : O → L E S O} {ps g : List O} (h : ∀ a, Flat (p a)) : ∀ l b j, Flat (replace_ W p ps g l b j)
  | [], _, _ => flat!
  | x :: l, b, j => .withS fun s => .ite (replace_flat h l _ _) (.ite (.bind (h x) fun _ => .bind (.withS fun _ => .ite flat! flat!) fun _ => replace_flat h l _ _)
      (.bind isUnpacked_flat fun u => .bind value_flat fun y => .ite (.withS fun s => .ite flat! (.bind extend_flat fun _ => replace_flat h l _ _)) (replace_flat h l _ _)))
theorem subs_flat {self ps : O} (p : O × O → L E S O) (h : ∀ a, Flat (p a)) (a) : Flat (subsBody W self ps p a) := .withS fun s => .ite (.bind flat! fun _ => flat!) (.bind unpackArgs_flat fun _ => .bind (prepare_flat _ _) fun _ => .withS fun s => .ite (.bind flat! fun _ => flat!)
  (.bind (.withS fun _ => .ite flat! flat!) fun _ => .bind (replace_flat (fun _ => h _) _ _ _) fun _ => seal_flat))
end
end PyLean.CoreLibs.Gal
