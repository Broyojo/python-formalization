import PyLean.CoreLibs.ValMod.Iter

/-!
The world of Iter.lean with what `str()`, `repr()`, `len()`, the truth and a property of an object give, where that is the body of another function (`Ext`); and `for` loops over it.
-/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod (overE overP)
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

structure Ext where
  tx : V → M St V T := fun _ => unmodelled
  rp : V → M St V T := fun _ => unmodelled
  nm : String → List V → Option (M St V Int) := fun _ _ => none
  at' : String → V → Option M1 := fun _ _ => none
  tr : V → Option (M St V Bool) := fun _ => none
def pairV : V → M St V (V × V)
  | .tup [a, b] => pure (a, b)
  | _ => unmodelled
table pairV
def vX (l : Tbl St) (t : TTbl) (g : List (String × V) := []) (e : Ext := {}) : World St V :=
  { vI l t g with text := e.tx, repr := e.rp, pair := pairV, num := fun n a => (e.nm n a).getD (numV n a), attr := fun n v => (e.at' n v).getD (attrI n v), truth := fun v => (e.tr v).getD (pure (truthV v)) }
section
variable {l : Tbl St} {t : TTbl} {g : List (String × V)} {e : Ext}
@[vrun] theorem x_call (n : String) (a : List V) : (vX l t g e).call n a = (also iterT l n a).getD unmodelled := rfl
@[vrun] theorem x_test (n : String) (a : List V) : (vX l t g e).test n a = match t n a with | some b => pure b | none => unmodelled := rfl
@[vrun] theorem x_num (n : String) (a : List V) : (vX l t g e).num n a = (e.nm n a).getD (numV n a) := rfl
@[vrun] theorem x_attr (n : String) (v : V) : (vX l t g e).attr n v = (e.at' n v).getD (attrI n v) := rfl
@[vrun] theorem x_setattr (n : String) (o v : V) : (vX l t g e).setattr n o v = setI n o v := rfl
@[vrun] theorem x_glob (n : String) : (vX l t g e).glob n = (look n g).getD (.name n) := rfl
@[vrun] theorem x_truth (v : V) : (vX l t g e).truth v = (e.tr v).getD (pure (truthV v)) := rfl
@[vrun] theorem x_items (v : V) : (vX l t g e).items v = itemsV v := rfl
@[vrun] theorem x_none : (vX l t g e).none = .none := rfl
@[vrun] theorem x_bool (b : Bool) : (vX l t g e).bool b = .bool b := rfl
@[vrun] theorem x_int (b : Int) : (vX l t g e).int b = .int b := rfl
@[vrun] theorem x_str (b : T) : (vX l t g e).str b = .str b := rfl
@[vrun] theorem x_s (n : String) : World.s (vX l t g e) n = .str (cs n) := rfl
@[vrun] theorem x_tup (b : List V) : (vX l t g e).tup b = .tup b := rfl
@[vrun] theorem x_lst (b : List V) : (vX l t g e).lst b = .lst b := rfl
@[vrun] theorem x_clo (n : String) (b : List V) : (vX l t g e).clo n b = .clo n b := rfl
@[vrun] theorem x_exc (n : String) (b : List V) : (vX l t g e).exc n b = .exc n b := rfl
@[vrun] theorem x_isNone (v : V) : (vX l t g e).isNone v = isNoneV v := id rfl
@[vrun] theorem x_isExc (n : String) (v : V) : (vX l t g e).isExc n v = isExcV n v := rfl
@[vrun] theorem x_text (v : V) : (vX l t g e).text v = e.tx v := rfl
@[vrun] theorem x_repr (v : V) : (vX l t g e).repr v = e.rp v := rfl
@[vrun] theorem x_pair (v : V) : (vX l t g e).pair v = pairV v := rfl
theorem while_x {β γ : Type} (body : β → M St V (β ⊕ γ)) (n : Nat) : ∀ b, whileX (vX l t g e) body n b = whileX (vI l t g) body n b := by
  induction n with
  | zero => intro b; rfl
  | succ n ih => intro b; unfold whileX; congr 1; funext x; cases x with
    | inl b => exact ih b
    | inr c => rfl
theorem overE_x {β γ : Type} (n : Nat) (o : V) (b : β) (body : β → V → M St V (β ⊕ γ)) (fin : β → γ) : overE (vX l t g e) n o b body fin = overE (vI l t g) n o b body fin := by
  unfold overE; congr 1; funext it; exact while_x _ n b
theorem loop_fold {β : Type} (step : β → V → β) (l : List V) : ∀ b, loopR (γ := β) (fun b x => .inl (step b x)) id l b = l.foldl step b ∧ leftR (γ := β) (fun b x => .inl (step b x)) l b = [] := by
  induction l with
  | nil => intro b; exact ⟨rfl, rfl⟩
  | cons x r ih => intro b; exact ih _
/-- A `for` loop whose body leaves the state as it is, is a fold. -/
theorem over_x {β : Type} (n : Nat) (o : V) (xs : List V) (ho : elems o = some xs) (hn : xs.length < n) (b : β) (body : β → V → M St V β) (step : β → V → β)
    (hb : ∀ b, ∀ x ∈ xs, ∀ s, body b x s = (.ok (step b x), s)) (s : St) : over (vX l t g e) n o b body s = (.ok (xs.foldl step b), { s with cells := s.cells ++ [[]] }) := by
  have h : over (vX l t g e) n o b body = overE (vI l t g) n o b (fun b x => do return .inl (← body b x)) id := by
    rw [← overE_x (e := e)]; rfl
  rw [h, over_run (step := fun b x => .inl (step b x)) n o xs ho hn b _ _ (by intro b x hx s; rw [bind_run, hb b x hx s]; rfl) s, (loop_fold step xs b).1, (loop_fold step xs b).2]
theorem tryX_run {α : Type} (m : M St V α) (h : V → Option (M St V α)) (s : St) : PyLean.CoreLibs.Cli.tryX m h s = match m s with
    | (.ok a, s) => (.ok a, s) | (.error e, s) => match h e with | some k => k s | none => (.error e, s) := by
  unfold PyLean.CoreLibs.Cli.tryX; rcases m s with ⟨x | _, _⟩
  · dsimp only; cases h x <;> rfl
  · rfl
end
end PyLean.CoreLibs.ValMod
