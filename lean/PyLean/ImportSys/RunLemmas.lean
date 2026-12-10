import PyLean.ImportSys.RunBase

/-! Lemmas on the association lists and helpers of `RunBase.lean`. -/

namespace PyLean.ImportSys.Run

variable {β : Type}

theorem lk_setK_self (k : String) (v : β) : ∀ l : List (String × β), lk k (setK k v l) = some v
  | [] => by simp [setK, lk]
  | (k', w) :: r => by
    by_cases h : k' = k
    · simp [setK, lk, h]
    · simp [setK, lk, h, lk_setK_self k v r]

theorem lk_setK_ne {k k' : String} (v : β) (hne : k' ≠ k) :
    ∀ l : List (String × β), lk k' (setK k v l) = lk k' l
  | [] => by simp [setK, lk, Ne.symm hne]
  | (k'', w) :: r => by
    by_cases h : k'' = k
    · subst h; simp [setK, lk, Ne.symm hne]
    · by_cases h2 : k'' = k'
      · subst h2; simp [setK, lk, h]
      · simp [setK, lk, h, h2, lk_setK_ne v hne r]

theorem lk_delK_self (k : String) : ∀ l : List (String × β), lk k (delK k l) = none
  | [] => rfl
  | (k', w) :: r => by
    have ih := lk_delK_self k r
    by_cases h : k' = k
    · simpa [delK, h] using ih
    · simp only [delK] at ih ⊢
      have : (k' != k) = true := by simp [h]
      simp [List.filter, this, lk, h, ih]

theorem lk_delK_ne {k k' : String} (hne : k' ≠ k) :
    ∀ l : List (String × β), lk k' (delK k l) = lk k' l
  | [] => rfl
  | (k'', w) :: r => by
    have ih := lk_delK_ne hne r
    simp only [delK] at ih ⊢
    by_cases h : k'' = k
    · subst h; simp [List.filter, lk, Ne.symm hne, ih]
    · have : (k'' != k) = true := by simp [h]
      simp [List.filter, this, lk, ih]

/-- `setK` twice on one key: the second value. -/
theorem lk_setK_setK (k k' : String) (v w : β) (l : List (String × β)) :
    lk k' (setK k v (setK k w l)) = lk k' (setK k v l) := by
  by_cases h : k' = k
  · subst h; simp [lk_setK_self]
  · simp [lk_setK_ne _ h]

theorem lk_some_of_setK (k : String) (v : β) (l : List (String × β)) :
    (lk k (setK k v l)).isSome = true := by simp [lk_setK_self]

section
variable {U : Type}

@[simp] theorem argv0_run (s : St U) : (argv0 : RM U Obj) s = (match s.argv with
    | v :: _ => (s, .ok v)
    | [] => (s, .error (mkE "IndexError" "list index out of range"))) := rfl

@[simp] theorem setArgv0_run (v : Obj) (s : St U) : (setArgv0 v : RM U Unit) s = (match s.argv with
    | _ :: r => ({ s with argv := v :: r }, .ok ())
    | [] => (s, .error (mkE "IndexError" "list assignment index out of range"))) := rfl

@[simp] theorem freshObj_run (s : St U) :
    (freshObj : RM U Obj) s = ({ s with fresh := s.fresh + 1 }, .ok (.ref s.fresh)) := rfl

@[simp] theorem modDel_run (k : String) (s : St U) : (modDel k : RM U Unit) s =
    (match lk k s.modules with
     | some _ => ({ s with modules := delK k s.modules }, .ok ())
     | none => (s, .error (keyErr k))) := rfl

@[simp] theorem modSet_run (k : String) (v : Obj) (s : St U) :
    (modSet k v : RM U Unit) s = ({ s with modules := setK k v s.modules }, .ok ()) := rfl

end

end PyLean.ImportSys.Run
