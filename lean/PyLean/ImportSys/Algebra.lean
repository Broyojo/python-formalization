import PyLean.ImportSys.MLemmas

/-! Bind associativity and agreement under bind for `M`. -/

namespace PyLean.ImportSys

variable {α β γ : Type}

theorem bind_assoc_apply (x : M α) (f : α → M β) (g : β → M γ) (h : Heap) :
    ((x >>= f) >>= g) h = (x >>= fun a => f a >>= g) h := by
  simp only [bind_apply]
  rcases x h with ⟨h1, w1, v⟩
  cases v with
  | error e => rfl
  | ok a =>
    simp only
    rcases f a h1 with ⟨h2, w2, v2⟩
    cases v2 <;> simp [List.append_assoc]

theorem bind_assoc' (x : M α) (f : α → M β) (g : β → M γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := funext (bind_assoc_apply x f g)

theorem bind_pure' (x : M α) : (x >>= fun a => pure a) = x := by
  funext h; rw [bind_apply]; rcases x h with ⟨h1, w1, v⟩; cases v <;> simp

theorem agree_bind_same [DecidableEq α] [DecidableEq β] {x1 x2 : M α} {h : Heap} (f : α → M β)
    (hx : Agree (x1 h) (x2 h)) : Agree ((x1 >>= f) h) ((x2 >>= f) h) := by
  rw [bind_apply, bind_apply]
  rcases e1 : x1 h with ⟨h1, w1, v1⟩
  rcases e2 : x2 h with ⟨h2, w2, v2⟩
  rw [e1, e2] at hx
  obtain ⟨hh, hw, hv⟩ := hx
  simp only at hh hw hv
  subst hh
  cases v1 <;> cases v2 <;> simp [valAgree] at hv
  · exact ⟨rfl, by simpa using hw, by simp [valAgree, hv]⟩
  · subst hv
    refine ⟨rfl, by simp [hw], ?_⟩
    rcases (f _ h1).val with _ | _ <;> simp [valAgree]

end PyLean.ImportSys
