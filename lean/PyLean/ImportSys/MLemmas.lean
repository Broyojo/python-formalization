import PyLean.ImportSys.CImport

/-! Unfolding lemmas for the effect monad `M`. -/

namespace PyLean.ImportSys

variable {α β : Type}

theorem bind_apply (x : M α) (f : α → M β) (h : Heap) :
    (x >>= f) h = (match x h with
      | ⟨h1, w1, .ok a⟩ => let r := f a h1; ⟨r.heap, w1 ++ r.warns, r.val⟩
      | ⟨h1, w1, .error e⟩ => ⟨h1, w1, .error e⟩) := rfl

theorem bind_ok {x : M α} {f : α → M β} {h h1 : Heap} {w1 : List Warn} {a : α}
    (hx : x h = ⟨h1, w1, .ok a⟩) :
    (x >>= f) h = ⟨(f a h1).heap, w1 ++ (f a h1).warns, (f a h1).val⟩ := by
  rw [bind_apply, hx]

theorem bind_err {x : M α} {f : α → M β} {h h1 : Heap} {w1 : List Warn} {e : Exc}
    (hx : x h = ⟨h1, w1, .error e⟩) : (x >>= f) h = ⟨h1, w1, .error e⟩ := by
  rw [bind_apply, hx]

@[simp] theorem pure_apply (a : α) (h : Heap) : (pure a : M α) h = ⟨h, [], .ok a⟩ := rfl
@[simp] theorem raise_apply (e : Exc) (h : Heap) : (raise e : M α) h = ⟨h, [], .error e⟩ := rfl
@[simp] theorem getH_apply (h : Heap) : getH h = ⟨h, [], .ok h⟩ := rfl
@[simp] theorem modifyH_apply (f : Heap → Heap) (h : Heap) : modifyH f h = ⟨f h, [], .ok ()⟩ := rfl
@[simp] theorem warn_apply (c m : String) (h : Heap) : warn c m h = ⟨h, [(c, m)], .ok ()⟩ := rfl

theorem pure_bind (a : α) (f : α → M β) : (pure a >>= f) = f a := by
  funext h; rw [bind_apply]; simp

theorem getH_bind (f : Heap → M β) (h : Heap) : (getH >>= f) h = f h h := by
  rw [bind_apply]; simp

theorem raise_bind (e : Exc) (f : α → M β) : ((raise e : M α) >>= f) = raise e := by
  funext h; rw [bind_apply]; simp

theorem warn_bind (c m : String) (f : Unit → M β) (h : Heap) :
    (warn c m >>= f) h = ⟨(f () h).heap, (c, m) :: (f () h).warns, (f () h).val⟩ := by
  rw [bind_apply]; simp

theorem modifyH_bind (g : Heap → Heap) (f : Unit → M β) (h : Heap) :
    (modifyH g >>= f) h = f () (g h) := by
  rw [bind_apply]; simp

theorem map_apply (f : α → β) (x : M α) (h : Heap) :
    (f <$> x) h = (match x h with
      | ⟨h1, w1, .ok a⟩ => ⟨h1, w1 ++ [], .ok (f a)⟩
      | ⟨h1, w1, .error e⟩ => ⟨h1, w1, .error e⟩) := by
  show (x >>= fun a => pure (f a)) h = _
  rw [bind_apply]; rcases x h with ⟨h1, w1, v⟩; cases v <;> rfl

theorem discard_apply (x : M α) (h : Heap) :
    (Functor.discard x : M PUnit) h = (match x h with
      | ⟨h1, w1, .ok _⟩ => ⟨h1, w1 ++ [], .ok PUnit.unit⟩
      | ⟨h1, w1, .error e⟩ => ⟨h1, w1, .error e⟩) := by
  show (x >>= fun _ => pure PUnit.unit) h = _
  rw [bind_apply]; rcases x h with ⟨h1, w1, v⟩; cases v <;> rfl

theorem Res.eta (r : Res α) : r = ⟨r.heap, r.warns, r.val⟩ := rfl

/-- The outcomes of two computations agree: the same heap, the same warning categories, the same
value, or exceptions of the same class and `name`. -/
def valAgree [DecidableEq α] : Except Exc α → Except Exc α → Bool
  | .ok a, .ok b => a == b
  | .error e1, .error e2 => e1.cls == e2.cls && e1.name == e2.name
  | _, _ => false

def Agree [DecidableEq α] (r1 r2 : Res α) : Prop :=
  r1.heap = r2.heap ∧ r1.warns.map Prod.fst = r2.warns.map Prod.fst ∧ valAgree r1.val r2.val = true

theorem Agree.refl [DecidableEq α] (r : Res α) : Agree r r := by
  refine ⟨rfl, rfl, ?_⟩
  rcases r with ⟨h, w, v⟩; cases v <;> simp [valAgree]

end PyLean.ImportSys
