import PyLean.CoreLibs.InspectMod.Docs
import PyLean.CoreLibs.InspectMod.Static

/-! Lib/inspect.py, CPython 3.15.2: `_getmembers`, `getmembers`, `getmembers_static`, :485-544. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-! ### Sorting by a key -/

section
variable {κ : Type} [LE κ] [DecidableLE κ] [DecidableEq κ]

def putName {U : Type} (x : κ × U) : List (κ × U) → List (κ × U)
  | [] => [x]
  | y :: l => if x.1 ≤ y.1 then x :: y :: l else y :: putName x l
/-- Any stable sort gives this list, see `stable_iff`. -/
def byName {U : Type} : List (κ × U) → List (κ × U)
  | [] => []
  | x :: l => putName x (byName l)
/-- The names go up, and the pairs of one name are those of `l` in their order. -/
def Stable {U : Type} (l r : List (κ × U)) : Prop := r.Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ n : κ, r.filter (fun x => decide (x.1 = n)) = l.filter fun x => decide (x.1 = n)
variable [Std.IsLinearOrder κ]
theorem mem_put {U : Type} (x : κ × U) : ∀ (l : List (κ × U)) (z : κ × U), z ∈ putName x l → z = x ∨ z ∈ l
  | [], z, h => by simpa [putName] using h
  | y :: l, z, h => by
    unfold putName at h
    split at h
    · simpa using h
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · rcases mem_put x l z h with h | h <;> simp [h]
theorem put_sorted {U : Type} (x : κ × U) : ∀ l : List (κ × U), l.Pairwise (fun a b => a.1 ≤ b.1) → (putName x l).Pairwise fun a b => a.1 ≤ b.1
  | [], _ => by simp [putName]
  | y :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold putName
    split
    · rename_i hx
      exact List.pairwise_cons.2 ⟨fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ hx) fun hz => Std.le_trans hx (h1 z hz), h⟩
    · rename_i hx
      exact List.pairwise_cons.2 ⟨fun z hz => (mem_put x l z hz).elim (fun e => e ▸ (Std.le_total (a := y.1) (b := x.1)).resolve_right hx) (h1 z), put_sorted x l h2⟩
theorem put_filter {U : Type} (x : κ × U) (n : κ) : ∀ l : List (κ × U), (putName x l).filter (fun x => decide (x.1 = n)) = (x :: l).filter fun x => decide (x.1 = n)
  | [] => rfl
  | y :: l => by
    unfold putName
    split
    · rfl
    · rename_i hx
      have ih := put_filter x n l
      have hne : ¬ (x.1 = n ∧ y.1 = n) := fun ⟨a, b⟩ => hx (by rw [a, b]; exact Std.le_refl _)
      simp only [List.filter_cons, ih]
      by_cases h1 : x.1 = n <;> by_cases h2 : y.1 = n <;> simp [h1, h2]
      exact (hne ⟨h1, h2⟩).elim
theorem byName_stable {U : Type} : ∀ l : List (κ × U), Stable l (byName l)
  | [] => ⟨List.Pairwise.nil, fun _ => rfl⟩
  | x :: l => ⟨put_sorted x _ (byName_stable l).1, fun n => by unfold byName; rw [put_filter, List.filter_cons, List.filter_cons, (byName_stable l).2 n]⟩
theorem stable_eq {U : Type} : ∀ r r' : List (κ × U), r.Pairwise (fun a b => a.1 ≤ b.1) → r'.Pairwise (fun a b => a.1 ≤ b.1) →
    (∀ n : κ, r.filter (fun x => decide (x.1 = n)) = r'.filter fun x => decide (x.1 = n)) → r = r'
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by have := h y.1; simp at this
  | x :: xs, [], _, _, h => by have := h x.1; simp at this
  | x :: xs, y :: ys, p, q, h => by
    have mem : ∀ (l l' : List (κ × U)) (z : κ × U), (∀ n : κ, l.filter (fun x => decide (x.1 = n)) = l'.filter fun x => decide (x.1 = n)) → z ∈ l → z ∈ l' := fun l l' z h hz => by
      have : z ∈ l.filter fun x => decide (x.1 = z.1) := by simp [hz]
      rw [h z.1] at this; exact (List.mem_filter.1 this).1
    have hx := mem _ _ x h (by simp)
    have hy := mem _ _ y (fun n => (h n).symm) (by simp)
    have le1 : x.1 ≤ y.1 := (List.mem_cons.1 hy).elim (fun h' => h' ▸ Std.le_refl _) fun h' => (List.pairwise_cons.1 p).1 _ h'
    have le2 : y.1 ≤ x.1 := (List.mem_cons.1 hx).elim (fun h' => h' ▸ Std.le_refl _) fun h' => (List.pairwise_cons.1 q).1 _ h'
    have e : x.1 = y.1 := Std.le_antisymm le1 le2
    have h0 := h x.1
    rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp [e])] at h0
    have exy := (List.cons.inj h0).1
    subst exy
    rw [stable_eq xs ys (List.pairwise_cons.1 p).2 (List.pairwise_cons.1 q).2 fun n => ?_]
    have := h n
    by_cases hn : x.1 = n
    · rw [List.filter_cons_of_pos (by simp [hn]), List.filter_cons_of_pos (by simp [hn])] at this; exact (List.cons.inj this).2
    · rw [List.filter_cons_of_neg (by simp [hn]), List.filter_cons_of_neg (by simp [hn])] at this; exact this
theorem stable_iff {U : Type} (l r : List (κ × U)) : Stable l r ↔ r = byName l :=
  ⟨fun h => stable_eq r _ h.1 (byName_stable l).1 fun n => (h.2 n).trans ((byName_stable l).2 n).symm, fun h => h ▸ byName_stable l⟩

end

section
variable {ω U β : Type} [DecidableEq U] (W : D ω U)

/-- A question inside a `try` for AttributeError. -/
def att {A : Type} (m : M ω U A) : M ω U (Option A) := tryX (do pure (some (← m))) fun e => if W.isAttr e then some (pure none) else none
/-- The loops :494-500. The names found before an AttributeError stay. -/
def dynItems : List (PStr × U) → List PStr → M ω U (List PStr × Bool)
  | [], acc => pure (acc, true)
  | (k, v) :: l, acc => do
    match ← att W (W.isDyn v) with
    | none => pure (acc, false)
    | some b => dynItems l (if b then acc ++ [k] else acc)
def dynBases : List U → List PStr → M ω U (List PStr)
  | [], acc => pure acc
  | b :: l, acc => do
    match ← att W (do W.items (← W.get b "__dict__")) with
    | none => pure acc
    | some its => do
      let r ← dynItems W its acc
      if r.2 then dynBases l r.1 else pure r.1
def memberNames (o : U) : M ω U (List PStr × U) := do
  let names ← W.dir o
  if ← isA W.toI .type o then
    let mro ← W.get o "__mro__"
    match ← att W (do W.iter (← W.get o "__bases__")) with
    | none => pure (names, mro)
    | some bs => do pure (← dynBases W bs names, mro)
  else pure (names, W.empty)
/-- :513-520. -/
def fromMro (key : PStr) : List U → M ω U (Option U)
  | [] => pure none
  | b :: l => do
    if ← W.inN (← W.get b "__dict__") key then pure (some (← W.itemN (← W.get b "__dict__") key)) else fromMro key l
def oneMember (getter : U → PStr → M ω U U) (o mro : U) (key : PStr) (again : Bool) : M ω U (Option U) := do
  match ← att W (getter o key) with
  | some v => if again then fromMro W key (← W.iter mro) else pure (some v)
  | none => do fromMro W key (← W.iter mro)
def wanted (p v : U) : M ω U Bool := or_ (not_ (W.truth p)) (do W.truth (← W.call p [v]))
def memberLoop (getter : U → PStr → M ω U U) (o p mro : U) : List PStr → List PStr → List (PStr × U) → M ω U (List (PStr × U))
  | [], _, acc => pure acc
  | key :: l, seen, acc => do
    match ← oneMember W getter o mro key (key ∈ seen) with
    | none => memberLoop getter o p mro l seen acc
    | some v => do
      let b ← wanted W p v
      memberLoop getter o p mro l (key :: seen) (if b then acc ++ [(key, v)] else acc)
/-- `_getmembers`, :485-525. -/
def membersOf (getter : U → PStr → M ω U U) (i : U × U) : M ω U (List (PStr × U)) := do
  let n ← memberNames W i.1
  pure (byName (← memberLoop W getter i.1 i.2 n.2 n.1 [] []))
/-- `getmembers`, :527-530, and `getmembers_static`, :532-544. -/
def getmembers : U × U → M ω U (List (PStr × U)) := membersOf W W.getN
def getmembersStatic (E : Stat U) : U × U → M ω U (List (PStr × U)) := membersOf W fun o a s => (getattrStatic E o a none, s)

/-! ### The outcomes -/

def DynItems (R : Out (Exc U) ω β) (k : List PStr × Bool → ω → Prop) : List (PStr × U) → List PStr → ω → Prop
  | [], acc, s => k (acc, true) s
  | (n, v) :: l, acc, s => Tries (W.isDyn v s) (fun b s => DynItems R k l (if b then acc ++ [n] else acc) s) fun e s => if W.isAttr e then k (acc, false) s else R = (.error e, s)
/-- The names in the dicts of the bases whose value is a DynamicClassAttribute, up to the first AttributeError. -/
def DynBases (R : Out (Exc U) ω β) (k : List PStr → ω → Prop) : List U → List PStr → ω → Prop
  | [], acc, s => k acc s
  | b :: l, acc, s =>
    let bad : Exc U → ω → Prop := fun e s => if W.isAttr e then k acc s else R = (.error e, s)
    Tries (W.get b "__dict__" s) (fun d s => Tries (W.items d s) (fun its s => DynItems W R (fun r s => if r.2 then DynBases R k l r.1 s else k r.1 s) its acc s) bad) bad
/-- The names of `dir`, and for a class those of its bases after them; the mro of a class, or the empty tuple. -/
def NamesIs (R : Out (Exc U) ω β) (o : U) (k : List PStr × U → ω → Prop) (s : ω) : Prop :=
  Then (W.dir o s) R fun names s => Inst W.toI R o .type (fun b s => if b then
    Then (W.get o "__mro__" s) R fun mro s =>
      let bad : Exc U → ω → Prop := fun e s => if W.isAttr e then k (names, mro) s else R = (.error e, s)
      Tries (W.get o "__bases__" s) (fun bs s => Tries (W.iter bs s) (fun bs s => DynBases W R (fun l s => k (l, mro) s) bs names s) bad) bad
    else k (names, W.empty) s) s
/-- The value in the first dict of the mro that has the name. -/
def FromMro (R : Out (Exc U) ω β) (key : PStr) (k : Option U → ω → Prop) : List U → ω → Prop
  | [], s => k none s
  | b :: l, s => Then (W.get b "__dict__" s) R fun d s => Then (W.inN d key s) R fun x s => if x then Then (W.get b "__dict__" s) R fun d s => Then (W.itemN d key s) R fun v s => k (some v) s else FromMro R key k l s
/-- For each name what the getter gives; if that is an AttributeError, or the name was taken before, the value in the mro; no such value, no entry. An entry that the predicate does not want is not in the result, but its name is taken. -/
def LoopIs (getter : U → PStr → M ω U U) (R : Out (Exc U) ω β) (o p mro : U) (k : List (PStr × U) → ω → Prop) : List PStr → List PStr → List (PStr × U) → ω → Prop
  | [], _, acc, s => k acc s
  | key :: l, seen, acc, s =>
    let take : Option U → ω → Prop := fun v s => match v with
      | none => LoopIs getter R o p mro k l seen acc s
      | some v => Then (W.truth p s) R fun b s => if b then Then (W.call p [v] s) R fun x s => Then (W.truth x s) R fun b s => LoopIs getter R o p mro k l (key :: seen) (if b then acc ++ [(key, v)] else acc) s
        else LoopIs getter R o p mro k l (key :: seen) (acc ++ [(key, v)]) s
    Tries (getter o key s) (fun v s => if key ∈ seen then (Then (W.iter mro s) R (FromMro W R key take)) else take (some v) s) fun e s => if W.isAttr e then (Then (W.iter mro s) R (FromMro W R key take)) else R = (.error e, s)
/-- The entries sorted by their names; those of one name stay in their order. -/
def MembersIs (getter : U → PStr → M ω U U) (i : U × U) (s : ω) (R : Out (Exc U) ω β) (k : List (PStr × U) → ω → Prop) : Prop :=
  NamesIs W R i.1 (fun n s => LoopIs W getter R i.1 i.2 n.2 (fun l s => ∃ r, Stable l r ∧ k r s) n.1 [] [] s) s
theorem att_iff {A : Type} (m : M ω U A) (s : ω) (R : Out (Exc U) ω β) (k : Option A → ω → Prop) : Then (att W m s) R k ↔ Tries (m s) (fun a s => k (some a) s) fun e s => if W.isAttr e then k none s else R = (.error e, s) := then_caught m W.isAttr some none s R k
theorem tries_bind {A B : Type} (m : M ω U A) (f : A → M ω U B) (s : ω) (p : B → ω → Prop) (q : Exc U → ω → Prop) : Tries ((m >>= f) s) p q ↔ Tries (m s) (fun a s => Tries (f a s) p q) q := by
  rw [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> simp only [tries_error, tries_ok]
theorem dynItems_iff (R : Out (Exc U) ω β) (k : List PStr × Bool → ω → Prop) : ∀ (l : List (PStr × U)) (acc : List PStr) (s : ω), Then (dynItems W l acc s) R k ↔ DynItems W R k l acc s
  | [], acc, s => by unfold dynItems DynItems; rw [then_pure]
  | (n, v) :: l, acc, s => by
    unfold dynItems DynItems; rw [then_bind, att_iff]
    refine tries_congr (fun b s => ?_) fun e s => ?_
    · dsimp only; exact dynItems_iff R k l _ s
    · dsimp only; rw [then_pure]
theorem dynBases_iff (R : Out (Exc U) ω β) (k : List PStr → ω → Prop) : ∀ (l : List U) (acc : List PStr) (s : ω), Then (dynBases W l acc s) R k ↔ DynBases W R k l acc s
  | [], acc, s => by unfold dynBases DynBases; rw [then_pure]
  | b :: l, acc, s => by
    unfold dynBases DynBases; rw [then_bind, att_iff, tries_bind]
    refine tries_congr (fun d s => tries_congr (fun its s => ?_) fun e s => ?_) fun e s => ?_
    · dsimp only; rw [then_bind, dynItems_iff]
      have : (fun (r : List PStr × Bool) s => Then ((if r.2 = true then dynBases W l r.1 else pure r.1) s) R k) = fun r s => if r.2 = true then DynBases W R k l r.1 s else k r.1 s := by
        funext r s; rw [then_ite, dynBases_iff R k l, then_pure]
      rw [this]
    · dsimp only; rw [then_pure]
    · dsimp only; rw [then_pure]
theorem names_iff (R : Out (Exc U) ω β) (o : U) (k : List PStr × U → ω → Prop) (s : ω) : Then (memberNames W o s) R k ↔ NamesIs W R o k s := by
  unfold memberNames NamesIs Inst isA
  simp only [then_bind, then_ite, then_pure, att_iff, tries_bind, dynBases_iff]
theorem fromMro_iff (R : Out (Exc U) ω β) (key : PStr) (k : Option U → ω → Prop) : ∀ (l : List U) (s : ω), Then (fromMro W key l s) R k ↔ FromMro W R key k l s
  | [], s => by unfold fromMro FromMro; rw [then_pure]
  | b :: l, s => by unfold fromMro FromMro; simp only [then_bind, then_ite, then_pure, fromMro_iff R key k l]
theorem loop_iff (getter : U → PStr → M ω U U) (R : Out (Exc U) ω β) (o p mro : U) (k : List (PStr × U) → ω → Prop) :
    ∀ (l seen : List PStr) (acc : List (PStr × U)) (s : ω), Then (memberLoop W getter o p mro l seen acc s) R k ↔ LoopIs W getter R o p mro k l seen acc s
  | [], seen, acc, s => by unfold memberLoop LoopIs; rw [then_pure]
  | key :: l, seen, acc, s => by
    unfold memberLoop LoopIs wanted
    have ih := loop_iff getter R o p mro k l
    have t : (fun (v : Option U) s => Then ((match v with | none => memberLoop W getter o p mro l seen acc | some v => do let b ← or_ (not_ (W.truth p)) (do W.truth (← W.call p [v])); memberLoop W getter o p mro l (key :: seen) (if b then acc ++ [(key, v)] else acc) : M ω U (List (PStr × U))) s) R k) =
        fun v s => match v with
          | none => LoopIs W getter R o p mro k l seen acc s
          | some v => Then (W.truth p s) R fun b s => if b then Then (W.call p [v] s) R fun x s => Then (W.truth x s) R fun b s => LoopIs W getter R o p mro k l (key :: seen) (if b then acc ++ [(key, v)] else acc) s
            else LoopIs W getter R o p mro k l (key :: seen) (acc ++ [(key, v)]) s := by
      funext v s
      cases v with
      | none => exact propext (ih _ _ _)
      | some v =>
        dsimp only
        simp only [then_bind, or_iff', not_iff', ih]
        refine propext (then_congr fun b s => ?_)
        cases b <;> simp
    rw [then_bind, t]
    unfold oneMember
    rw [then_bind, att_iff]
    refine tries_congr (fun v s => ?_) fun e s => ?_
    · dsimp only; rw [then_ite, then_bind, then_pure]; simp only [decide_eq_true_eq, fromMro_iff]
    · dsimp only; rw [then_bind]; simp only [fromMro_iff]
theorem membersE (getter : U → PStr → M ω U U) : Only (MembersIs W getter) (membersOf W getter) := only fun i s R k => by
  unfold MembersIs membersOf
  simp only [then_bind, names_iff, loop_iff, then_pure, stable_iff, exists_eq_left]
end
end PyLean.CoreLibs.InspectMod
