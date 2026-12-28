import PyLean.CoreLibs.ValMod.Rich

/-! `for` loops whose bodies change the lists that were there before, or make new ones -/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

abbrev Cells := List (List V)
/-- The loop over the values and the lists `P` that were there before it -/
def runP {β γ : Type} (step : β → Cells → V → (β ⊕ γ) × Cells) (fin : β → γ) : List V → β → Cells → γ × Cells
  | [], b, P => (fin b, P)
  | x :: r, b, P => match step b P x with | (.inl b, P) => runP step fin r b P | (.inr c, P) => (c, P)
section
variable {l : Tbl St} {t : TTbl} {g : List (String × V)} {e : Ext}
theorem over_big {β γ : Type} (n : Nat) (o : V) (xs : List V) (A : List (String × V)) (P : Cells) (ho : ((also iterT l "iter(_)" [o]).getD unmodelled) ⟨A, P⟩ = (.ok (cellV P.length), ⟨A, P ++ [xs]⟩)) (hn : xs.length < n) (b : β)
    (body : β → V → M St V (β ⊕ γ)) (fin : β → γ) (step : β → Cells → V → (β ⊕ γ) × Cells)
    (hb : ∀ b, ∀ x ∈ xs, ∀ Q, Q.length = P.length → (step b Q x).2.length = P.length ∧ ∀ r c, ∃ c', body b x ⟨A, Q ++ r :: c⟩ = (.ok (step b Q x).1, ⟨A, (step b Q x).2 ++ r :: c'⟩)) :
    ∃ c, overE (vX l t g e) n o b body fin ⟨A, P⟩ = (.ok (runP step fin xs b P).1, ⟨A, (runP step fin xs b P).2 ++ c⟩) := by
  have key : ∀ (f : β → M St V (β ⊕ γ)), (∀ b s0 x s', (vI l t g).next (cellV P.length) s0 = (.ok (some x), s') → f b s0 = body b x s') → (∀ b s0 s', (vI l t g).next (cellV P.length) s0 = (.ok none, s') → f b s0 = (.ok (.inr (fin b)), s')) →
      ∀ (n : Nat) (xs : List V), (∀ b, ∀ x ∈ xs, ∀ Q, Q.length = P.length → (step b Q x).2.length = P.length ∧ ∀ r c, ∃ c', body b x ⟨A, Q ++ r :: c⟩ = (.ok (step b Q x).1, ⟨A, (step b Q x).2 ++ r :: c'⟩)) → xs.length < n →
      ∀ b Q c, Q.length = P.length → ∃ c', whileX (vI l t g) f n b ⟨A, Q ++ xs :: c⟩ = (.ok (runP step fin xs b Q).1, ⟨A, (runP step fin xs b Q).2 ++ c'⟩) := by
    intro f h1 h2 n
    have hget : ∀ (Q : Cells) (xs : List V) (c : Cells), Q.length = P.length → (Q ++ xs :: c)[P.length]? = some xs := fun Q xs c hq => by rw [← hq]; simp
    have hset : ∀ (Q : Cells) (xs r : List V) (c : Cells), Q.length = P.length → (Q ++ xs :: c).set P.length r = Q ++ r :: c := fun Q xs r c hq => by rw [← hq]; simp
    have nx : ∀ v s, (vI l t g).next v s = nextV v s := fun _ _ => rfl
    have hc : cellOf (cellV P.length) = some P.length := by simp [cellOf, cellV]
    induction n with
    | zero => intro xs _ h; cases h
    | succ n ih =>
      intro xs hb hn b Q c hq
      unfold whileX
      rw [bind_run]
      cases xs with
      | nil =>
        rw [h2 b _ ⟨A, Q ++ [] :: c⟩ (by rw [nx]; unfold nextV; rw [hc]; dsimp only; rw [hget Q [] c hq])]
        exact ⟨[] :: c, rfl⟩
      | cons x r =>
        obtain ⟨h3, h4⟩ := hb b x (by simp) Q hq
        obtain ⟨c1, h5⟩ := h4 r c
        rw [h1 b _ x ⟨A, Q ++ r :: c⟩ (by rw [nx]; unfold nextV; rw [hc]; dsimp only; rw [hget Q (x :: r) c hq]; dsimp only; rw [hset Q (x :: r) r c hq]), h5]
        dsimp only
        unfold runP
        generalize hs : step b Q x = p at h3
        obtain ⟨p1, p2⟩ := p
        cases p1 with
        | inr v => exact ⟨r :: c1, rfl⟩
        | inl b' => exact ih r (fun b x hx => hb b x (by simp [hx])) (by simp at hn; omega) b' p2 c1 h3
  rw [overE_x]
  unfold overE
  rw [bind_run]
  have : (vI l t g).call "iter(_)" [o] ⟨A, P⟩ = (.ok (cellV P.length), ⟨A, P ++ [xs]⟩) := ho
  rw [this]
  dsimp only
  refine key _ (fun b s0 x s' h => ?_) (fun b s0 s' h => ?_) n xs hb hn b P [] rfl
  · rw [bind_run, h]
  · rw [bind_run, h]; rfl
/-- The same with a property `I` of the items that are left, the values and the lists, which each round keeps and the next one may use -/
theorem over_inv {β γ : Type} (n : Nat) (o : V) (xs : List V) (A : List (String × V)) (P : Cells) (ho : ((also iterT l "iter(_)" [o]).getD unmodelled) ⟨A, P⟩ = (.ok (cellV P.length), ⟨A, P ++ [xs]⟩)) (hn : xs.length < n) (b : β)
    (body : β → V → M St V (β ⊕ γ)) (fin : β → γ) (step : β → Cells → V → (β ⊕ γ) × Cells) (I : List V → β → Cells → Prop) (h0 : I xs b P)
    (hb : ∀ b x r Q, I (x :: r) b Q → Q.length = P.length → (step b Q x).2.length = P.length ∧ (∀ b', (step b Q x).1 = .inl b' → I r b' (step b Q x).2) ∧ ∀ r c, ∃ c', body b x ⟨A, Q ++ r :: c⟩ = (.ok (step b Q x).1, ⟨A, (step b Q x).2 ++ r :: c'⟩)) :
    ∃ c, overE (vX l t g e) n o b body fin ⟨A, P⟩ = (.ok (runP step fin xs b P).1, ⟨A, (runP step fin xs b P).2 ++ c⟩) := by
  have key : ∀ (f : β → M St V (β ⊕ γ)), (∀ b s0 x s', (vI l t g).next (cellV P.length) s0 = (.ok (some x), s') → f b s0 = body b x s') → (∀ b s0 s', (vI l t g).next (cellV P.length) s0 = (.ok none, s') → f b s0 = (.ok (.inr (fin b)), s')) →
      ∀ (n : Nat) (xs : List V), xs.length < n →
      ∀ b Q c, I xs b Q → Q.length = P.length → ∃ c', whileX (vI l t g) f n b ⟨A, Q ++ xs :: c⟩ = (.ok (runP step fin xs b Q).1, ⟨A, (runP step fin xs b Q).2 ++ c'⟩) := by
    intro f h1 h2 n
    have hget : ∀ (Q : Cells) (xs : List V) (c : Cells), Q.length = P.length → (Q ++ xs :: c)[P.length]? = some xs := fun Q xs c hq => by rw [← hq]; simp
    have hset : ∀ (Q : Cells) (xs r : List V) (c : Cells), Q.length = P.length → (Q ++ xs :: c).set P.length r = Q ++ r :: c := fun Q xs r c hq => by rw [← hq]; simp
    have nx : ∀ v s, (vI l t g).next v s = nextV v s := fun _ _ => rfl
    have hc : cellOf (cellV P.length) = some P.length := by simp [cellOf, cellV]
    induction n with
    | zero => intro xs h; cases h
    | succ n ih =>
      intro xs hn b Q c hI hq
      unfold whileX
      rw [bind_run]
      cases xs with
      | nil =>
        rw [h2 b _ ⟨A, Q ++ [] :: c⟩ (by rw [nx]; unfold nextV; rw [hc]; dsimp only; rw [hget Q [] c hq])]
        exact ⟨[] :: c, rfl⟩
      | cons x r =>
        obtain ⟨h3, h6, h4⟩ := hb b x r Q hI hq
        obtain ⟨c1, h5⟩ := h4 r c
        rw [h1 b _ x ⟨A, Q ++ r :: c⟩ (by rw [nx]; unfold nextV; rw [hc]; dsimp only; rw [hget Q (x :: r) c hq]; dsimp only; rw [hset Q (x :: r) r c hq]), h5]
        dsimp only
        unfold runP
        generalize hs : step b Q x = p at h3 h6
        obtain ⟨p1, p2⟩ := p
        cases p1 with
        | inr v => exact ⟨r :: c1, rfl⟩
        | inl b' => exact ih r (by simp at hn; omega) b' p2 c1 (h6 b' rfl) h3
  rw [overE_x]
  unfold overE
  rw [bind_run]
  have : (vI l t g).call "iter(_)" [o] ⟨A, P⟩ = (.ok (cellV P.length), ⟨A, P ++ [xs]⟩) := ho
  rw [this]
  dsimp only
  refine key _ (fun b s0 x s' h => ?_) (fun b s0 s' h => ?_) n xs hn b P [] h0 rfl
  · rw [bind_run, h]
  · rw [bind_run, h]; rfl
/-- The same, for a loop without an early end that keeps its state as `em` of a value of a type `σ` -/
theorem over_sim {σ β γ : Type} (n : Nat) (o : V) (xs : List V) (A : List (String × V)) (P : Cells) (ho : ((also iterT l "iter(_)" [o]).getD unmodelled) ⟨A, P⟩ = (.ok (cellV P.length), ⟨A, P ++ [xs]⟩)) (hn : xs.length < n) (b : σ)
    (body : β → V → M St V (β ⊕ γ)) (fin : β → γ) (em : σ → β × Cells) (step : σ → V → σ) (he : (em b).2 = P)
    (hl : ∀ s, (em s).2.length = P.length) (hb : ∀ b : σ, ∀ x ∈ xs, ∀ r c, ∃ c', body (em b).1 x ⟨A, (em b).2 ++ r :: c⟩ = (.ok (.inl (em (step b x)).1), ⟨A, (em (step b x)).2 ++ r :: c'⟩)) :
    ∃ c, overE (vX l t g e) n o (em b).1 body fin ⟨A, P⟩ = (.ok (fin (em (xs.foldl step b)).1), ⟨A, (em (xs.foldl step b)).2 ++ c⟩) := by
  have key : ∀ (f : β → M St V (β ⊕ γ)), (∀ b s0 x s', (vI l t g).next (cellV P.length) s0 = (.ok (some x), s') → f b s0 = body b x s') → (∀ b s0 s', (vI l t g).next (cellV P.length) s0 = (.ok none, s') → f b s0 = (.ok (.inr (fin b)), s')) →
      ∀ (n : Nat) (xs : List V), (∀ b : σ, ∀ x ∈ xs, ∀ r c, ∃ c', body (em b).1 x ⟨A, (em b).2 ++ r :: c⟩ = (.ok (.inl (em (step b x)).1), ⟨A, (em (step b x)).2 ++ r :: c'⟩)) → xs.length < n →
      ∀ (b : σ) c, ∃ c', whileX (vI l t g) f n (em b).1 ⟨A, (em b).2 ++ xs :: c⟩ = (.ok (fin (em (xs.foldl step b)).1), ⟨A, (em (xs.foldl step b)).2 ++ c'⟩) := by
    intro f h1 h2 n
    have hget : ∀ (Q : Cells) (xs : List V) (c : Cells), Q.length = P.length → (Q ++ xs :: c)[P.length]? = some xs := fun Q xs c hq => by rw [← hq]; simp
    have hset : ∀ (Q : Cells) (xs r : List V) (c : Cells), Q.length = P.length → (Q ++ xs :: c).set P.length r = Q ++ r :: c := fun Q xs r c hq => by rw [← hq]; simp
    have nx : ∀ v s, (vI l t g).next v s = nextV v s := fun _ _ => rfl
    have hc : cellOf (cellV P.length) = some P.length := by simp [cellOf, cellV]
    induction n with
    | zero => intro xs _ h; cases h
    | succ n ih =>
      intro xs hb hn b c
      unfold whileX
      rw [bind_run]
      cases xs with
      | nil =>
        rw [h2 _ _ ⟨A, (em b).2 ++ [] :: c⟩ (by rw [nx]; unfold nextV; rw [hc]; dsimp only; rw [hget _ [] c (hl b)])]
        exact ⟨[] :: c, rfl⟩
      | cons x r =>
        obtain ⟨c1, h5⟩ := hb b x (by simp) r c
        rw [h1 _ _ x ⟨A, (em b).2 ++ r :: c⟩ (by rw [nx]; unfold nextV; rw [hc]; dsimp only; rw [hget _ (x :: r) c (hl b)]; dsimp only; rw [hset _ (x :: r) r c (hl b)]), h5]
        dsimp only
        exact ih r (fun b x hx => hb b x (by simp [hx])) (by simp at hn; omega) (step b x) c1
  rw [overE_x]
  unfold overE
  rw [bind_run]
  have : (vI l t g).call "iter(_)" [o] ⟨A, P⟩ = (.ok (cellV P.length), ⟨A, P ++ [xs]⟩) := ho
  rw [this]
  dsimp only
  have h0 : P ++ [xs] = (em b).2 ++ [xs] := by rw [he]
  rw [h0]
  refine key _ (fun b s0 x s' h => ?_) (fun b s0 s' h => ?_) n xs hb hn b []
  · rw [bind_run, h]
  · rw [bind_run, h]; rfl
end
end PyLean.CoreLibs.ValMod
