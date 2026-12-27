import PyLean.TextLibs.Pp.Spec
import PyLean.TextLibs.ReApi

/-! Laws of `_wrap_bytes_repr` and of the order of `_safe_key` that do not mention how they work. -/

namespace PyLean.TextLibs.Pp

open PyLean PyLean.CoreLibs.Cli

/-! ### `_wrap_bytes_repr` -/

/-- Of two pieces in a row the first is a multiple of 4 long, and with the next 4 bytes it would have more than `w` characters. -/
def Greedy (rep : T → T) (w : Int) : List T → Prop
  | p :: q :: r => 4 ∣ p.length ∧ w < (rep (p ++ q.take 4)).length ∧ Greedy rep w (q :: r)
  | _ => True

/-- Parts of 4, the last perhaps shorter. -/
def Parts : List T → Prop
  | [] => True
  | [p] => p ≠ [] ∧ p.length ≤ 4
  | p :: r => p.length = 4 ∧ Parts r

theorem parts_ok : ∀ o : T, Parts (parts o)
  | [] => trivial
  | [_] | [_, _] | [_, _, _] => by simp [parts, Parts]
  | a :: b :: c :: d :: r => by
    have := parts_ok r
    rw [parts]
    cases h : parts r with
    | nil => simp [Parts]
    | cons x y => rw [h] at this; exact ⟨rfl, this⟩
theorem parts_flatten : ∀ o : T, (parts o).flatten = o
  | [] => rfl
  | [_] | [_, _] | [_, _, _] => rfl
  | a :: b :: c :: d :: r => by rw [parts, List.flatten_cons, parts_flatten r]; rfl
theorem parts_length : ∀ o : T, (parts o).length = (o.length + 3) / 4
  | [] => rfl
  | [_] | [_, _] | [_, _, _] => by simp [parts]
  | a :: b :: c :: d :: r => by rw [parts, List.length_cons, parts_length r]; simp only [List.length_cons]; omega

theorem Parts.tail {p : T} {r : List T} (h : Parts (p :: r)) : Parts r ∧ p ≠ [] ∧ p.length ≤ 4 ∧ (r ≠ [] → p.length = 4) := by
  cases r with
  | nil => exact ⟨trivial, h.1, h.2, fun h => absurd rfl h⟩
  | cons x y =>
    have h1 : p.length = 4 := h.1
    exact ⟨h.2, (fun e => by rw [e] at h1; cases h1), by omega, fun _ => h1⟩

section
variable {rep : T → T} {last al W : Int}

theorem go_flatten : ∀ (ps : List T) (i w : Int) (cur : T), (wrapGo rep last al i w cur ps).flatten = cur ++ ps.flatten
  | [], i, w, cur => by rw [wrapGo]; split <;> simp_all
  | p :: r, i, w, cur => by
    rw [wrapGo]
    generalize (if i = last then w - al else w) = w'
    split
    · rw [List.flatten_append, go_flatten r]; split <;> simp_all
    · rw [go_flatten r]; simp

theorem go_ne : ∀ (ps : List T) (i w : Int) (cur : T), Parts ps → ∀ x ∈ wrapGo rep last al i w cur ps, x ≠ []
  | [], i, w, cur, _, x, h => by rw [wrapGo] at h; split at h <;> simp_all
  | p :: r, i, w, cur, hp, x, h => by
    rw [wrapGo] at h
    generalize (if i = last then w - al else w) = w' at h
    split at h
    · rcases List.mem_append.1 h with h | h
      · split at h <;> simp_all
      · exact go_ne r _ _ _ hp.tail.1 x h
    · exact go_ne r _ _ _ hp.tail.1 x h

/-- A piece has 4 bytes at most, or it fits. -/
theorem go_fits (ha : 0 ≤ al) : ∀ (ps : List T) (i w : Int) (cur : T), Parts ps → w ≤ W → (cur.length ≤ 4 ∨ ((rep cur).length : Int) ≤ W) →
    ∀ x ∈ wrapGo rep last al i w cur ps, x.length ≤ 4 ∨ ((rep x).length : Int) ≤ W
  | [], i, w, cur, _, _, hc, x, h => by rw [wrapGo] at h; split at h <;> simp_all
  | p :: r, i, w, cur, hp, hw, hc, x, h => by
    rw [wrapGo] at h
    have hw' : (if i = last then w - al else w) ≤ W := by split <;> omega
    generalize (if i = last then w - al else w) = w' at h hw'
    split at h
    · rcases List.mem_append.1 h with h | h
      · split at h <;> simp_all
      · exact go_fits ha r _ _ _ hp.tail.1 hw' (.inl hp.tail.2.2.1) x h
    · exact go_fits ha r _ _ _ hp.tail.1 hw' (.inr (by omega)) x h

/-- The first piece begins with what is already there. -/
theorem go_head : ∀ (ps : List T) (i w : Int) (cur : T), cur ≠ [] → ∃ x tl, wrapGo rep last al i w cur ps = (cur ++ x) :: tl ∧ (ps = [] → x = [])
  | [], i, w, cur, h => ⟨[], [], by rw [wrapGo, if_neg h]; simp, fun _ => rfl⟩
  | p :: r, i, w, cur, h => by
    rw [wrapGo]
    generalize (if i = last then w - al else w) = w'
    split
    · exact ⟨[], _, by simp; rfl, nofun⟩
    · obtain ⟨x, tl, e, _⟩ := go_head r (i + 4) w' (cur ++ p) (by simp [h])
      exact ⟨p ++ x, tl, by rw [e]; simp, nofun⟩

theorem go_greedy (ha : 0 ≤ al) : ∀ (ps : List T) (i w : Int) (cur : T), Parts ps → (ps ≠ [] → 4 ∣ cur.length) → (w = W ∨ (w = W - al ∧ last < i)) →
    Greedy rep (W - al) (wrapGo rep last al i w cur ps)
  | [], i, w, cur, _, _, _ => by rw [wrapGo]; split <;> trivial
  | p :: r, i, w, cur, hp, hc, hw => by
    obtain ⟨h1, h2, h3, h4⟩ := hp.tail
    have hw' : (if i = last then w - al else w) = W ∨ ((if i = last then w - al else w) = W - al ∧ last < i + 4) := by split <;> omega
    have hge : W - al ≤ (if i = last then w - al else w) := by omega
    rw [wrapGo]
    generalize (if i = last then w - al else w) = w' at hw' hge ⊢
    split
    · rename_i hb
      have ih := go_greedy ha r (i + 4) w' p h1 (fun h => by rw [h4 h]; exact Nat.dvd_refl 4) hw'
      split
      · exact ih
      · obtain ⟨x, tl, e, hx⟩ := go_head (rep := rep) (last := last) (al := al) r (i + 4) w' p h2
        rw [e] at ih ⊢
        refine ⟨hc nofun, ?_, ih⟩
        have : (p ++ x).take 4 = p := by
          by_cases hr : r = []
          · rw [hx hr, List.append_nil]; exact List.take_of_length_le h3
          · rw [← h4 hr]; simp
        rw [this]; omega
    · exact go_greedy ha r _ _ _ h1 (fun h => by rw [List.length_append, h4 h]; have := hc nofun; omega) hw'

/-- Where the last part begins at `last`, the last piece fits with the allowance. -/
theorem go_last : ∀ (ps : List T) (i : Int) (cur : T), Parts ps → ps ≠ [] → i + 4 * (ps.length - 1 : Int) = last →
    ∀ x, (wrapGo rep last al i W cur ps).getLast? = some x → x.length ≤ 4 ∨ ((rep x).length : Int) ≤ W - al
  | [], _, _, _, h, _, _, _ => absurd rfl h
  | [p], i, cur, hp, _, hi, x, h => by
    have hi : i = last := by simpa using hi
    obtain ⟨_, h2, h3, _⟩ := hp.tail
    rw [wrapGo] at h
    rw [if_pos hi] at h
    split at h
    · rw [wrapGo, if_neg h2, List.getLast?_append] at h
      simp at h; subst h; exact .inl h3
    · rw [wrapGo, if_neg (by simp [h2])] at h
      simp at h; subst h; right; omega
  | p :: q :: r, i, cur, hp, _, hi, x, h => by
    have hn : i ≠ last := by simp only [List.length_cons] at hi; omega
    have hi' : i + 4 + 4 * (((q :: r).length : Int) - 1) = last := by simp only [List.length_cons] at hi ⊢; omega
    rw [wrapGo] at h
    rw [if_neg hn] at h
    split at h
    · obtain ⟨y, tl, e, _⟩ := go_head (rep := rep) (last := last) (al := al) (q :: r) (i + 4) W p hp.tail.2.1
      refine go_last (q :: r) (i + 4) p hp.tail.1 nofun hi' x ?_
      rw [List.getLast?_append, e] at h; rw [e]
      simpa using h
    · exact go_last (q :: r) (i + 4) (cur ++ p) hp.tail.1 nofun hi' x h
end

/-- For every function in the place of `repr`, all bytes, any `width` and `allowance >= 0`: the pieces are not empty, and one after another they are
the bytes; each has at most 4 bytes or fits `width`; each but the last could not have taken 4 bytes more (`Greedy`); and if the number of bytes is
no multiple of 4, the last one has at most 4 or fits `width - allowance`. -/
def WrapLaw : Prop := ∀ (rep : T → T) (o : T) (width allowance : Int), 0 ≤ allowance →
  (wrapBytes rep o width allowance).flatten = o ∧ (∀ p ∈ wrapBytes rep o width allowance, p ≠ [] ∧ (p.length ≤ 4 ∨ ((rep p).length : Int) ≤ width)) ∧
  Greedy rep (width - allowance) (wrapBytes rep o width allowance) ∧
  (o.length % 4 ≠ 0 → ∀ p, (wrapBytes rep o width allowance).getLast? = some p → p.length ≤ 4 ∨ ((rep p).length : Int) ≤ width - allowance)
theorem wrapLaw_proven : WrapLaw := by
  intro rep o width al ha
  have hp := parts_ok o
  refine ⟨by unfold wrapBytes; rw [go_flatten, parts_flatten]; rfl, fun p h => ⟨go_ne _ _ _ _ hp p h, go_fits ha _ _ _ _ hp (Int.le_refl _) (.inl (by simp)) p h⟩,
    go_greedy ha _ _ _ _ hp (fun _ => by simp) (.inl rfl), fun h => ?_⟩
  have hl := parts_length o
  refine go_last _ _ _ hp (fun e => ?_) ?_
  · rw [e] at hl; simp only [List.length_nil] at hl; omega
  · rw [hl]; omega

/-- The last piece leaves room for the closing brackets behind it, whatever the number of bytes is. -/
def LastFits : Prop := ∀ (o : T) (width allowance : Int), 0 ≤ allowance → ∀ p, (wrapBytes PyLean.TextLibs.Re.bytesRepr o width allowance).getLast? = some p →
  p.length ≤ 4 ∨ ((PyLean.TextLibs.Re.bytesRepr p).length : Int) ≤ width - allowance
theorem lastFits_refuted : ¬LastFits := fun h => by
  have := h (List.replicate 24 97) 15 1 (by decide) (List.replicate 12 97) (by decide +kernel)
  revert this; decide +kernel

/-! ### The order of `_safe_key` -/

theorem ltT_irrefl : ∀ a : T, ltT a a = false
  | [] => rfl
  | x :: r => by simp [ltT, ltT_irrefl r]
theorem ltT_trans : ∀ a b c : T, ltT a b = true → ltT b c = true → ltT a c = true
  | _, [], [], _, h => by simp [ltT] at h
  | [], _, _ :: _, _, _ => by simp [ltT]
  | _ :: _, [], _ :: _, h, _ => by simp [ltT] at h
  | _, _ :: _, [], _, h => by simp [ltT] at h
  | x :: a, y :: b, z :: c, h, h' => by
    simp only [ltT] at h h' ⊢
    have ih := ltT_trans a b c
    split at h
    · split at h'
      · rw [if_pos (by omega)]
      · split at h'
        · cases h'
        · rw [if_pos (by omega)]
    · split at h
      · cases h
      · have : x = y := by omega
        subst this
        split at h'
        · rw [if_pos (by omega)]
        · split at h'
          · cases h'
          · rw [if_neg (by omega), if_neg (by omega)]; exact ih h h'
theorem ltT_total : ∀ a b : T, ltT a b = true ∨ a = b ∨ ltT b a = true
  | [], [] => .inr (.inl rfl)
  | [], _ :: _ => .inl rfl
  | _ :: _, [] => .inr (.inr rfl)
  | x :: a, y :: b => by
    simp only [ltT]
    rcases (by omega : x < y ∨ x = y ∨ y < x) with h | h | h
    · left; rw [if_pos h]
    · subst h; simp only [Nat.lt_irrefl, if_false]
      rcases ltT_total a b with h | h | h
      · exact .inl h
      · exact .inr (.inl (by rw [h]))
      · exact .inr (.inr h)
    · right; right; rw [if_pos h]

/-- `_safe_key(a) < _safe_key(b)` gives True. -/
def Less {U O : Type} (W : World U O) (s : PS U O) (a b : O) : Prop := (safeLt W a b s).1 = .ok (W.bool true)

/-- Among objects of which no two can be compared, all of whose classes have names as text, and that are all alive, so that no two have one `id`:
no object is less than itself, the order is transitive, and of two different ones one is less. So `sorted` gives one result. -/
def UnorderableOrder : Prop := ∀ (U O : Type) (W : World U O) (s : PS U O) (name : O → T) (e : PyExc), W.isTypeError e = true →
  (∀ a b, W.lt a b s = (.error e, s)) → (∀ a, W.typeStr a s = (.ok (name a), s)) → (∀ a b, W.id a = W.id b → a = b) → W.bool true ≠ W.bool false →
  (∀ a, ¬Less W s a a) ∧ (∀ a b c, Less W s a b → Less W s b c → Less W s a c) ∧ ∀ a b, a ≠ b → Less W s a b ∨ Less W s b a
theorem unorderableOrder_proven : UnorderableOrder := by
  intro U O W s name e he hl hn hi hb
  have key : ∀ a b, Less W s a b ↔ ltPair (name a) (W.id a) (name b) (W.id b) = true := fun a b => by
    have : safeLt W a b s = (.ok (W.bool (ltPair (name a) (W.id a) (name b) (W.id b))), s) := by
      unfold safeLt exceptX; rw [hl]; simp only [he, if_true, bind_run, hn]; rfl
    unfold Less; rw [this]
    cases ltPair (name a) (W.id a) (name b) (W.id b)
    · simp only [Except.ok.injEq, Bool.false_eq_true, iff_false]; exact fun h => hb h.symm
    · simp
  simp only [key]
  unfold ltPair
  refine ⟨fun a => by simp, fun a b c h h' => ?_, fun a b h => ?_⟩
  · by_cases h1 : name a = name b <;> by_cases h2 : name b = name c
    · simp only [h1, h2, if_true, decide_eq_true_eq] at h h' ⊢; omega
    · rw [if_neg h2] at h'; rw [h1, if_neg h2]; exact h'
    · rw [if_neg h1] at h; rw [← h2, if_neg h1]; exact h
    · rw [if_neg h1] at h; rw [if_neg h2] at h'
      have h3 := ltT_trans _ _ _ h h'
      rw [if_neg fun e => by rw [e, ltT_irrefl] at h3; cases h3]; exact h3
  · by_cases h1 : name a = name b
    · have : W.id a ≠ W.id b := fun e => h (hi a b e)
      simp only [h1, if_true, decide_eq_true_eq]; omega
    · rw [if_neg h1, if_neg (Ne.symm h1)]
      rcases ltT_total (name a) (name b) with h | h | h
      · exact .inl h
      · exact absurd h h1
      · exact .inr h

/-- Ints, floats that are whole numbers, and the empty frozenset. -/
inductive K where
  | int (n : Int)
  | float (n : Int)
  | fset
  | bool (b : Bool)
  | none
  deriving DecidableEq
/-- Numbers are compared by value; a number and a set cannot be compared. -/
def kLt : K → K → M Unit K K
  | .int a, .int b | .int a, .float b | .float a, .int b | .float a, .float b => pure (.bool (decide (a < b)))
  | .fset, .fset => pure (.bool false)
  | _, _ => raise (.typeError "'<' not supported")
def kName : K → T
  | .int _ => cs "<class 'int'>" | .float _ => cs "<class 'float'>" | .fset => cs "<class 'frozenset'>" | .bool _ => cs "<class 'bool'>" | .none => cs "<class 'NoneType'>"
def no {α : Type} : M Unit K α := raise (.named "model" "not used")
def kW (id : K → Int) : World Unit K where
  none := .none
  bool := .bool
  int := .int
  str := fun _ => .none
  isNone := fun o => decide (o = .none)
  id := id
  truth := fun _ => no
  toInt := fun _ => no
  leZero := fun _ => no
  len := fun _ => no
  lt := kLt
  typeStr := fun o => pure (kName o)
  typeName := fun _ => no
  data := fun _ => no
  item := fun _ _ => no
  stdout := no
  newText := no
  getvalue := fun _ => no
  write := fun _ _ => no
  newDict := no
  has := fun _ _ => no
  copy := fun _ => no
  add := fun _ _ => no
  del := fun _ _ => no
  dispatch := fun _ => no
  isDataclass := fun _ => no
  isType := fun _ => no
  paramsRepr := fun _ => no
  hasWrapped := fun _ => no
  isGenerated := fun _ => no
  isTypeError := fun e => match e with | .typeError _ => true | _ => false
/-- The order is transitive on them, so that what is sorted by it does not depend on the order before. -/
def KeyTransitive : Prop := ∀ (id : K → Int) (s : PS Unit K) (a b c : K), Less (kW id) s a b → Less (kW id) s b c → Less (kW id) s a c
theorem keyTransitive_refuted : ¬KeyTransitive := fun h => by
  have := h (fun _ => 0) { depth := .none, stream := .none, sort := .none, underscore := .none, u := () } (.float 5) .fset (.int 1) (by unfold Less; rfl) (by unfold Less; rfl)
  unfold Less at this
  have e : (safeLt (kW fun _ => 0) (.float 5) (.int 1) { depth := .none, stream := .none, sort := .none, underscore := .none, u := () }).1 = .ok (.bool false) := rfl
  rw [e] at this; cases this

end PyLean.TextLibs.Pp
