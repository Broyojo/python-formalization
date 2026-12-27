import PyLean.TextLibs.Em.AddrTape
import PyLean.TextLibs.Gp.Prefix

/-! Running the parser on a text: what the parts that all methods share do, and the rules for sequences and loops. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {α β : Type}

/-- `m` gives a value and no exception, and `Q` holds of it and of the parser after it. -/
def Runs (m : JM Ps V α) (s : Ps) (Q : α → Ps → Prop) : Prop := ∃ a s', m s = (.ok a, s') ∧ Q a s'

theorem Runs.bind {m : JM Ps V α} {f : α → JM Ps V β} {s : Ps} {Q : α → Ps → Prop} {Q' : β → Ps → Prop} (h : Runs m s Q)
    (h' : ∀ a s', Q a s' → Runs (f a) s' Q') : Runs (m >>= f) s Q' := by
  obtain ⟨a, s1, e, q⟩ := h
  obtain ⟨b, s2, e2, q2⟩ := h' a s1 q
  exact ⟨b, s2, by rw [bind_run, e]; exact e2, q2⟩
theorem Runs.pure {a : α} {s : Ps} {Q : α → Ps → Prop} (h : Q a s) : Runs (Pure.pure a : JM Ps V α) s Q := ⟨a, s, rfl, h⟩
theorem Runs.mono {m : JM Ps V α} {s : Ps} {Q Q' : α → Ps → Prop} (h : Runs m s Q) (h' : ∀ a s', Q a s' → Q' a s') : Runs m s Q' := by
  obtain ⟨a, s1, e, q⟩ := h; exact ⟨a, s1, e, h' a s1 q⟩
theorem Runs.of {m : JM Ps V α} {s s' : Ps} {a : α} {Q : α → Ps → Prop} (h : m s = (.ok a, s')) (q : Q a s') : Runs m s Q := ⟨a, s', h, q⟩
/-- A first step whose outcome is known. -/
theorem Runs.step {m : JM Ps V α} {f : α → JM Ps V β} {s s' : Ps} {a : α} {Q' : β → Ps → Prop} (h : m s = (.ok a, s'))
    (h' : Runs (f a) s' Q') : Runs (m >>= f) s Q' := Runs.bind (Q := fun b t => b = a ∧ t = s') ⟨a, s', h, rfl, rfl⟩ fun _ _ ⟨e, e'⟩ => e ▸ e' ▸ h'

/-- `if test: … else: …` -/
theorem Runs.test {m : JM Ps V Bool} {P : Prop} [Decidable P] {x y : JM Ps V β} {s : Ps} {Q : β → Ps → Prop} (h : m s = (.ok (decide P), s))
    (t : P → Runs x s Q) (e : ¬P → Runs y s Q) : Runs (m >>= fun c => if c = true then x else y) s Q := by
  refine Runs.step h ?_
  by_cases p : P
  · simpa only [p, decide_true, ite_true] using t p
  · simpa only [p, decide_false, Bool.false_eq_true, ite_false] using e p

/-- After a pass: `I` holds and `μ` is below `n`, or the loop has ended with `Q`. -/
@[reducible] def Goes (I : β → Ps → Prop) (μ : β → Ps → Nat) (Q : α → Ps → Prop) (n : Nat) : β ⊕ α → Ps → Prop
  | .inl v, s => I v s ∧ μ v s < n
  | .inr a, s => Q a s

/-- Every pass keeps `I` and makes `μ` smaller, or ends the loop with `Q`. -/
theorem Runs.loop {pass : β → JM Ps V (β ⊕ α)} (I : β → Ps → Prop) (μ : β → Ps → Nat) {Q : α → Ps → Prop}
    (h : ∀ v s, I v s → Runs (pass v) s (Goes I μ Q (μ v s))) :
    ∀ (n : Nat) (v : β) (s : Ps), I v s → μ v s < n → Runs (whileX pass n v) s Q
  | 0, _, _, _, h => by omega
  | n + 1, v, s, hi, hn => by
    rw [whileX]
    refine (h v s hi).bind fun r s' q => ?_
    cases r with
    | inl v' => exact Runs.loop I μ h n v' s' q.1 (by have := q.2; omega)
    | inr a => exact Runs.pure q
end

/-! ### Primitive steps -/

/-- The field has a length that a `str` can have and that the fuel `F` covers, and the position is not negative. -/
structure Ok (F : Nat) (s : Ps) : Prop where
  small : (s.field.length : Int) ≤ ssizeMax
  fuel : 2 * s.field.length + 2 ≤ F
  low : 0 ≤ s.pos

/-- From `s` to `s'` the field is the same, the position has not gone back, and `s'` is in order. -/
structure Fwd (F : Nat) (s s' : Ps) : Prop where
  field : s'.field = s.field
  pos : s.pos ≤ s'.pos
  ok : Ok F s'

theorem Fwd.refl {F : Nat} {s : Ps} (h : Ok F s) : Fwd F s s := ⟨rfl, Int.le_refl _, h⟩
theorem Fwd.trans {F : Nat} {a b c : Ps} (h : Fwd F a b) (h' : Fwd F b c) : Fwd F a c := ⟨h'.field.trans h.field, Int.le_trans h.pos h'.pos, h'.ok⟩

/-- How much of the field is left. -/
def rem (s : Ps) : Nat := (s.field.length - s.pos).toNat
/-- The character at the position; 0 at the end. -/
def ch (s : Ps) : Nat := s.field.getD s.pos.toNat 0
def More (s : Ps) : Prop := s.pos < s.field.length

variable {F : Nat}
theorem Fwd.left {s s' : Ps} (h : Fwd F s s') : rem s' ≤ rem s := by
  have := h.pos; unfold rem; rw [h.field]; omega
theorem more_rem {s : Ps} : More s ↔ 0 < rem s := by unfold More rem; omega
/-- The position is the same, and so what is left, or less is left, or both are at the end. -/
theorem Fwd.same {s s' : Ps} (h : Fwd F s s') (m : More s) : s'.pos = s.pos ∧ rem s' = rem s ∧ ch s' = ch s ∧ More s' ∨ rem s' < rem s := by
  have hp := h.pos
  by_cases e : s'.pos = s.pos
  · exact .inl ⟨e, by unfold rem; rw [h.field, e], by unfold ch; rw [h.field, e], by unfold More; rw [h.field, e]; exact m⟩
  · refine .inr ?_
    unfold More at m; unfold rem; rw [h.field]; omega

section
variable (b : String → List V → JM Ps V V)

theorem me_pos (s : Ps) : (adAt b).getattr me "pos" s = (.ok (.int s.pos), s) := rfl
theorem me_field (s : Ps) : (adAt b).getattr me "field" s = (.ok (.str s.field), s) := rfl

theorem p_lt (s : Ps) : posCmp (adAt b) "<" me s = (.ok (decide (s.pos < s.field.length)), s) := rfl
theorem p_ge (s : Ps) : posCmp (adAt b) ">=" me s = (.ok (decide (s.pos ≥ s.field.length)), s) := rfl

theorem p_item (s : Ps) (h : Ok F s) (m : More s) : (adAt b).op .item [.str s.field, .int s.pos] s = (.ok (.str [ch s]), s) := by
  have hp : s.pos = ((s.pos.toNat : Nat) : Int) := by have := h.low; omega
  have hl : s.pos.toNat < s.field.length := by unfold More at m; have := h.low; omega
  show ((itemAt (s.field.map fun c => .str [c]) s.pos "string" { tape := [] }).1, s) = _
  rw [hp, itemAt_ok _ _ (by simpa using hl) (by have := h.small; omega)]
  simp only [List.getElem_map, ch]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl

theorem p_cur (s : Ps) (h : Ok F s) (m : More s) : cur (adAt b) me s = (.ok (.str [ch s]), s) := by
  unfold cur
  rw [bind_run, me_field]
  show (((adAt b).getattr me "pos") >>= fun p => (adAt b).op .item [.str s.field, p]) s = _
  rw [bind_run, me_pos]
  exact p_item b s h m

theorem p_eq (s : Ps) (x y : PStr) : eqX (adAt b) (.str x) (.str y) s = (.ok (decide (x = y)), s) := by
  show ((.ok (decide (V.str x = V.str y)), s) : Out Ps V Bool) = _
  simp [V.str.injEq]
theorem p_ne (s : Ps) (x y : PStr) : cmpB (adAt b) "!=" (.str x) (.str y) s = (.ok (decide (x ≠ y)), s) := by
  show ((.ok (decide (V.str x ≠ V.str y)), s) : Out Ps V Bool) = _
  simp [V.str.injEq]

theorem p_is (s : Ps) (h : Ok F s) (m : More s) (c : String) (k : Nat) (hc : cs c = [k]) : isCh (adAt b) me c s = (.ok (decide (ch s = k)), s) := by
  unfold isCh
  rw [bind_run, p_cur b s h m]
  show eqX (adAt b) (.str [ch s]) (.str (cs c)) s = _
  rw [p_eq, hc]; simp

theorem find1P (c : Nat) : ∀ p : PStr, (findT [c] p).isSome = p.contains c
  | [] => by simp [findT]
  | d :: p => by
    have ih := find1P c p
    rw [findT, List.contains_cons]
    by_cases h : c = d
    · subst h; simp [List.isPrefixOf]
    · have : [c].isPrefixOf (d :: p) = false := by simp [List.isPrefixOf, h]
      rw [this]; simp only [Bool.false_eq_true, ite_false, Option.isSome_map, ih]; simp [h]

theorem p_inB (s : Ps) (c : Nat) (t : PStr) : inB (adAt b) (.str [c]) (.str t) s = (.ok (t.contains c), s) := by
  show ((.ok (findT [c] t).isSome, s) : Out Ps V Bool) = _
  rw [find1P]

theorem p_in (s : Ps) (h : Ok F s) (m : More s) (t : PStr) : curIn (adAt b) me (.str t) s = (.ok (decide (ch s ∈ t)), s) := by
  unfold curIn
  rw [bind_run, p_cur b s h m]
  exact (p_inB b s _ _).trans (by simp)
theorem p_attr (s : Ps) (h : Ok F s) (m : More s) (name : String) (t : PStr) (ha : (adAt b).getattr me name s = (.ok (.str t), s)) :
    curInAttr (adAt b) me name s = (.ok (decide (ch s ∈ t)), s) := by
  unfold curInAttr
  rw [bind_run, p_cur b s h m]
  show ((adAt b).getattr me name >>= fun c => inB (adAt b) (.str [ch s]) c) s = _
  rw [bind_run, ha]
  exact (p_inB b s _ _).trans (by simp)

theorem p_adv (s : Ps) : adv (adAt b) me s = (.ok (), { s with pos := s.pos + 1 }) := rfl

/-- `self.pos += 1` -/
theorem r_adv {s : Ps} (h : Ok F s) : Runs (adv (adAt b) me) s fun _ s' => Fwd F s s' ∧ (More s → rem s' < rem s) :=
  ⟨(), _, p_adv b s, ⟨rfl, by show s.pos ≤ s.pos + 1; omega, h.small, h.fuel, by have := h.low; show 0 ≤ s.pos + 1; omega⟩,
    fun m => by unfold More at m; show (s.field.length - (s.pos + 1)).toNat < (s.field.length - s.pos).toNat; omega⟩

/-- `''.join(l)` for texts. -/
theorem p_join (s : Ps) (sep : PStr) (l : List PStr) : (adAt b).op (.meth "join") [.str sep, .list (.chain (l.map .str))] s = (.ok (.str (joinT sep l)), s) := by
  have bad : ∀ (k : Nat) (l : List PStr), badItem k (l.map .str) = none := by
    intro k l; induction l generalizing k with
    | nil => rfl
    | cons a l ih => exact ih (k + 1)
  show ((emOp (.meth "join") [.str sep, .list (.chain (l.map .str))] { tape := [] }).1, s) = _
  simp only [emOp]
  rw [items_chain, bad]
  simp [pure_run, Function.comp_def]
end

end PyLean.TextLibs.Em
