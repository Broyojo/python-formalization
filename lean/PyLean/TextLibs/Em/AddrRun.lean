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

/-- Every pass keeps `I` and makes `μ` smaller, or ends the loop with `Q`. -/
theorem Runs.loop {pass : β → JM Ps V (β ⊕ α)} (I : β → Ps → Prop) (μ : Ps → Nat) {Q : α → Ps → Prop}
    (h : ∀ v s, I v s → Runs (pass v) s fun r s' => match r with | .inl v' => I v' s' ∧ μ s' < μ s | .inr a => Q a s') :
    ∀ (n : Nat) (v : β) (s : Ps), I v s → μ s < n → Runs (whileX pass n v) s Q
  | 0, _, _, _, h => by omega
  | n + 1, v, s, hi, hn => by
    rw [whileX]
    refine (h v s hi).bind fun r s' q => ?_
    cases r with
    | inl v' => exact Runs.loop I μ h n v' s' q.1 (by have := q.2; omega)
    | inr a => exact Runs.pure q
end

/-! ### Primitive steps -/

/-- The field has a length that a `str` can have, the position is between 0 and one more than this length, and `self.commentlist` is there. -/
structure Ok (s : Ps) : Prop where
  small : (s.field.length : Int) ≤ ssizeMax
  low : 0 ≤ s.pos
  high : s.pos ≤ s.field.length + 1
  cl : s.cl < s.heap.length

/-- From `s` to `s'` the field is the same, the position has not gone back, and `s'` is in order. -/
structure Fwd (s s' : Ps) : Prop where
  field : s'.field = s.field
  pos : s.pos ≤ s'.pos
  ok : Ok s'

theorem Fwd.refl {s : Ps} (h : Ok s) : Fwd s s := ⟨rfl, Int.le_refl _, h⟩
theorem Fwd.trans {a b c : Ps} (h : Fwd a b) (h' : Fwd b c) : Fwd a c := ⟨h'.field.trans h.field, Int.le_trans h.pos h'.pos, h'.ok⟩

/-- How much of the field is left. -/
def rem (s : Ps) : Nat := (s.field.length - s.pos).toNat
/-- The character at the position; 0 at the end. -/
def ch (s : Ps) : Nat := s.field.getD s.pos.toNat 0
def More (s : Ps) : Prop := s.pos < s.field.length

theorem rem_fwd {s s' : Ps} (h : Fwd s s') : rem s' ≤ rem s := by
  have := h.pos; have := h.field; unfold rem; rw [h.field]; omega
theorem rem_lt {s s' : Ps} (h : Fwd s s') (m : More s) (hp : s.pos < s'.pos) : rem s' < rem s := by
  unfold rem; unfold More at m; rw [h.field]; omega

section
variable (b : String → List V → JM Ps V V)

theorem me_pos (s : Ps) : (adAt b).getattr me "pos" s = (.ok (.int s.pos), s) := rfl
theorem me_field (s : Ps) : (adAt b).getattr me "field" s = (.ok (.str s.field), s) := rfl

theorem p_lt (s : Ps) : posCmp (adAt b) "<" me s = (.ok (decide (s.pos < s.field.length)), s) := rfl
theorem p_ge (s : Ps) : posCmp (adAt b) ">=" me s = (.ok (decide (s.pos ≥ s.field.length)), s) := rfl

theorem p_item (s : Ps) (h : Ok s) (m : More s) : (adAt b).op .item [.str s.field, .int s.pos] s = (.ok (.str [ch s]), s) := by
  have hp : s.pos = ((s.pos.toNat : Nat) : Int) := by have := h.low; omega
  have hl : s.pos.toNat < s.field.length := by unfold More at m; have := h.low; omega
  show ((itemAt (s.field.map fun c => .str [c]) s.pos "string" { tape := [] }).1, s) = _
  rw [hp, itemAt_ok _ _ (by simpa using hl) (by have := h.small; omega)]
  simp only [List.getElem_map, ch]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl

theorem p_cur (s : Ps) (h : Ok s) (m : More s) : cur (adAt b) me s = (.ok (.str [ch s]), s) := by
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

theorem p_is (s : Ps) (h : Ok s) (m : More s) (c : String) (k : Nat) (hc : cs c = [k]) : isCh (adAt b) me c s = (.ok (decide (ch s = k)), s) := by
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

theorem p_in (s : Ps) (h : Ok s) (m : More s) (t : PStr) : curIn (adAt b) me (.str t) s = (.ok (t.contains (ch s)), s) := by
  unfold curIn
  rw [bind_run, p_cur b s h m]
  exact p_inB b s _ _

theorem p_attr (s : Ps) (h : Ok s) (m : More s) (name : String) (t : PStr) (ha : (adAt b).getattr me name s = (.ok (.str t), s)) :
    curInAttr (adAt b) me name s = (.ok (t.contains (ch s)), s) := by
  unfold curInAttr
  rw [bind_run, p_cur b s h m]
  show ((adAt b).getattr me name >>= fun c => inB (adAt b) (.str [ch s]) c) s = _
  rw [bind_run, ha]
  exact p_inB b s _ _

theorem p_adv (s : Ps) : adv (adAt b) me s = (.ok (), { s with pos := s.pos + 1 }) := rfl

theorem fwd_adv (s : Ps) (h : Ok s) (m : More s) : Fwd s { s with pos := s.pos + 1 } := by
  unfold More at m
  exact ⟨rfl, by show s.pos ≤ s.pos + 1; omega, h.small, by have := h.low; show 0 ≤ s.pos + 1; omega, by show s.pos + 1 ≤ (s.field.length : Int) + 1; omega, h.cl⟩

/-- `self.pos += 1` before the end of the field. -/
theorem r_adv {s : Ps} (h : Ok s) (m : More s) : Runs (adv (adAt b) me) s fun _ s' => Fwd s s' ∧ s.pos < s'.pos ∧ s'.pos = s.pos + 1 ∧ s'.heap = s.heap ∧ s'.cl = s.cl :=
  ⟨(), _, p_adv b s, fwd_adv s h m, by show s.pos < s.pos + 1; omega, rfl, rfl, rfl⟩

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
