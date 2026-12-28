import PyLean.TextLibs.Rt.Opt

/-! Loops of the world of `Val.lean` whose passes open loops of their own: a rule with an invariant about the objects. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- The iterators that were open are as they were. -/
def Keeps (s s' : St) : Prop := s.top ≤ s'.top ∧ ∀ j < s.top, s'.its j = s.its j
theorem Keeps.rfl {s : St} : Keeps s s := ⟨Nat.le_refl _, fun _ _ => by rfl⟩
theorem Keeps.trans {a b c : St} (h : Keeps a b) (h' : Keeps b c) : Keeps a c := ⟨Nat.le_trans h.1 h'.1, fun j m => (h'.2 j (Nat.lt_of_lt_of_le m h.1)).trans (h.2 j m)⟩
theorem Keeps.heap {s : St} (h : Heap) : Keeps s { s with heap := h } := ⟨Nat.le_refl _, fun _ _ => by rfl⟩
/-- `I l b h`: what is so before the items `l` are met. -/
theorem for_inv {α : Type} {W : World St V} (hW : W.next = nextV) {body : α → V → Mv α} (I : List V → α → Heap → Prop)
    (hb : ∀ x l b s, I (x :: l) b s.heap → ∃ b' s', body b x s = (.ok b', s') ∧ I l b' s'.heap ∧ Keeps s s') (k : Nat) :
    ∀ (l : List V) (n : Nat) (b : α) (s : St), l.length < n → k < s.top → s.its k = l → I l b s.heap →
      ∃ b' s', forX W body (.it k) n b s = (.ok b', s') ∧ I [] b' s'.heap ∧ s.top ≤ s'.top ∧ ∀ j < k, s'.its j = s.its j
  | [], n + 1, b, s, _, _, h, hi => ⟨b, s, for_nil hW h, hi, Nat.le_refl _, fun _ _ => rfl⟩
  | x :: l, n + 1, b, s, hn, ht, h, hi => by
    obtain ⟨b1, s1, e, i1, k1⟩ := hb x l b (pop s k l) (by simpa using hi)
    obtain ⟨b2, s2, e2, i2, t2, k2⟩ := for_inv hW I hb k l n b1 s1 (by simp at hn; omega) (Nat.lt_of_lt_of_le ht (by simpa using k1.1)) (by rw [k1.2 k (by simpa using ht)]; simp) i1
    refine ⟨b2, s2, ?_, i2, Nat.le_trans (by simpa using k1.1) t2, fun j hj => ?_⟩
    · rw [for_cons hW h, e]; exact e2
    · rw [k2 j hj, k1.2 j (by simp; omega)]; simp [pop]; intro h; omega
  | _, 0, _, _, hn, _, _, _ => absurd hn (by omega)
/-- `for x in l` for a list -/
theorem over_inv {α : Type} {W : World St V} (hW : W.next = nextV) {body : α → V → Mv α} (I : List V → α → Heap → Prop)
    (hb : ∀ x l b s, I (x :: l) b s.heap → ∃ b' s', body b x s = (.ok b', s') ∧ I l b' s'.heap ∧ Keeps s s') {v : V} (l : List V) (hi : W.call "iter(_)" [v] = openIt l) (n : Nat) (b : α) (s : St) (hn : l.length < n) (h : I l b s.heap) :
    ∃ b' s', over W n v b body s = (.ok b', s') ∧ I [] b' s'.heap ∧ Keeps s s' := by
  obtain ⟨b', s', e, i, t, q⟩ := for_inv hW I hb s.top l n b (begun s l) hn (by simp [begun]) (by simp) (by simpa using h)
  refine ⟨b', s', ?_, i, Nat.le_trans (by simp [begun]) t, fun j hj => ?_⟩
  · unfold over; rw [bind_run, hi, openIt_run]; exact e
  · rw [q j hj]; simp [begun]; intro h; omega
/-- A list that is made of the results for each text -/
theorem over_map {β : Type} {W : World St V} (hW : W.next = nextV) {body : List β → V → Mv (List β)} {G : T → β} {v : V} (l : List T) (hi : W.call "iter(_)" [v] = openIt (l.map .str)) (n : Nat) (s : St) (hn : l.length < n)
    (hb : ∀ b t s1, t ∈ l → s1.heap = s.heap → body b (.str t) s1 = (.ok (b ++ [G t]), s1)) : ∃ s', over W n v [] body s = (.ok (l.map G), s') ∧ s'.heap = s.heap ∧ Keeps s s' := by
  obtain ⟨b', s', e, ⟨a, e1, e2, e3⟩, q⟩ := over_inv hW (body := body) (fun r b h => ∃ a c, l = a ++ c ∧ r = c.map V.str ∧ b = a.map G ∧ h = s.heap) (by
    rintro x r b s1 ⟨a, c, h1, h2, h3, h4⟩
    cases c with
    | nil => simp at h2
    | cons t c =>
      simp at h2; obtain ⟨rfl, rfl⟩ := h2
      exact ⟨_, s1, hb b t s1 (by rw [h1]; simp) h4, ⟨a ++ [t], c, by simp [h1], rfl, by simp [h3], h4⟩, .rfl⟩) (l.map .str) hi n [] s (by simpa using hn) ⟨[], l, rfl, rfl, rfl, rfl⟩
  obtain ⟨e3, e4, e5⟩ := e3
  have : e1 = [] := by cases e1 with | nil => rfl | cons a b => simp at e3
  subst this; simp at e2; subst e2
  exact ⟨s', by rw [e, e4], e5, q⟩
/-- `run` under a name that no other module has -/
macro "vrun" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [rrun, ↓bind_run, ↓pure_run, ↓raise_run, ↓ite_run, ↓PyLean.TextLibs.Sh.do_, PyLean.TextLibs.Sh.asks, PyLean.TextLibs.Sh.fail, PyLean.TextLibs.Sh.World.s, look, also, alsoT, Option.getD_some, Option.getD_none, String.reduceEq, reduceCtorEq, false_implies, implies_true, forall_const, List.cons.injEq, and_false, false_and, and_true, true_and, reduceIte, Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, Nat.reduceAdd, Nat.reduceEqDiff, Nat.zero_add, ne_eq, not_false_eq_true, $l,*])
macro "vrun" "[" l:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| simp only [rrun, ↓bind_run, ↓pure_run, ↓raise_run, ↓ite_run, ↓PyLean.TextLibs.Sh.do_, PyLean.TextLibs.Sh.asks, PyLean.TextLibs.Sh.fail, PyLean.TextLibs.Sh.World.s, look, also, alsoT, Option.getD_some, Option.getD_none, String.reduceEq, reduceCtorEq, false_implies, implies_true, forall_const, List.cons.injEq, and_false, false_and, and_true, true_and, reduceIte, Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, Nat.reduceAdd, Nat.reduceEqDiff, Nat.zero_add, ne_eq, not_false_eq_true, $l,*] at $h:ident)
/-- The world of values with other `len` and other attributes: those of objects with a `__len__`, and those of modules -/
def vX (l : Tbl) (t : TTbl) (g : List (String × V)) (nu : String → List V → Mv Int) (at_ : String → V → Mv V) : World St V := { vW l t g with num := nu, attr := at_ }
section
variable (l : Tbl) (t : TTbl) (g : List (String × V)) (nu : String → List V → Mv Int) (at_ : String → V → Mv V)
@[rrun] theorem x_call (n : String) (a : List V) : (vX l t g nu at_).call n a = (l n a).getD unmodelled := rfl
@[rrun] theorem x_test (n : String) (a : List V) : (vX l t g nu at_).test n a = match t n a with | some b => pure b | none => unmodelled := rfl
@[rrun] theorem x_attr : (vX l t g nu at_).attr = at_ := rfl
@[rrun] theorem x_setattr : (vX l t g nu at_).setattr = setV := rfl
@[rrun] theorem x_none : (vX l t g nu at_).none = .none := rfl
@[rrun] theorem x_bool : (vX l t g nu at_).bool = .bool := rfl
@[rrun] theorem x_int : (vX l t g nu at_).int = .int := rfl
@[rrun] theorem x_str : (vX l t g nu at_).str = .str := rfl
@[rrun] theorem x_tup : (vX l t g nu at_).tup = .tup := rfl
@[rrun] theorem x_lst : (vX l t g nu at_).lst = .lst := rfl
@[rrun] theorem x_glob (n : String) : (vX l t g nu at_).glob n = (look n g).getD (.name n) := rfl
@[rrun] theorem x_clo : (vX l t g nu at_).clo = .clo := rfl
@[rrun] theorem x_exc : (vX l t g nu at_).exc = .exc := rfl
@[rrun] theorem x_isNone : (vX l t g nu at_).isNone = isNoneV := rfl
@[rrun] theorem x_same : (vX l t g nu at_).same = sameV := rfl
@[rrun] theorem x_isExc : (vX l t g nu at_).isExc = isExcV := rfl
@[rrun] theorem x_num : (vX l t g nu at_).num = nu := rfl
@[rrun] theorem x_truth : (vX l t g nu at_).truth = truthM := rfl
@[rrun] theorem x_text : (vX l t g nu at_).text = textV := rfl
@[rrun] theorem x_repr : (vX l t g nu at_).repr = reprM := rfl
@[rrun] theorem x_items : (vX l t g nu at_).items = itemsV := rfl
@[rrun] theorem x_pair : (vX l t g nu at_).pair = pairV := rfl
@[rrun] theorem x_triple : (vX l t g nu at_).triple = tripleV := rfl
@[rrun] theorem x_next : (vX l t g nu at_).next = nextV := rfl
end
theorem set_same (h : Heap) (k : Nat) (a : String) (v : V) (e : h k a = some v) : h.set k a v = h := by funext j b; unfold Heap.set; split; (rename_i c; rw [c.1, c.2, e]); rfl
theorem set_set (h : Heap) (k : Nat) (a : String) (v w : V) : (h.set k a v).set k a w = h.set k a w := by funext j b; unfold Heap.set; split <;> rfl
/-- `m` after the objects have been changed by `H` -/
def afterH {α : Type} (H : Heap → Heap) (m : Mv α) : Mv α := fun s => m { s with heap := H s.heap }
@[rrun] theorem afterH_run {α : Type} (H : Heap → Heap) (m : Mv α) (s : St) : afterH H m s = m { s with heap := H s.heap } := rfl
end PyLean.TextLibs.Rt
