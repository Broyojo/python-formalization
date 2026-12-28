import PyLean.Sequences.ArrayRepr

/-! `array_repr`, Modules/arraymodule.c:2702-2727, CPython 3.15.2: the text. -/

namespace PyLean.Sequences.ReprMend

open PyLean PyLean.Sequences

/-- `repr(a)` with `T` the name of the type and `c` the typecode: `T('c')` for an empty array; for a
numeric typecode `T('c', [r1, r2, ...])` with the repr of each item, in order, or the exception of the
first item that does not decode, when all before it do; for `u` and `w` `T('c', s)` with `s` the repr of
the string that `tounicode()` gives, or its exception. -/
def ArrayReprTextOf (repr : Arr → Py String) : Prop :=
  ∀ a : Arr,
    (a.items = [] → repr a = .ok (a.tname ++ "('" ++ a.tc.code ++ "')")) ∧
    (a.items ≠ [] → a.tc ≠ .u → a.tc ≠ .w →
      (∀ (n : Nat) (text : Nat → String), a.items.length = n →
        (∀ i, i < n → ∃ x v, a.items[i]? = some x ∧ tcGetitem a.tc x = .ok v ∧ itemRepr v = .ok (text i)) →
        repr a = .ok (a.tname ++ "('" ++ a.tc.code ++ "', [" ++ ", ".intercalate ((List.range n).map text) ++ "])")) ∧
      ∀ pre x post e, a.items = pre ++ x :: post → (∀ y ∈ pre, ∃ v, tcGetitem a.tc y = .ok v) →
        tcGetitem a.tc x = .error e → repr a = .error e) ∧
    (a.items ≠ [] → a.tc = .u ∨ a.tc = .w →
      (∀ s, arrToUnicode a = .ok s →
        repr a = .ok (a.tname ++ "('" ++ a.tc.code ++ "', " ++ cpsStr (UnicodeObj.unicodeRepr s) ++ ")")) ∧
      ∀ e, arrToUnicode a = .error e → repr a = .error e)

def ArrayReprText : Prop := ArrayReprTextOf arrRepr

theorem mapM_get {α β : Type} (f : α → Py β) : ∀ (l : List α) (r : List β), l.length = r.length →
    (∀ (i : Nat) (x : α) (y : β), l[i]? = some x → r[i]? = some y → f x = .ok y) → l.mapM f = .ok r
  | [], [], _, _ => rfl
  | x :: l, y :: r, hl, h => by
    rw [List.mapM_cons, h 0 x y rfl rfl, mapM_get f l r (by simpa using hl) (fun i a b h1 h2 => h (i + 1) a b h1 h2)]
    rfl

theorem mapM_fail {α β : Type} (f : α → Py β) (x : α) (post : List α) (e : PyExc) (hx : f x = .error e) :
    ∀ pre : List α, (∀ y ∈ pre, ∃ v, f y = .ok v) → (pre ++ x :: post).mapM f = .error e
  | [], _ => by rw [List.nil_append, List.mapM_cons, hx]; rfl
  | y :: pre, h => by
    obtain ⟨v, hv⟩ := h y (by simp)
    rw [List.cons_append, List.mapM_cons, hv, mapM_fail f x post e hx pre fun z hz => h z (by simp [hz])]
    rfl

theorem arrayReprText_proven : ArrayReprText := by
  intro a
  refine ⟨fun h => ?_, fun h hu hw => ⟨fun n text hn ht => ?_, fun pre x post e hi hp hx => ?_⟩, fun h hc => ⟨fun s hs => ?_, fun e he => ?_⟩⟩
  · simp [arrRepr, h, pure, Except.pure, toString]
  all_goals have hl : ¬ a.items.length = 0 := by simpa using h
  · have hget : ∀ i : Nat, ∃ v, i < n → ∃ x, a.items[i]? = some x ∧ tcGetitem a.tc x = .ok v ∧ itemRepr v = .ok (text i) := by
      intro i
      by_cases hi : i < n
      · obtain ⟨x, v, h1, h2, h3⟩ := ht i hi
        exact ⟨v, fun _ => ⟨x, h1, h2, h3⟩⟩
      · exact ⟨.int 0, fun h => absurd h hi⟩
    obtain ⟨val, hval⟩ := Classical.axiomOfChoice hget
    have e1 : a.items.mapM (tcGetitem a.tc) = .ok ((List.range n).map val) := by
      apply mapM_get _ _ _ (by simp [hn])
      intro i x y h1 h2
      have hi : i < n := by rw [← hn]; exact (List.getElem?_eq_some_iff.1 h1).1
      obtain ⟨x', h3, h4, _⟩ := hval i hi
      rw [h1] at h3; cases h3
      simp [hi] at h2
      rw [h4, h2]
    have e2 : ((List.range n).map val).mapM itemRepr = .ok ((List.range n).map text) := by
      apply mapM_get _ _ _ (by simp)
      intro i x y h1 h2
      by_cases hi : i < n
      · simp [hi] at h1 h2
        rw [← h1, ← h2]
        exact (hval i hi).choose_spec.2.2
      · simp [hi] at h1
    simp only [arrRepr, hl, hu, hw, or_self, ite_false, arrToList, e1, listRepr, e2, bind, Except.bind, pure, Except.pure]
    simp [toString, String.append_assoc]
    rw [← String.append_assoc]
    rfl
  · have e1 : a.items.mapM (tcGetitem a.tc) = .error e := by rw [hi]; exact mapM_fail _ x post e hx pre hp
    simp only [arrRepr, hl, hu, hw, or_self, ite_false, arrToList, e1, bind, Except.bind]
  · simp only [arrRepr, hl, hc, ite_false, ite_true, hs, bind, Except.bind, pure, Except.pure]
    simp [toString, String.append_assoc]
  · simp only [arrRepr, hl, hc, ite_false, ite_true, he, bind, Except.bind]

theorem two {repr : Arr → Py String} (h : ArrayReprTextOf repr) :
    repr ⟨.i, [1, -2], 2, true, 0, "array"⟩ = .ok "array('i', [1, -2])" :=
  (((h ⟨.i, [1, -2], 2, true, 0, "array"⟩).2.1 (by decide) (by decide) (by decide)).1 2
    (fun i => if i = 0 then "1" else "-2") rfl (fun i hi => by
      rcases i with _ | _ | i
      · exact ⟨1, .int 1, rfl, rfl, by decide +kernel⟩
      · exact ⟨-2, .int (-2), rfl, rfl, by decide +kernel⟩
      · omega)).trans (by decide +kernel)

/-- Always `array(x)` (the review's), the empty form for every array, `list` items without the space. -/
theorem fixed_wrong : ¬ ArrayReprTextOf (fun _ => .ok "array(x)") := fun h => absurd (two h) (by decide +kernel)
theorem empty_wrong : ¬ ArrayReprTextOf (fun a => .ok (a.tname ++ "('" ++ a.tc.code ++ "')")) := fun h =>
  absurd (two h) (by decide +kernel)
/-- `[]` written for an empty array. -/
theorem brackets_wrong : ¬ ArrayReprTextOf (fun a => if a.items = [] then .ok (a.tname ++ "('" ++ a.tc.code ++ "', [])") else arrRepr a) :=
  fun h => absurd ((h ⟨.i, [], 0, false, 0, "array"⟩).1 rfl) (by decide +kernel)
/-- `u` and `w` as a list of characters' numbers. -/
theorem list_wrong : ¬ ArrayReprTextOf (fun a => if a.tc = .w then arrRepr { a with tc := .i } else arrRepr a) := fun h =>
  absurd (((h ⟨.w, [97], 1, true, 0, "array"⟩).2.2 (by decide) (by decide)).1 [97] (by decide +kernel)) (by decide +kernel)

end PyLean.Sequences.ReprMend
