import PyLean.JsonMod.ScanObj
import PyLean.JsonMod.DecPy

/-!
What `_scan_once` of `py_make_scanner` gives for a `str` and an `int` index, with any parsers, hooks and memo: ScanObj.lean
follows the operations, and here those on the `str` and the `int` are the ones of the built-in types.
-/

namespace PyLean.JsonMod.Any

open PyLean PyLean.JsonMod
open PyLean.JsonMod.DecObj (JM Exn Out Then raise bind_run pure_run raise_run ite_run)

section
variable {σ O : Type}

/-- A group that did not take part in the match is `None`. -/
def group (t : PStr) : Option PStr := if t = [] then none else some t

/-- `NUMBER_RE.match(t, i)`, with `numberRe` the regular expression at the start of a text (DecPy.lean). -/
def numberAt (t : PStr) (i : Int) : Option NumMatch :=
  (numberRe (t.drop (clampPos t i))).map fun (a, f, x) =>
    ⟨a, group f, group x, (clampPos t i + (a.length + f.length + x.length) : Nat)⟩

/-- The operations of the body on a `str`, an `int` and a `bool` are those of the built-in types. -/
structure StrOps (W : ScanWorld σ O) : Prop where
  item : ∀ t i s, W.op .item [W.str t, W.int i] s = match pyIndex t i with
    | some c => (.ok (W.str [c]), s)
    | none => (.error (.py (.indexError "string index out of range")), s)
  index_error : ∀ m, W.excIs "IndexError" (.py (.indexError m)) = true
  eq : ∀ a b s, W.op .eq [W.str a, W.str b] s = (.ok (W.bool (decide (a = b))), s)
  truth : ∀ b s, W.truth (W.bool b) s = (.ok b, s)
  add : ∀ a b s, W.op .add [W.int a, W.int b] s = (.ok (W.int (a + b)), s)
  slice : ∀ t i j s, W.op .slice [W.str t, W.int i, W.int j] s = (.ok (W.str (pySlice t i j)), s)
  number : ∀ t i s, W.number (W.str t) (W.int i) s = (.ok (numberAt t i), s)

/-- The word `w` is at `i`. -/
def At (t : PStr) (i : Int) (w : String) : Prop := pySlice t i (i + (cs w).length) = cs w

instance (t : PStr) (i : Int) (w : String) : Decidable (At t i w) := inferInstanceAs (Decidable (_ = _))

/-- For a `str` `t` and an `int` `i`: past the end `StopIteration(i)`; at `"`, `{` and `[` what the parser gives for the index
after it; `null`, `true` and `false` with the index after them; a number as `NUMBER_RE` finds it, handed as its text to
`parse_float` or `parse_int`, with its end; `NaN`, `Infinity` and `-Infinity` through `parse_constant`; else
`StopIteration(i)`. -/
def ScanOnceLaw : Prop :=
  ∀ (σ O : Type) (W : ScanWorld σ O), StrOps W → ∀ (c : Ctx O) (me : O) (t : PStr) (i : Int) (s : σ),
    let R := scanOnceP W c me (W.str t) (W.int i) s
    let value (v : O) (n : Int) : Prop := R = (.ok (W.tuple [v, W.int (i + n)]), s)
    let constant (w : String) : Prop := Then (W.call c.parseConstant [W.str (cs w)] s) R fun v s =>
      R = (.ok (W.tuple [v, W.int (i + (cs w).length)]), s)
    match pyIndex t i with
    | none => R = (.error (.stop (W.int i)), s)
    | some 34 => R = W.call c.parseString [W.str t, W.int (i + 1), c.strict] s
    | some 123 => R = W.call c.parseObject
        [W.tuple [W.str t, W.int (i + 1)], c.strict, me, c.objectHook, c.objectPairsHook, c.memo] s
    | some 91 => R = W.call c.parseArray [W.tuple [W.str t, W.int (i + 1)], me, c.arrayHook] s
    | some _ =>
      if At t i "null" then value W.none 4 else if At t i "true" then value (W.bool true) 4
      else if At t i "false" then value (W.bool false) 5 else
      match numberAt t i with
      | some m =>
        let float := m.frac ≠ none ∨ m.exp ≠ none
        (float → Then (W.call c.parseFloat [W.str (m.integer ++ m.frac.getD [] ++ m.exp.getD [])] s) R fun v s =>
          R = (.ok (W.tuple [v, W.int m.stop]), s)) ∧
        (¬float → Then (W.call c.parseInt [W.str m.integer] s) R fun v s => R = (.ok (W.tuple [v, W.int m.stop]), s))
      | none =>
        if At t i "NaN" then constant "NaN" else if At t i "Infinity" then constant "Infinity"
        else if At t i "-Infinity" then constant "-Infinity" else R = (.error (.stop (W.int i)), s)

theorem eqB_str {W : ScanWorld σ O} (h : StrOps W) (a b : PStr) (s : σ) :
    eqB W.toOWorld (W.str a) (W.str b) s = (.ok (decide (a = b)), s) := by
  simp only [eqB, bind_run, h.eq, h.truth]

theorem index_slice {t : PStr} {i : Int} {c : Nat} (h : pyIndex t i = some c) (n : Nat) :
    (pySlice t i (i + (n + 1 : Nat))).head? = some c ∨ (i < 0 ∧ 0 ≤ i + (n + 1 : Nat)) := by
  unfold pyIndex at h
  unfold pySlice sliceBound
  split at h
  · left
    have hlt : i.toNat < t.length := (List.getElem?_eq_some_iff.1 h).1
    have h1 : ¬ i < 0 := by omega
    have h2 : ¬ i + ((n + 1 : Nat) : Int) < 0 := by omega
    simp only [h1, h2, if_false]
    rw [show min i.toNat t.length = i.toNat by omega, List.head?_take, List.head?_drop, h]
    split
    · omega
    · rfl
  · split at h
    · by_cases h3 : i + ((n + 1 : Nat) : Int) < 0
      · left
        have h1 : i < 0 := by omega
        simp only [h1, h3, if_true]
        rw [List.head?_take, List.head?_drop, h]
        split
        · omega
        · rfl
      · right; omega
    · cases h

/-- With the same first character, the test of a word is that of the slice. -/
theorem isWord_str {W : ScanWorld σ O} (h : StrOps W) (t : PStr) (i : Int) (c d : Nat) (w : String) (l : PStr) (s : σ)
    (hw : cs w = d :: l) (hc : pyIndex t i = some c) :
    isWord W.toOWorld (W.str t) (W.int i) (W.str [c]) w s = (.ok (decide (At t i w)), s) := by
  simp only [isWord, plus, bind_run, eqB_str h, ite_run, h.add, h.slice, hw, List.take_succ_cons, List.take_zero, pure_run, At]
  by_cases hd : c = d
  · subst hd; simp
  · have hn : pySlice t i (i + ((d :: l).length : Nat)) ≠ d :: l := by
      intro hs
      rcases index_slice hc l.length with hh | ⟨h1, h2⟩
      · rw [List.length_cons] at hs; rw [hs] at hh; simp at hh; exact hd hh.symm
      · -- a slice that crosses the end of the text from a negative index is empty
        have : pySlice t i (i + ((d :: l).length : Nat)) = [] ∨ (pySlice t i (i + ((d :: l).length : Nat))).head? = some c := by
          unfold pyIndex at hc
          unfold pySlice sliceBound
          have h0 : ¬ 0 ≤ i := by omega
          simp only [h0, if_false] at hc
          split at hc
          · simp only [show i < 0 from h1, if_true]
            have h2' : ¬ i + (((d :: l).length : Nat) : Int) < 0 := by rw [List.length_cons]; omega
            simp only [h2', if_false]
            rw [List.head?_take, List.head?_drop, hc]
            by_cases hz : min (i + (((d :: l).length : Nat) : Int)).toNat t.length - (i + (t.length : Int)).toNat = 0
            · left; rw [hz]; rfl
            · right; simp only [hz, if_false]
          · cases hc
        rcases this with h3 | h3
        · rw [hs] at h3; cases h3
        · rw [hs] at h3; simp at h3; exact hd h3.symm
    simp only [List.cons.injEq, hd, and_true, decide_false, Bool.false_eq_true, ite_false, hn]

theorem group_iff (t : PStr) : (group t).getD [] = t := by
  unfold group; split
  · rename_i h; rw [h]; rfl
  · rfl

theorem group_none (t : PStr) : (group t).getD [] ≠ [] ↔ group t ≠ none := by
  unfold group; split <;> simp_all

theorem scanOnceLaw_proven : ScanOnceLaw := by
  intro σ O W h cx me t i s
  unfold scanOnceP
  dsimp only
  simp only [bind_run, tryX, h.item]
  cases hc : pyIndex t i with
  | none => simp only [isIndexError, h.index_error, ite_true, raise_run]
  | some c =>
    have e1 : ∀ d, decide (([c] : PStr) = [d]) = decide (c = d) := by intro d; simp
    simp only [eqB_str h, e1]
    split
    · rename_i hx; cases hx
    · rename_i hx; cases hx
      simp only [decide_true, ite_true, bind_run, plus, h.add]
    · rename_i hx; cases hx
      simp only [show decide (123 = 34) = false from rfl, Bool.false_eq_true, ite_false, bind_run, eqB_str h, e1, decide_true,
        ite_true, plus, h.add]
    · rename_i hx; cases hx
      simp only [show decide (91 = 34) = false from rfl, show decide (91 = 123) = false from rfl, Bool.false_eq_true, ite_false,
        bind_run, eqB_str h, e1, decide_true, ite_true, plus, h.add]
    · rename_i x h1 h2 h3 hx
      have g1 : ¬ c = 34 := fun h => h1 (by cases hx; exact h)
      have g2 : ¬ c = 123 := fun h => h2 (by cases hx; exact h)
      have g3 : ¬ c = 91 := fun h => h3 (by cases hx; exact h)
      simp only [g1, g2, g3, decide_false, Bool.false_eq_true, ite_false, bind_run, eqB_str h, e1,
        isWord_str h t i c _ "null" _ _ rfl hc, isWord_str h t i c _ "true" _ _ rfl hc,
        isWord_str h t i c _ "false" _ _ rfl hc, ite_run, decide_eq_true_eq]
      by_cases w1 : At t i "null"
      · simp only [w1, ite_true, wordEnd, plus, bind_run, h.add, pure_run]; rfl
      by_cases w2 : At t i "true"
      · simp only [w1, w2, ite_true, ite_false, wordEnd, plus, bind_run, h.add, pure_run]; rfl
      by_cases w3 : At t i "false"
      · simp only [w1, w2, w3, ite_true, ite_false, wordEnd, plus, bind_run, h.add, pure_run]; rfl
      simp only [w1, w2, w3, ite_false, bind_run, h.number]
      cases hm : numberAt t i with
      | some m =>
        dsimp only
        have gf : m.frac.getD [] ≠ [] ↔ m.frac ≠ none := by
          simp only [numberAt, Option.map_eq_some_iff] at hm
          obtain ⟨⟨a, f, x⟩, _, rfl⟩ := hm
          exact group_none f
        have gx : m.exp.getD [] ≠ [] ↔ m.exp ≠ none := by
          simp only [numberAt, Option.map_eq_some_iff] at hm
          obtain ⟨⟨a, f, x⟩, _, rfl⟩ := hm
          exact group_none x
        simp only [gf, gx]
        by_cases hf : m.frac ≠ none ∨ m.exp ≠ none
        · simp only [hf, true_implies, not_true, false_implies, and_true, ite_true, bind_run]
          generalize W.call cx.parseFloat _ s = r
          rcases r with ⟨e | v, s1⟩
          · simp only [then_error]
          · simp only [then_ok, pure_run]
        · simp only [hf, false_implies, not_false_iff, true_implies, true_and, ite_false, bind_run]
          generalize W.call cx.parseInt _ s = r
          rcases r with ⟨e | v, s1⟩
          · simp only [then_error]
          · simp only [then_ok, pure_run]
      | none =>
        simp only [bind_run, isWord_str h t i c _ "NaN" _ _ rfl hc,
          isWord_str h t i c _ "Infinity" _ _ rfl hc, isWord_str h t i c _ "-Infinity" _ _ rfl hc,
          ite_run, decide_eq_true_eq]
        have key : ∀ w, Then (W.call cx.parseConstant [W.str (cs w)] s)
            ((W.call cx.parseConstant [W.str (cs w)] >>= fun v => wordEnd W.toOWorld (W.int i) v w) s) fun v s' =>
            (W.call cx.parseConstant [W.str (cs w)] >>= fun v => wordEnd W.toOWorld (W.int i) v w) s =
              (.ok (W.tuple [v, W.int (i + (cs w).length)]), s') := by
          intro w
          rw [bind_run]
          generalize W.call cx.parseConstant _ s = r
          rcases r with ⟨e | v, s1⟩
          · simp only [then_error]
          · simp only [then_ok, wordEnd, plus, bind_run, h.add, pure_run]
        simp only [bind_run] at key
        by_cases w4 : At t i "NaN"
        · simp only [w4, ite_true]; exact key "NaN"
        by_cases w5 : At t i "Infinity"
        · simp only [w4, w5, ite_true, ite_false]; exact key "Infinity"
        by_cases w6 : At t i "-Infinity"
        · simp only [w4, w5, w6, ite_true, ite_false]; exact key "-Infinity"
        simp only [w4, w5, w6, ite_false, raise_run]

end
end PyLean.JsonMod.Any
