import PyLean.TextLibs.Em.QuoEval

/-! `body_encode` of quoprimime on a `str`, in the world `emQ`, is `encodeT`. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- What a pass cuts off, and how far it goes. -/
def beCut (m : Nat) (r : PStr) : PStr × Nat :=
  if r[m - 3]? = some 61 then (r.take (m - 2), m - 3) else if r[m - 2]? = some 61 then (r.take (m - 1), m - 2) else (r.take (m - 1) ++ [61], m - 1)

theorem beGo_cut (m : Nat) (soft : PStr) (n : Nat) (r : PStr) (h : m < r.length) :
    beGo m soft (n + 1) r = (beCut m r).1 :: beGo m soft n (r.drop (beCut m r).2) := by
  rw [beGo, if_pos h]; unfold beCut; split
  · rfl
  · split <;> rfl

theorem be_pass (m : Nat) (hm : 4 ≤ m) (l : PStr) (hb : (l.length : Int) ≤ ssizeMax) (i : Nat) (acc : List V) (s : St) (h : i + m < l.length) :
    bePass emQ (.str l) (.int (m - 1)) (.int (l.length - 1 - m)) (.int i, acc) s =
      (.ok (.inl (.int (i + (beCut m (l.drop i)).2 : Nat), acc ++ [.str (beCut m (l.drop i)).1])), s) := by
  have c0 : decide ((i : Int) ≤ l.length - 1 - m) = true := by simp; omega
  have i2 : (i : Int) + (m - 1) - 2 = ((i + (m - 3) : Nat) : Int) := by omega
  have i1 : (i : Int) + (m - 1) - 1 = ((i + (m - 2) : Nat) : Int) := by omega
  have i0 : (i : Int) + (m - 1) = ((i + (m - 1) : Nat) : Int) := by omega
  have i1' : ((i + (m - 1) : Nat) : Int) - 1 = ((i + (m - 2) : Nat) : Int) := by omega
  have a2 : (l.drop i)[m - 3]? = some (l[i + (m - 3)]'(by omega)) := by rw [List.getElem?_drop, List.getElem?_eq_getElem]
  have a1 : (l.drop i)[m - 2]? = some (l[i + (m - 2)]'(by omega)) := by rw [List.getElem?_drop, List.getElem?_eq_getElem]
  have one : ∀ c : Nat, decide ([c] = cs "=") = decide (c = 61) := by intro c; simp [cs]
  simp only [bePass, bind_run, q_int, q_le, c0, ite_true, q_add, q_sub, i2, q_item l _ (show i + (m - 3) < l.length by omega) hb, q_str, q_eq, one, beCut, a2, a1, Option.some.injEq]
  by_cases h2 : l[i + (m - 3)]'(by omega) = 61
  · simp only [h2, decide_true, ite_true, bind_run, q_sub, i1, q_slice, i2, pure_run, slice_nat l i (i + (m - 2)) (by omega) (by omega)]
    rw [show i + (m - 2) - i = m - 2 by omega]
  · simp only [h2, decide_false, Bool.false_eq_true, ite_false, bind_run, q_sub, i1, q_item l _ (show i + (m - 2) < l.length by omega) hb, q_eq, one]
    by_cases h1 : l[i + (m - 2)]'(by omega) = 61
    · simp only [h1, decide_true, ite_true, bind_run, q_sub, i1, q_slice, i0, i1', pure_run, slice_nat l i (i + (m - 1)) (by omega) (by omega)]
      rw [show i + (m - 1) - i = m - 1 by omega]
    · simp only [h1, decide_false, Bool.false_eq_true, ite_false, bind_run, q_slice, i0, q_cat, pure_run, slice_nat l i (i + (m - 1)) (by omega) (by omega)]
      rw [show i + (m - 1) - i = m - 1 by omega]; rfl

theorem q_quote (x : Nat) (h : x < 256) (s : St) : g emQ "quote" [.str [x]] s = (.ok (.str (escT x)), s) := by
  show quoteP emR0 (.str [x]) s = _
  have e1 : g emR0 "ord" [.str [x]] s = (.ok (.int x), s) := rfl
  have e2 : emR0.op .item [emR0.glob "_QUOPRI_MAP", .int x] s = (.ok (.str (escT x)), s) := by
    show itemAt (V.chain ((List.range 256).map fun c => V.str (escT c))).items x "list" s = _
    rw [items_chain, itemAt_ok _ x (by simpa using h) (by simp [ssizeMax]; omega)]; simp
  simp only [quoteP, bind_run, e1, e2]

theorem slice_last (l : PStr) (i : Nat) (h : i < l.length) : pySlice l i (-1) = (l.drop i).dropLast := by
  have b1 : sliceBound l.length (-1) = l.length - 1 := by simp [sliceBound]; omega
  simp only [pySlice, boundN _ _ (Nat.le_of_lt h), b1, List.dropLast_eq_take, List.length_drop]
  rw [show l.length - 1 - i = l.length - i - 1 by omega]

theorem be_rest (m : Nat) (l eol : PStr) (hb : (l.length : Int) ≤ ssizeMax) (i : Nat) (hi : i < l.length ∨ l = []) (s : St) (h : l.length ≤ i + m) (n : Nat) :
    ∃ p, beRest emQ (.str l) (.str (61 :: eol)) (.int i) (.int (l.length - 1 - m)) s = (.ok (.str p), s) ∧ beGo m (61 :: eol) (n + 1) (l.drop i) = [p] := by
  rw [beGo, if_neg (by simp; omega)]
  rcases hi with hi | rfl
  · obtain ⟨x, hx⟩ : ∃ x, l.getLast? = some x := by
      cases e : l.getLast? with
      | none => simp at e; subst e; simp at hi
      | some x => exact ⟨x, rfl⟩
    have hx' : (l.drop i).getLast? = some x := by rw [List.getLast?_drop, if_neg (by omega), hx]
    have ne : decide (l ≠ []) = true := by simp; rintro rfl; simp at hi
    have ws : (cs " \t").contains x = decide (x = 32 ∨ x = 9) := by
      show ([32, 9] : List Nat).contains x = _
      rw [Bool.eq_iff_iff]; simp
    simp only [hx', beRest, bind_run, q_truth, ne, ite_true, q_int, q_last l x hx hb, q_str, q_in, ws]
    by_cases hw : x = 32 ∨ x = 9
    · have hx2 : x < 256 := by omega
      simp only [hw, decide_true, ite_true, bind_run, q_sub, beQ, q_int, q_ge]
      refine ⟨_, ?_, rfl⟩
      by_cases r3 : (l.drop i).length + 2 ≤ m
      · have : decide ((i : Int) - (l.length - 1 - m) ≥ 3) = true := by simp at r3 ⊢; omega
        simp only [this, ite_true, bind_run, q_int, q_last l x hx hb, q_quote x hx2, q_slice, slice_last l i hi, q_cat, if_pos r3]
      · have c3 : decide ((i : Int) - (l.length - 1 - m) ≥ 3) = false := by simp at r3 ⊢; omega
        simp only [c3, Bool.false_eq_true, ite_false, bind_run, q_int, q_eqi, if_neg r3]
        by_cases r2 : (l.drop i).length + 1 = m
        · have : decide ((i : Int) - (l.length - 1 - m) = 2) = true := by simp at r2 ⊢; omega
          simp only [this, ite_true, bind_run, q_int, q_last l x hx hb, q_cat, q_slice, slice_last l i hi, if_pos r2]; rfl
        · have : decide ((i : Int) - (l.length - 1 - m) = 2) = false := by simp at r2 ⊢; omega
          simp only [this, Bool.false_eq_true, ite_false, bind_run, q_int, q_last l x hx hb, q_quote x hx2, q_cat, q_slice, slice_last l i hi, if_neg r2]
    · simp only [hw, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨_, ?_, rfl⟩
      rw [q_none, q_from, slice_nat l i l.length (by omega) (by omega)]
      rw [List.take_of_length_le (by simp)]
  · refine ⟨[], ?_, by simp⟩
    simp only [beRest, bind_run, q_truth, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, pure_run]
    rw [q_none, q_from]; simp [pySlice]

theorem be_run (m : Nat) (hm : 4 ≤ m) (l eol : PStr) (hb : (l.length : Int) ≤ ssizeMax) (s : St) : ∀ (n fuel i : Nat) (acc : List V), l.length - i < n → n ≤ fuel →
    (i < l.length ∨ l = []) → ∃ i' acc' p, whileX (bePass emQ (.str l) (.int (m - 1)) (.int (l.length - 1 - m))) fuel (.int i, acc) s = (.ok (.int i', acc'), s) ∧
      beRest emQ (.str l) (.str (61 :: eol)) (.int i') (.int (l.length - 1 - m)) s = (.ok (.str p), s) ∧
      acc' ++ [.str p] = acc ++ (beGo m (61 :: eol) n (l.drop i)).map .str
  | 0, _, _, _, h, _, _ => by omega
  | n + 1, 0, _, _, _, h, _ => by omega
  | n + 1, fuel + 1, i, acc, h, hf, hi => by
    by_cases c : i + m < l.length
    · have hd : 0 < (beCut m (l.drop i)).2 ∧ (beCut m (l.drop i)).2 < m := by
        unfold beCut; split
        · dsimp only; omega
        · split <;> dsimp only <;> omega
      obtain ⟨i', acc', p, h1, h2, h3⟩ := be_run m hm l eol hb s n fuel (i + (beCut m (l.drop i)).2) (acc ++ [.str (beCut m (l.drop i)).1]) (by omega) (by omega) (.inl (by omega))
      refine ⟨i', acc', p, ?_, h2, ?_⟩
      · rw [whileX, bind_run, be_pass m hm l hb i acc s c]; exact h1
      · rw [h3, beGo_cut _ _ _ _ (by simp; omega), List.drop_drop]; simp
    · obtain ⟨p, h1, h2⟩ := be_rest m l eol hb i hi s (by omega) n
      refine ⟨i, acc, p, ?_, h1, by rw [h2]; rfl⟩
      have c0 : decide ((i : Int) ≤ l.length - 1 - m) = false := by simp; omega
      simp only [whileX, bePass, bind_run, q_le, c0, Bool.false_eq_true, ite_false, pure_run]

theorem be_line (m : Nat) (hm : 4 ≤ m) (l eol : PStr) (hb : (l.length : Int) ≤ ssizeMax) (fuel : Nat) (hf : l.length < fuel) (acc : List PStr) (s : St) :
    beLine emQ fuel (.int m) (.str (61 :: eol)) (.int (m - 1)) (acc.map .str) (.str l) s =
      (.ok ((acc ++ beGo m (61 :: eol) (l.length + 1) l).map .str), s) := by
  obtain ⟨i', acc', p, h1, h2, h3⟩ := be_run m hm l eol hb s (l.length + 1) fuel 0 (acc.map .str) (by omega) (by omega) (by cases l <;> simp)
  simp only [List.drop_zero] at h3
  have z : emQ.int 0 = V.int ((0 : Nat) : Int) := rfl
  simp only [beLine, bind_run, g, q_glob, q_len, z, h1, h2, pure_run, h3, List.map_append]
  simp only [q_int, q_sub, h1, h2, h3, pure_run]

theorem bad_none : ∀ (k : Nat) (l : List PStr), badItem k (l.map .str) = none
  | _, [] => rfl
  | k, _ :: l => bad_none (k + 1) l

theorem q_join (eol : PStr) (l : List PStr) (s : St) : emQ.op (.meth "join") [.str eol, .list (.chain (l.map .str))] s = (.ok (.str (joinT eol l)), s) := by
  show (match badItem 0 (V.chain (l.map .str)).items with
    | some (k, v) => typeErr s!"sequence item {k}: expected str instance, {v.typeName} found"
    | none => pure (.str (joinT eol ((V.chain (l.map .str)).items.map fun v => match v with | .str u => u | _ => []))) : JM St V V) s = _
  rw [items_chain, bad_none]
  simp [pure_run, Function.comp_def]

/-- `body_encode(t, m, eol)` for a `str` `t`, `m >= 4` and a `str` `eol`; the text with its escapes is no longer than `PY_SSIZE_T_MAX`. -/
theorem encode_text (t eol : PStr) (ht : t ≠ []) (m : Nat) (hm : 4 ≤ m) (hb : ((transT encCh t).length : Int) ≤ ssizeMax) (fuel : Nat)
    (hf : (transT encCh t).length < fuel) (s : St) : (bodyEncodeP fuel emQ (.str t, .int m, .str eol) s).1 = .ok (.str (encodeT m eol t)) := by
  have L := lines_len (transT encCh t)
  have ne : transT encCh t ≠ [] := fun h => ht ((trans_nil t).1 h)
  obtain ⟨c, hc⟩ : ∃ c, (transT encCh t).getLast? = some c := by
    cases h : (transT encCh t).getLast? with
    | none => simp at h; exact absurd h ne
    | some c => exact ⟨c, rfl⟩
  have e0 : emQ.op (.meth "translate") [.str t, .glob "_QUOPRI_BODY_ENCODE_MAP"] s = (.ok (.str (transT encCh t)), s) := rfl
  have e1 : emQ.op (.meth "splitlines") [.str (transT encCh t)] s = (.ok (strV (linesT (transT encCh t))), s) := rfl
  have c4 : decide ((m : Int) < 4) = false := by simp; omega
  obtain ⟨s', f⟩ := for_list emQ rfl s.its.length (beLine emQ fuel (.int m) (.str (61 :: eol)) (.int (m - 1))) (fun a : List PStr => a.map V.str) V.str
    (fun a l => a ++ beGo m (61 :: eol) (l.length + 1) l) (fun l => l ∈ linesT (transT encCh t))
    (fun a l s h => be_line m hm l eol (by have := L.2 l h; omega) fuel (by have := L.2 l h; omega) a s) (linesT (transT encCh t)) [] fuel
    { s with its := s.its ++ [(linesT (transT encCh t)).map V.str] } (fun _ h => h) (by simp [List.getD_eq_getElem?_getD]) (by omega)
  have fc : ∀ (L : List PStr) (a : List PStr), L.foldl (fun a l => a ++ beGo m (61 :: eol) (l.length + 1) l) a = a ++ L.flatMap fun l => beGo m (61 :: eol) (l.length + 1) l := by
    intro L; induction L with
    | nil => intro a; simp
    | cons l L ih => intro a; simp [ih]
  rw [fc, List.nil_append] at f
  have eqc : (cs "=") ++ eol = 61 :: eol := rfl
  unfold bodyEncodeP
  dsimp only
  rw [q_int, bind_run, q_lt, c4]
  simp only [Bool.false_eq_true, ite_false]
  rw [bind_run, q_truth]
  simp only [ht, ne_eq, not_false_eq_true, decide_true, ite_true]
  rw [q_glob, bind_run, e0]
  dsimp only
  rw [q_str, bind_run, q_cat, eqc]
  dsimp only
  rw [q_int, bind_run, q_sub]
  dsimp only
  rw [bind_run, e1]
  dsimp only
  rw [strV, bind_run, q_iter]
  dsimp only
  simp only [List.map_nil] at f
  rw [bind_run, f]
  dsimp only
  rw [q_int, bind_run, q_last _ c hc hb]
  dsimp only
  rw [q_str, bind_run, q_in, nl_iff]
  dsimp only
  have E : encodeT m eol t = joinT eol (if decide (c = 13 ∨ c = 10) = true then (linesT (transT encCh t)).flatMap (fun l => beGo m (61 :: eol) (l.length + 1) l) ++ [[]]
      else (linesT (transT encCh t)).flatMap (fun l => beGo m (61 :: eol) (l.length + 1) l)) := by
    simp only [encodeT, endsNl, hc]
  rw [E]
  cases decide (c = 13 ∨ c = 10) with
  | true =>
    simp only [ite_true]
    rw [bind_run, pure_run]
    have := q_join eol ((linesT (transT encCh t)).flatMap (fun l => beGo m (61 :: eol) (l.length + 1) l) ++ [[]]) s'
    rw [List.map_append] at this
    exact congrArg Prod.fst this
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [bind_run, pure_run]
    exact congrArg Prod.fst (q_join eol _ s')

end PyLean.TextLibs.Em
