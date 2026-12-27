import PyLean.TextLibs.Pl.ObjBase

/-! The bodies of Pl/Pure.lean in the outside of Pl/Obj.lean compute the functions of Pl/Text.lean: parsing, texts, parts and names -/

namespace PyLean.TextLibs.Pl.Obj

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Pl.Text (cut joinT dots splitroot sepOf Parts parse show_)

section
variable {E : Env} {W : World PS Ob} {α : Type} {s : PS} {w : Bool} {i : Nat} {raw : List T}

/-! ### `os.path.join` never fails for texts -/

theorem joinP_go (k : T) : ∀ (l : List T), ∃ v, Path.joinP.go ⟨false, [47]⟩ (l.map fun t => .val ⟨false, t⟩) ⟨false, k⟩ = some (.ok ⟨false, v⟩) ∧ v = l.foldl Text.joinTwo k := by
  intro l; induction l generalizing k with
  | nil => exact ⟨k, rfl, rfl⟩
  | cons b l ih =>
    obtain ⟨v, h, e⟩ := ih (Text.joinTwo k b)
    refine ⟨v, ?_, e⟩
    have : Path.joinStep ⟨false, [47]⟩ ⟨false, k⟩ (.val ⟨false, b⟩) = some (.ok ⟨false, Text.joinTwo k b⟩) := by
      unfold Path.joinStep Text.joinTwo Path.fspath; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, beq_iff_eq]
      by_cases h1 : b.head? = some 47
      · simp [h1]
      · by_cases h2 : k.isEmpty = true
        · have : k = [] := List.isEmpty_iff.1 h2; simp [this]
        · by_cases h3 : k.getLast? = some 47 <;> simp [h1, h2, h3]
    unfold Path.joinP.go; simp only [List.map_cons, this]; exact h
theorem joinPy_px (a : T) (l : List T) : joinPy false a l = .ok ⟨false, l.foldl Text.joinTwo a⟩ := by
  obtain ⟨v, h, e⟩ := joinP_go a l
  unfold joinPy Path.joinP; simp only [Bool.false_eq_true, ite_false, Path.fspath]
  show (match Path.joinP.go ⟨false, [47]⟩ _ ⟨false, a⟩ with | some x => x | none => _) = _
  rw [h, e]
theorem joinStepN_str (a b c q : T) : ∃ a' b' c', Path.joinStepN false ⟨⟨false, a⟩, ⟨false, b⟩, ⟨false, c⟩⟩ ⟨false, q⟩ = some ⟨⟨false, a'⟩, ⟨false, b'⟩, ⟨false, c'⟩⟩ := by
  unfold Path.joinStepN Path.cat; dsimp only
  repeat' split
  all_goals first | exact ⟨_, _, _, rfl⟩ | (simp_all; done) | skip
  all_goals simp
  all_goals repeat' split
  all_goals first | exact ⟨_, _, _, rfl⟩ | simp_all
theorem joinN_go (k0 : T) : ∀ (l : List T) (a b c : T), ∃ a' b' c', Path.joinN.go ⟨false, k0⟩ (l.map fun t => .val ⟨false, t⟩) ⟨⟨false, a⟩, ⟨false, b⟩, ⟨false, c⟩⟩ = some (.ok ⟨⟨false, a'⟩, ⟨false, b'⟩, ⟨false, c'⟩⟩)
  | [], a, b, c => ⟨a, b, c, rfl⟩
  | q :: l, a, b, c => by
    obtain ⟨a', b', c', h⟩ := joinStepN_str a b c q
    obtain ⟨x, y, z, k⟩ := joinN_go k0 l a' b' c'
    exact ⟨x, y, z, by unfold Path.joinN.go; simp only [List.map_cons, Path.fspath, h]; exact k⟩
theorem joinPy_ok (w : Bool) (a : T) (l : List T) : ∃ v, joinPy w a l = .ok ⟨false, v⟩ := by
  cases w
  · exact ⟨_, joinPy_px a l⟩
  · unfold joinPy Path.joinN; simp only [ite_true, Path.fspath]
    obtain ⟨x, y, z, h⟩ := joinN_go a l (Path.splitrootN a).1 (Path.splitrootN a).2.1 (Path.splitrootN a).2.2
    simp only [bind, Except.bind, h]; dsimp only [Path.cat, Option.bind]
    by_cases h1 : (!z.isEmpty && y.isEmpty && !x.isEmpty) = true
    · by_cases h2 : (Option.map (fun c => c == 58 || Path.isSepN c) x.getLast? == some true) = true <;> simp [h1, h2]
    · simp [h1]
theorem s_joinA (a : T) (l : List T) : (step E W).call "_.join(*_)" (.parser w :: .str a :: ofT l) = pure (.str (match joinPy w a l with | .ok v => v.s | .error _ => [])) := by
  show (match joinPy w a (strs (ofT l)) with | .ok v => (pure (Ob.str v.s) : PM Ob) | .error _ => wrong) = _
  rw [strs_ofT]; obtain ⟨v, h⟩ := joinPy_ok w a l; rw [h]

/-! ### Slots -/

theorem Is.run (h : Is E s w i raw) : ∃ r, rec_ i s = (.ok r, s) ∧ Fits E w raw r ∧ s.heap[i]? = some r := by
  obtain ⟨r, h, f⟩ := h; refine ⟨r, ?_, f, h⟩
  unfold rec_; rw [bind_run]; show (match s.heap[i]? with | some r => (pure r : PM Rec) | none => wrong) s = _; rw [h]; rfl
theorem Is.rec (h : Is E s w i raw) : To E (rec_ i) s fun r s' => s' = s ∧ Fits E w raw r := by
  obtain ⟨r, e, f, _⟩ := h.run; exact ⟨r, s, e, .refl _, rfl, f⟩
theorem s_raws (h : Is E s w i raw) : Val E ((step E W).attr "_raw_paths" (.path w i)) s (.lst (ofT raw)) := by
  show Val E (do let r ← rec_ i; slot "_raw_paths" (fun l => Ob.lst (ofT l)) r.raw) s _
  exact h.rec.bind fun r s' _ f => by rw [f.2.raws]; exact val_pure _
/-- Reading a slot: its value, if it is set, else AttributeError -/
theorem slot_or {n : String} {f : α → Ob} {g : Rec → Option α} {v : α} (h : Is E s w i raw) (hg : ∀ r, Fits E w raw r → HasOr (g r) v) :
    Val E (do let r ← rec_ i; slot n f (g r)) s (f v) ∨ ((do let r ← rec_ i; slot n f (g r)) s = (.error (.exc "AttributeError" [.str (cs n)]), s)) := by
  obtain ⟨r, e, hf, _⟩ := h.run
  cases k : g r with
  | some x => refine .inl ⟨_, s, by rw [bind_run, e]; dsimp only; rw [k]; rfl, .refl _, by rw [hg r hf x k]⟩
  | none => refine .inr ?_; rw [bind_run, e]; dsimp only; rw [k]; rfl
theorem keep_modify {β : Type} {i j : Nat} {f : β → β} {l : List β} : (l.modify i f)[j]? = if i = j then l[j]?.map f else l[j]? := by
  rw [List.getElem?_modify]; split <;> simp
/-- Setting a slot of a path to the right value -/
theorem set_slot {f : Rec → Rec} (h : Is E s w i raw) (hf : ∀ r, Fits E w raw r → Fits E w raw (f r)) :
    ∃ s', setRec i f s = (.ok (), s') ∧ Le E s s' ∧ ∃ r, s.heap[i]? = some r ∧ s'.heap[i]? = some (f r) := by
  obtain ⟨r, h, hr⟩ := h
  refine ⟨{ s with heap := s.heap.modify i f }, rfl, ⟨fun w' j raw' ⟨r', h', hr'⟩ => ?_, fun w' j k => ?_, .refl _, .refl _, .refl _⟩, r, h, by simp [h]⟩
  rotate_left
  · by_cases e : i = j
    · subst e; rw [h] at k; cases k; cases hr.raws
    · simp [keep_modify, e, k]
  by_cases e : i = j
  · subst e; rw [h] at h'; cases h'
    have e1 : w' = w := hr'.kind.symm.trans hr.kind
    have e2 : raw' = raw := Option.some.inj (hr'.raws.symm.trans hr.raws)
    subst e1 e2; exact ⟨f r, by simp [h], hf r hr⟩
  · exact ⟨r', by simp [keep_modify, e, h'], hr'⟩

/-! ### `_parse_path` -/

theorem prefix_head (c : Nat) (t : T) : ([c].isPrefixOf t) = (t.head? == some c) := by
  cases t with
  | nil => rfl
  | cons a r => simp [List.isPrefixOf, Bool.beq_comm]
theorem suffix_last (c : Nat) (t : T) : ([c].isSuffixOf t) = (t.getLast? == some c) := by
  unfold List.isSuffixOf; rw [← List.head?_reverse]; exact prefix_head c t.reverse
theorem within_two (x : T) : within x [63, 46] = ([[], [63], [46], [63, 46]] : List T).contains x := by
  match x with
  | [] => rfl
  | [a] => by_cases h1 : a = 63 <;> by_cases h2 : a = 46 <;> simp [within, List.isPrefixOf, h1, h2]
  | [a, b] => by_cases h1 : a = 63 <;> by_cases h2 : b = 46 <;> simp [within, List.isPrefixOf, h1, h2]
  | a :: b :: c :: r => simp [within, List.isPrefixOf]
theorem segments_run (c : Nat) (rel : T) : segments (step E W) (.str rel) (.str [c]) = pure (ofT (Text.names c rel)) := by
  unfold segments Text.names; prim []
  generalize cut c rel = l
  have : ∀ (l : List T) (b : List Ob), eachX (fun l x => do
      let keep ← if (← (step E W).truth x) = true then (step E W).test "_ != _" [x, .str (cs ".")] else pure false
      return if keep = true then l ++ [x] else l) (ofT l) b = pure (b ++ ofT (l.filter fun x => !x.isEmpty && x != [46])) := by
    intro l; induction l with
    | nil => intro b; simp [ofT, eachX]
    | cons a l ih =>
      intro b; simp only [ofT, List.map_cons]; unfold eachX; prim []
      by_cases h : a.isEmpty = true
      · simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, pb, List.filter_cons, Bool.false_and]; exact ih b
      · simp only [h, Bool.not_false, ite_true, pb, List.filter_cons, Bool.true_and]
        by_cases h2 : a = [46]
        · subst h2; exact ih b
        · have : (a != cs ".") = true := by simpa [cs] using h2
          have h3 : (a != [46]) = true := by simpa using h2
          simp only [this, h3, ite_true]; refine (ih _).trans ?_; simp [ofT]
  exact this l []
theorem uncRoot_run (c : Nat) (d r : T) : uncRoot (step E W) (.str d) (.str r) (.str [c]) = pure (.str (Text.uncRoot c d r)) := by
  unfold uncRoot Text.uncRoot; prim [prefix_head, suffix_last]
  by_cases h1 : r.isEmpty = true
  · by_cases h2 : (d.head? == some c) = true
    · by_cases h3 : (d.getLast? == some c) = true
      · have h3' : (d.getLast? != some c) = false := by simpa using h3
        simp only [h1, h2, h3, h3', Bool.not_true, Bool.false_eq_true, ite_false, ite_true, pb, Bool.and_false, asks]
      · have h3' : (d.getLast? != some c) = true := by simpa using h3
        have h3'' : (d.getLast? == some c) = false := by simpa using h3
        simp only [h1, h2, h3', Bool.not_true, Bool.false_eq_true, ite_false, ite_true, pb, Bool.and_true]; prim [h3'', suffix_last, Bool.not_false]
        generalize cut c d = l
        by_cases h4 : l.length = 4
        · match l, h4 with
          | [x0, x1, x2, x3], _ =>
            have e : (step E W).call "_[_]" [.lst (ofT [x0, x1, x2, x3]), .int 2] = pure (.str x2) := rfl
            have e2 : cs "?." = [63, 46] := rfl
            simp only [List.length_cons, List.length_nil]; prim [e, e2, within_two]
            simp only [List.getD_cons_succ, List.getD_cons_zero, true_and]
            by_cases h5 : ([[], [63], [46], [63, 46]] : List T).contains x2 = true
            · simp only [h5, Bool.not_true, Bool.true_eq_false, Bool.false_eq_true, ite_false]; rfl
            · simp only [Bool.eq_false_iff.2 h5, Bool.not_false, ite_true]; rfl
        · have h4' : ¬((l.length : Int) = 4) := by omega
          simp only [h4, h4', ite_false, false_and, pb, Bool.false_eq_true]
          by_cases h6 : l.length = 6
          · have : (l.length : Int) = 6 := by omega
            simp [h6]
          · have : ¬(l.length : Int) = 6 := by omega
            simp [h6, this]
    · simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, pb, Bool.and_false, Bool.false_and]
  · simp only [h1, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, pb, Bool.false_and]
/-- `_parse_path` is `Text.parse`. -/
theorem parsePath_run (o : Ob) (ho : ∃ i, o = .path w i) (t : T) :
    parsePath (step E W) (o, .str t) = pure (.tup [.str (parse w t).1, .str (parse w t).2.1, .lst (ofT (parse w t).2.2)]) := by
  obtain ⟨i, rfl⟩ := ho
  unfold parsePath parse; prim []
  by_cases h : t = []
  · subst h; rfl
  · have h' : t.isEmpty = false := by simpa using h
    simp only [h, h', Bool.not_false, Bool.true_eq_false, ite_false]
    cases w
    · prim [segments_run, uncRoot_run]
    · have : ∀ t : T, (t.map fun c => if c == 47 then sepOf true else c) = Path.toBack t := fun _ => rfl
      have e : (step E W).call "_.replace(_, _)" [.str t, .str [47], .str [sepOf true]] = pure (.str (Path.toBack t)) := rfl
      have e2 : ([47] : T).isEmpty = false := rfl
      prim [segments_run, uncRoot_run, e, e2, Bool.not_false]

/-! ### `_format_parsed_parts` -/

/-- `_format_parsed_parts` is `Text.format`; the names are a list, or a cell with them. -/
theorem formatParts_run (d r : T) (l : List T) : formatParts (step E W) (.path w i, .str d, .str r, .lst (ofT l)) = pure (.str (Text.format w (d, r, l))) := by
  unfold formatParts Text.format; prim []
  by_cases h1 : d.isEmpty = true
  · by_cases h2 : r.isEmpty = true
    · cases l with
      | nil => simp only [h1, h2]; rfl
      | cons a l =>
        have e : (ofT (a :: l)).isEmpty = false := rfl
        have e' : ofT (a :: l) = .str a :: ofT l := rfl
        simp only [h1, h2, e]; prim [Bool.not_true, Bool.not_false, Bool.or_false]; simp only [e']; prim []
        unfold Text.hasDrive
        by_cases h3 : (splitroot w a).1.isEmpty = true
        · simp only [h3]; prim [Bool.not_true]
        · simp only [Bool.eq_false_iff.2 h3]; prim [Bool.not_false]
          have : strs ([Ob.str (cs ".")] ++ Ob.str a :: ofT l) = [46] :: a :: l := strs_ofT ([46] :: a :: l)
          rw [this]
    · simp only [h1, Bool.eq_false_iff.2 h2]; prim [Bool.not_true, Bool.not_false, Bool.or_true]
  · simp only [Bool.eq_false_iff.2 h1]; prim [Bool.not_false, Bool.true_or]
end
end PyLean.TextLibs.Pl.Obj
