import PyLean.TextLibs.Pl.ObjText

/-! Making paths: `PurePath(...)`, `joinpath`, `/`, `_from_parsed_parts`, and with them `parent`, `with_name`, `with_stem` and `with_suffix` -/

namespace PyLean.TextLibs.Pl.Obj

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Pl.Text (cut joinT dots splitroot sepOf Parts parse show_)

/-- What the arguments of `PurePath(...)` add to `_raw_paths`: a text itself, a path of the same flavour its own texts, one of the other flavour its text with slashes -/
inductive Args (E : Env) (s : PS) (w : Bool) : List Ob → List T → Prop where
  | nil : Args E s w [] []
  | str (t : T) {l : List Ob} {r : List T} : Args E s w l r → Args E s w (.str t :: l) (t :: r)
  | path {i : Nat} {raw : List T} {l : List Ob} {r : List T} : Is E s w i raw → Args E s w l r → Args E s w (.path w i :: l) (raw ++ r)
  | other {i : Nat} {raw : List T} {l : List Ob} {r : List T} : Is E s (!w) i raw → Args E s w l r →
      Args E s w (.path (!w) i :: l) (((show_ (!w) (pts (!w) raw)).map fun c => if c == sepOf (!w) then 47 else c) :: r)
/-- The object `a` is a path with this drive, root and names. -/
def IsP (E : Env) (s : PS) (w : Bool) (a : Ob) (q : Parts) : Prop := ∃ i raw, a = .path w i ∧ Is E s w i raw ∧ pts w raw = q
/-- `m` gives a path with these parts. -/
abbrev Gives (E : Env) (m : PM Ob) (s : PS) (w : Bool) (q : Parts) : Prop := To E m s fun a s' => IsP E s' w a q

section
variable {E : Env} {W : World PS Ob} {α : Type} {s : PS} {w : Bool} {i : Nat} {raw : List T}

theorem Args.le {s' : PS} {l : List Ob} {r : List T} (h : Args E s w l r) (e : Le E s s') : Args E s' w l r := by
  induction h with
  | nil => exact .nil
  | str t _ ih => exact .str t ih
  | path h _ ih => exact .path (h.le e) ih
  | other h _ ih => exact .other (h.le e) ih
theorem tryX_pure (a : α) (g : Ob → Option (PM α)) : tryX (pure a : PM α) g = pure a := rfl
theorem initArgs_run (D : Deep E 4 W) (n : Nat) {l : List Ob} {r : List T} (h : Args E s w l r) : ∀ s', Le E s s' → ∀ b : List T, Val E (eachX (initArg W (.path w n)) l (ofT b)) s' (ofT (b ++ r)) := by
  obtain ⟨W', rfl⟩ := D.one
  induction h with
  | nil => intro s0 l0 b; rw [List.append_nil]; exact val_pure _
  | str t h ih =>
    intro s0 l0 b; unfold eachX initArg; prim [tryX_pure]
    have : ofT b ++ [Ob.str t] = ofT (b ++ [t]) := by simp [ofT]
    rw [this]; exact (ih s0 l0 _).of (by simp)
  | path hi h ih =>
    intro s0 l0 b; unfold eachX initArg; prim [beq_self_eq_true]
    refine vb (s_raws (hi.le l0)) fun s1 l1 => ?_
    prim []
    have : ∀ r, ofT b ++ ofT r = ofT (b ++ r) := fun r => by simp [ofT]
    rw [this]; exact (ih s1 (l0.trans l1) _).of (by simp)
  | other hi h ih =>
    intro s0 l0 b; unfold eachX initArg
    have : ((!w) == w) = false := by cases w <;> rfl
    prim [this]
    refine vb (c_posix D (hi.le l0)) fun s1 l1 => ?_
    have : ∀ t, ofT b ++ [Ob.str t] = ofT (b ++ [t]) := fun t => by simp [ofT]
    rw [this]; exact (ih s1 (l0.trans l1) _).of (by simp)
theorem getElem_lt {β : Type} {l : List β} {j : Nat} {x : β} (h : l[j]? = some x) : j < l.length := (List.getElem?_eq_some_iff.1 h).1
/-- `cls(*args)` is a new path of these texts. -/
theorem make_run (D : Deep E 4 W) {l : List Ob} {r : List T} (h : Args E s w l r) : New E (make W (.cls w) l) s w r := by
  obtain ⟨W', rfl⟩ := D.one
  have l1 : Le E s { s with heap := s.heap ++ [{ w }] } := ⟨fun w' j raw' ⟨x, a, b⟩ => ⟨x, by rw [List.getElem?_append_left (getElem_lt a)]; exact a, b⟩, fun w' j a => by
    dsimp only; rw [List.getElem?_append_left (getElem_lt a)]; exact a, .refl _, .refl _, .refl _⟩
  have e1 : pureNew (step E W') (.cls w) s = (.ok (.path w s.heap.length), { s with heap := s.heap ++ [{ w }] }) := by
    unfold pureNew
    have : (step E W').glob "PurePath" = .glob "PurePath" := by simp [step]
    rw [this]; rfl
  obtain ⟨v, s2, e2, l2, rfl⟩ := initArgs_run D s.heap.length (h.le l1) _ (.refl _) []
  have b := l2.blank w s.heap.length (by simp)
  have e3 : (step E W').setattr "_raw_paths" (.path w s.heap.length) (.lst (ofT ([] ++ r))) s2 = (.ok (), { s2 with heap := s2.heap.modify s.heap.length fun x => { x with raw := some r } }) := by
    show setRec s.heap.length (fun x => { x with raw := some (strs (ofT ([] ++ r))) }) s2 = _; rw [strs_ofT]; rfl
  have l12 := l1.trans l2
  have l3 : Le E s { s2 with heap := s2.heap.modify s.heap.length fun x => { x with raw := some r } } := by
    refine ⟨fun w' j raw' a => ?_, fun w' j a => ?_, l12.pars, l12.cells, l12.its⟩
    · obtain ⟨x, a', _⟩ := id a
      have ne : s.heap.length ≠ j := by have := getElem_lt a'; omega
      obtain ⟨y, c, d⟩ := l12.paths w' j raw' a
      exact ⟨y, by simp [keep_modify, ne, c], d⟩
    · have ne : s.heap.length ≠ j := by have := getElem_lt a; omega
      simp [keep_modify, ne, l12.blank w' j a]
  have e2 : eachX (initArg (step E W') (.path w s.heap.length)) l [] { s with heap := s.heap ++ [{ w }] } = (.ok (ofT ([] ++ r)), s2) := e2
  refine ⟨.path w s.heap.length, _, ?_, l3, _, rfl, { w := w, raw := some r }, ?_, ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold make; rw [bind_run, e1]; dsimp only; unfold pureInit; dsimp only; rw [bb, bind_run, e2]
    dsimp only; rw [s_lst, bind_run, e3]; rfl
  · simp [b]
  all_goals (intro x h; cases h)
theorem c_make (D : Deep E 5 W) {l : List Ob} {r : List T} (h : Args E s w l r) : New E (W.callKw (.cls w) l []) s w r := by
  obtain ⟨_, rfl, D⟩ := D; exact make_run D h
/-- `p.with_segments(*l)` -/
theorem withSegments_run (D : Deep E 5 W) {l : List Ob} {r : List T} (h : Args E s w l r) : New E (withSegments W (.path w i, l)) s w r := by
  have k := c_make D h
  obtain ⟨W', rfl⟩ := D.one; unfold withSegments; prim []; exact k
theorem c_segs (D : Deep E 6 W) {l : List Ob} {r : List T} (h : Args E s w l r) : New E (W.call "_.with_segments(*_)" (.path w i :: l)) s w r := by
  obtain ⟨_, rfl, D⟩ := D; exact withSegments_run D h
theorem c_segs1 (D : Deep E 6 W) {a : Ob} {r : List T} (h : Args E s w [a] r) : New E (W.call "_.with_segments(_)" [.path w i, a]) s w r := by
  obtain ⟨_, rfl, D⟩ := D; exact withSegments_run D h
theorem c_segs2 (D : Deep E 6 W) {a b : Ob} {r : List T} (h : Args E s w [a, b] r) : New E (W.call "_.with_segments(_, _)" [.path w i, a, b]) s w r := by
  obtain ⟨_, rfl, D⟩ := D; exact withSegments_run D h
/-- `p.joinpath(*l)` and `p / x`: a new path with the texts of `p` and then those of the arguments -/
theorem joinpath_run (D : Deep E 6 W) (h : Is E s w i raw) {l : List Ob} {r : List T} (hl : Args E s w l r) : New E (joinpath W (.path w i, l)) s w (raw ++ r) :=
  c_segs D (.path h hl)
theorem truediv_run (D : Deep E 6 W) (h : Is E s w i raw) {a : Ob} {r : List T} (hl : Args E s w [a] r) : New E (truediv W (.path w i, a)) s w (raw ++ r) :=
  To.try_ (c_segs2 D (.path h hl))

/-! ### `_from_parsed_parts` -/

/-- The names as a list, or as the cell that `copy()` has made -/
def Tl (s : PS) (v : Ob) (l : List T) : Prop := v = .lst (ofT l) ∨ ∃ j, v = .cell j ∧ s.cells[j]? = some l
theorem Tl.le {s' : PS} {v : Ob} {l : List T} (h : Tl s v l) (e : Le E s s') : Tl s' v l := h.imp id fun ⟨j, a, b⟩ => ⟨j, a, e.cells j l b⟩
theorem Tl.names {v : Ob} {l : List T} (h : Tl s v l) : namesOf s v = l := by
  rcases h with rfl | ⟨j, rfl, h⟩
  · exact strs_ofT l
  · show s.cells.getD j [] = l; rw [List.getD_eq_getElem?_getD, h]; rfl
theorem t_truth {v : Ob} {l : List T} (h : Tl s v l) : Val E ((step E W).truth v) s !l.isEmpty := by
  rcases h with rfl | ⟨j, rfl, h⟩
  · rw [s_truth_lst]; cases l <;> exact val_pure _
  · refine ⟨_, s, rfl, .refl _, ?_⟩; show (!(s.cells.getD j []).isEmpty) = _; rw [List.getD_eq_getElem?_getD, h]; rfl
theorem t_join {v : Ob} {l : List T} (h : Tl s v l) (c : Nat) : Val E ((step E W).call "_.join(_)" [.str [c], v]) s (.str (joinT c l)) := by
  rcases h with rfl | ⟨j, rfl, h⟩
  · rw [s_join, strs_ofT]; exact val_pure _
  · refine ⟨_, s, rfl, .refl _, ?_⟩; show Ob.str (joinT c (s.cells.getD j [])) = _; rw [List.getD_eq_getElem?_getD, h]; rfl
theorem t_add {v : Ob} {l : List T} (h : Tl s v l) (a : List Ob) : Val E ((step E W).call "_ + _" [.lst a, v]) s (.lst (a ++ ofT l)) := by
  rcases h with rfl | ⟨j, rfl, h⟩
  · rw [s_addl]; exact val_pure _
  · refine ⟨_, s, rfl, .refl _, ?_⟩; show Ob.lst (a ++ ofT (s.cells.getD j [])) = _; rw [List.getD_eq_getElem?_getD, h]; rfl
theorem t_item0 {v : Ob} {a : T} {l : List T} (h : Tl s v (a :: l)) : Val E ((step E W).call "_[_]" [v, .int 0]) s (.str a) := by
  rcases h with rfl | ⟨j, rfl, h⟩
  · exact val_pure _
  · refine ⟨.str a, s, ?_, .refl _, rfl⟩
    show (match (s.cells.getD j [])[at_ (s.cells.getD j []).length 0]? with | some x => (pure (Ob.str x) : PM Ob) | none => raise (.exc "IndexError" [])) s = _
    rw [List.getD_eq_getElem?_getD, h]; rfl
theorem format_run {v : Ob} (d r : T) {l : List T} (h : Tl s v l) : Val E (formatParts (step E W) (.path w i, .str d, .str r, v)) s (.str (Text.format w (d, r, l))) := by
  unfold formatParts Text.format; prim []
  by_cases h1 : d.isEmpty = true
  · by_cases h2 : r.isEmpty = true
    · simp only [h1, h2]; prim [Bool.not_true]
      refine vb (t_truth h) fun s1 l1 => ?_
      cases l with
      | nil => exact t_join (h.le l1) _
      | cons a l =>
        prim [List.isEmpty_cons, Bool.not_false, Bool.or_false]
        refine vb (t_item0 (h.le l1)) fun s2 l2 => ?_
        have h := (h.le l1).le l2
        prim []; unfold Text.hasDrive
        by_cases h3 : (splitroot w a).1.isEmpty = true
        · simp only [h3]; prim [Bool.not_true]; exact t_join h _
        · simp only [Bool.eq_false_iff.2 h3]; prim [Bool.not_false]
          refine vb (t_add h _) fun s3 _ => ?_
          rw [s_join]
          have : strs ([Ob.str (cs ".")] ++ ofT (a :: l)) = [46] :: a :: l := strs_ofT ([46] :: a :: l)
          rw [this]; exact val_pure _
    · simp only [h1, Bool.eq_false_iff.2 h2]; prim [Bool.not_true, Bool.not_false, Bool.or_true]
      refine vb (t_join h _) fun s1 _ => ?_
      prim []; exact val_pure _
  · simp only [Bool.eq_false_iff.2 h1]; prim [Bool.not_false, Bool.true_or]
    refine vb (t_join h _) fun s1 _ => ?_
    prim []; exact val_pure _
theorem c_formatv (D : Deep E 1 W) {v : Ob} (d r : T) {l : List T} (h : Tl s v l) : Val E (W.call "_._format_parsed_parts(_, _, _)" [.path w i, .str d, .str r, v]) s (.str (Text.format w (d, r, l))) := by
  obtain ⟨_, rfl, _, rfl⟩ := D; exact format_run d r h
theorem set_str (h : Is E s w i raw) {t : T} (ht : t = show_ w (pts w raw)) : Val E ((step E W).setattr "_str" (.path w i) (.str t)) s () := by
  subst ht
  obtain ⟨s', e, l, _⟩ := set_slot (f := fun r => { r with str := some (show_ w (pts w raw)) }) h fun r f => { f with str := fun _ e => (Option.some.inj e).symm }
  exact ⟨(), s', e, l, rfl⟩
theorem fromString_run (D : Deep E 6 W) {t : T} (ht : (if t.isEmpty then [46] else t) = show_ w (parse w t)) : New E (fromString W (.path w i, .str t)) s w [t] := by
  unfold fromString
  refine To.bind (c_segs1 D (.str t .nil)) fun a s1 l1 ⟨j, e, h⟩ => ?_
  subst e; obtain ⟨W', rfl⟩ := D.one
  prim []
  have : (if (!t.isEmpty) = true then Ob.str t else .str (cs ".")) = .str (show_ w (pts w [t])) := by
    show _ = Ob.str (show_ w (parse w t)); rw [← ht]; cases t <;> rfl
  rw [this]
  exact vb (set_str h rfl) fun s2 l2 => to_pure ⟨j, rfl, h.le l2⟩
theorem c_fromString (D : Deep E 7 W) {t : T} (ht : (if t.isEmpty then [46] else t) = show_ w (parse w t)) : New E (W.call "_._from_parsed_string(_)" [.path w i, .str t]) s w [t] := by
  obtain ⟨_, rfl, D⟩ := D; exact fromString_run D ht
/-- The text without the '.' of the empty path is read as the same path. -/
theorem parse_format {q : Parts} (h : parse w (show_ w q) = q) : parse w (Text.format w q) = q := by
  unfold show_ at h; dsimp only at h; split at h
  · rename_i e; rw [List.isEmpty_iff.1 e]; rw [← h]; cases w <;> decide +kernel
  · exact h
/-- `_from_parsed_parts` gives a path with these parts, if they are what its text is read as. -/
theorem fromParts_run (D : Deep E 7 W) {q : Parts} (hq : parse w (show_ w q) = q) {v : Ob} (hv : Tl s v q.2.2) : Gives E (fromParts W (.path w i, .str q.1, .str q.2.1, v)) s w q := by
  unfold fromParts
  refine vb (c_formatv (D.to (by decide)) q.1 q.2.1 hv) fun s1 l1 => ?_
  have pf := parse_format hq
  refine To.bind (c_fromString D (t := Text.format w q) (by rw [pf]; rfl)) fun a s2 l2 ⟨j, e, h⟩ => ?_
  subst e; obtain ⟨W', rfl⟩ := D.one
  have hv := (hv.le l1).le l2
  have hp : pts w [Text.format w q] = q := pf
  obtain ⟨s3, e3, l3, _⟩ := set_drv (W := W') h
  rw [hp] at e3; refine exb e3 l3 ?_
  obtain ⟨s4, e4, l4, _⟩ := set_root (W := W') (h.le l3)
  rw [hp] at e4; refine exb e4 l4 ?_
  obtain ⟨s5, e5, l5, _⟩ := set_tail (W := W') (v := v) ((h.le l3).le l4) (by rw [hp]; exact ((hv.le l3).le l4).names)
  refine exb e5 l5 (to_pure ⟨j, _, rfl, ((h.le l3).le l4).le l5, hp⟩)
theorem c_fromParts (D : Deep E 8 W) {q : Parts} (hq : parse w (show_ w q) = q) {v : Ob} (hv : Tl s v q.2.2) : Gives E (W.call "_._from_parsed_parts(_, _, _)" [.path w i, .str q.1, .str q.2.1, v]) s w q := by
  obtain ⟨_, rfl, D⟩ := D; exact fromParts_run D hq hv
end
end PyLean.TextLibs.Pl.Obj
