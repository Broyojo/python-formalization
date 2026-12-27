import PyLean.TextLibs.Pl.ObjMake

/-! `parts`, `anchor`, `name`, `stem`, `suffix`, `parent`, `with_name`, `with_stem` and `with_suffix` compute the functions of Pl/Text.lean -/

namespace PyLean.TextLibs.Pl.Text
/-- `with_stem`, Lib/pathlib/__init__.py:420-429 -/
def withStem (w : Bool) (p : Parts) (s : T) : Option Parts :=
  if (suffixOf (nameOf p)).isEmpty then withName w p s else if s.isEmpty then none else withName w p (s ++ suffixOf (nameOf p))
end PyLean.TextLibs.Pl.Text
namespace PyLean.TextLibs.Pl.Obj

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Pl.Text (cut joinT dots splitroot sepOf Parts parse show_ nameOf parentOf stemOf suffixOf)

section
variable {E : Env} {W : World PS Ob} {α : Type} {s : PS} {w : Bool} {i : Nat} {raw : List T}

theorem at_last {β : Type} (l : List β) : l[at_ l.length (-1)]? = l.getLast? := by
  have : at_ l.length (-1) = l.length - 1 := by unfold at_; simp; omega
  rw [this, List.getLast?_eq_getElem?]
theorem upTo_last {β : Type} (l : List β) : upTo l (-1) = l.dropLast := by
  have : at_ l.length (-1) = l.length - 1 := by unfold at_; simp; omega
  unfold upTo; rw [this, List.dropLast_eq_take]
theorem ofT_upTo (l : List T) (n : Int) : upTo (ofT l) n = ofT (upTo l n) := by unfold upTo ofT; rw [List.map_take, List.length_map]
theorem ofT_from (l : List T) (n : Int) : from_ (ofT l) n = ofT (from_ l n) := by unfold from_ ofT; rw [List.map_drop, List.length_map]
theorem ofT_empty (l : List T) : (ofT l).isEmpty = l.isEmpty := by cases l <;> rfl
/-- `parts` -/
theorem parts_run (D : Deep E 2 W) (h : Is E s w i raw) : Val E (parts W (.path w i)) s (.tup (ofT (Text.partsOf (pts w raw)))) := by
  unfold parts Text.partsOf
  refine vb (a_drive D h) fun s1 l1 => ?_
  have h := h.le l1
  obtain ⟨W', e⟩ := D.one
  have t1 : ∀ t, W.truth (.str t) = pure !t.isEmpty := fun t => by rw [e]; rfl
  have t2 : ∀ a b, W.call "_ + _" [.str a, .str b] = pure (.str (a ++ b)) := fun a b => by rw [e]; rfl
  have t3 : ∀ l, W.items (.lst l) = pure l := fun l => by rw [e]; rfl
  have t4 : ∀ l, W.tup l = .tup l := fun l => by rw [e]; rfl
  rw [t1, pb]
  have K : ∀ s, Is E s w i raw → Val E (do
      let d ← W.attr "drive" (.path w i)
      let a ← W.call "_ + _" [d, ← W.attr "root" (.path w i)]
      return W.tup (a :: (← W.items (← W.attr "_tail" (.path w i))))) s (.tup (ofT (((pts w raw).1 ++ (pts w raw).2.1) :: (pts w raw).2.2))) := fun s h => by
    refine vb (a_drive D h) fun s1 l1 => ?_
    have h := h.le l1
    refine vb (a_root D h) fun s2 l2 => ?_
    rw [t2, pb]
    refine vb (a_tail D (h.le l2)) fun s3 l3 => ?_
    rw [t3, pb, t4]; exact val_pure _
  by_cases h1 : (pts w raw).1.isEmpty = true
  · rw [h1]
    refine vb (a_root D h) fun s2 l2 => ?_
    have h := h.le l2
    rw [t1, pb]
    by_cases h2 : (pts w raw).2.1.isEmpty = true
    · rw [h2]
      refine vb (a_tail D h) fun s3 l3 => ?_
      rw [t3, pb, t4]; exact val_pure _
    · rw [Bool.eq_false_iff.2 h2]; exact K s2 h
  · rw [Bool.eq_false_iff.2 h1]; exact K s1 h
theorem anchor_run (D : Deep E 2 W) (h : Is E s w i raw) : Val E (anchor W (.path w i)) s (.str ((pts w raw).1 ++ (pts w raw).2.1)) := by
  unfold anchor
  refine vb (a_drive D h) fun s1 l1 => vb (a_root D (h.le l1)) fun s2 l2 => ?_
  obtain ⟨W', rfl⟩ := D.one; prim []; exact val_pure _
theorem name_run (D : Deep E 2 W) (h : Is E s w i raw) : Val E (name W (.path w i)) s (.str (nameOf (pts w raw))) := by
  unfold name nameOf
  refine vb (a_tail D h) fun s1 l1 => ?_
  obtain ⟨W', rfl⟩ := D.one; prim [ofT_empty]
  cases e : (pts w raw).2.2 with
  | nil => exact val_pure _
  | cons a l =>
    prim [List.isEmpty_cons, Bool.not_false]
    show Val E (match (ofT (a :: l))[at_ (ofT (a :: l)).length (-1)]? with | some x => (pure x : PM Ob) | none => raise (.exc "IndexError" [])) s1 _
    rw [at_last]; unfold ofT; rw [List.getLast?_map]
    cases e' : (a :: l).getLast? with
    | none => simp at e'
    | some x => exact val_pure _
theorem a_name (D : Deep E 3 W) (h : Is E s w i raw) : Val E (W.attr "name" (.path w i)) s (.str (nameOf (pts w raw))) := by
  obtain ⟨_, rfl, D⟩ := D; exact name_run D h
theorem lastAt_dot (t : T) : lastAt 46 t = Text.lastDot t := by
  induction t with
  | nil => rfl
  | cons a t ih => unfold lastAt Text.lastDot; rw [ih]; cases Text.lastDot t <;> rfl
theorem lastDot_lt {t : T} {j : Nat} (h : Text.lastDot t = some j) : j < t.length := by
  have := congrArg List.length (Text.lastDot_some h).1; simp at this; omega
theorem upTo_nat {β : Type} (l : List β) (j : Nat) : upTo l (j : Int) = l.take j := by
  unfold upTo at_; rw [ite_eq_right (by omega)]; rfl
theorem from_nat {β : Type} (l : List β) (j : Nat) : from_ l (j : Int) = l.drop j := by
  unfold from_ at_; rw [ite_eq_right (by omega)]; rfl
theorem stem_run (D : Deep E 3 W) (h : Is E s w i raw) : Val E (stem W (.path w i)) s (.str (stemOf (nameOf (pts w raw)))) := by
  unfold stem stemOf
  refine vb (a_name D h) fun s1 l1 => ?_
  obtain ⟨W', rfl⟩ := D.one
  have e : cs "." = [46] := rfl
  prim [e, lastAt_dot]
  cases k : Text.lastDot (nameOf (pts w raw)) with
  | none => exact val_pure _
  | some j =>
    have : (j : Int) ≠ -1 := by omega
    dsimp only; rw [ite_eq_left this]; prim [upTo_nat]
    show Val E (if (!(dots _).isEmpty) = true then _ else _) _ _
    by_cases k2 : (dots ((nameOf (pts w raw)).take j)).isEmpty = true
    · rw [k2]; exact val_pure _
    · rw [Bool.eq_false_iff.2 k2]; exact val_pure _
theorem suffix_run (D : Deep E 3 W) (h : Is E s w i raw) : Val E (suffix W (.path w i)) s (.str (suffixOf (nameOf (pts w raw)))) := by
  unfold suffix suffixOf
  refine vb (a_name D h) fun s1 l1 => ?_
  obtain ⟨W', rfl⟩ := D.one
  have e : cs "." = [46] := rfl
  have e2 : ∀ t : T, t.dropWhile (· == 46) = dots t := fun _ => rfl
  prim [e, lastAt_dot, e2]
  cases k : Text.lastDot (dots (nameOf (pts w raw))) with
  | none => exact val_pure _
  | some j =>
    have : (j : Int) ≠ -1 := by omega
    dsimp only; rw [ite_eq_left this]; prim [from_nat]; exact val_pure _
theorem a_stem (D : Deep E 4 W) (h : Is E s w i raw) : Val E (W.attr "stem" (.path w i)) s (.str (stemOf (nameOf (pts w raw)))) := by
  obtain ⟨_, rfl, D⟩ := D; exact stem_run D h
theorem a_suffix (D : Deep E 4 W) (h : Is E s w i raw) : Val E (W.attr "suffix" (.path w i)) s (.str (suffixOf (nameOf (pts w raw)))) := by
  obtain ⟨_, rfl, D⟩ := D; exact suffix_run D h
theorem pts_real (w : Bool) (raw : List T) : Text.Real w (pts w raw) := ⟨_, rfl⟩
/-- `parent`: the path itself, if it has no name, else a new one -/
theorem parent_run (D : Deep E 8 W) (h : Is E s w i raw) : Gives E (parent W (.path w i)) s w (parentOf (pts w raw)) := by
  unfold parent
  refine vb (a_drive (D.to (by decide)) h) fun s1 l1 => ?_
  have h := h.le l1
  refine vb (a_root (D.to (by decide)) h) fun s2 l2 => ?_
  have h := h.le l2
  refine vb (a_tail (D.to (by decide)) h) fun s3 l3 => ?_
  have h := h.le l3
  have R := (Text.real_parent (pts_real w raw)).2
  have k : ∀ s v, Tl s v (parentOf (pts w raw)).2.2 → Gives E (W.call "_._from_parsed_parts(_, _, _)" [.path w i, .str (pts w raw).1, .str (pts w raw).2.1, v]) s w (parentOf (pts w raw)) := fun s v hv => c_fromParts D R hv
  obtain ⟨W', rfl⟩ := D.one; prim [ofT_empty]
  cases e : (pts w raw).2.2 with
  | nil =>
    refine to_pure ⟨i, raw, rfl, h, ?_⟩
    unfold parentOf; rw [e]; exact Prod.ext rfl (Prod.ext rfl e)
  | cons a l =>
    prim [List.isEmpty_cons, Bool.not_false, ofT_upTo, upTo_last]
    refine k _ _ (.inl ?_); unfold parentOf; rw [e]
    show Ob.lst (ofT (a :: l)).dropLast = Ob.lst (ofT (a :: l).dropLast); unfold ofT; rw [List.map_dropLast]
theorem a_parent (D : Deep E 9 W) (h : Is E s w i raw) : Gives E (W.attr "parent" (.path w i)) s w (parentOf (pts w raw)) := by
  obtain ⟨_, rfl, D⟩ := D; exact parent_run D h

/-! ### `with_name` and what is made of it -/

/-- `repr(p)` -/
def reprOf (E : Env) (w : Bool) (p : Parts) : T := cs (if w then "PureWindowsPath" else "PurePosixPath") ++ cs "(" ++ E.rep ((show_ w p).map fun c => if c == sepOf w then 47 else c) ++ cs ")"
theorem r_repr (D : Deep E 5 W) (h : Is E s w i raw) : Val E (W.repr (.path w i)) s (reprOf E w (pts w raw)) := by
  obtain ⟨W, rfl, D⟩ := D
  show Val E (do let r ← pureRepr W (.path w i); pure (textOf r)) s _
  have k := c_posix D h
  obtain ⟨W', rfl⟩ := D.one
  unfold pureRepr; prim []
  refine vb k fun s1 _ => ?_
  prim []; exact val_pure _
theorem within_one (c : Nat) (t : T) : within [c] t = t.contains c := by
  induction t with
  | nil => rfl
  | cons a t ih => unfold within; rw [ih, prefix_head, List.contains_cons]; congr 1; show (a == c) = _; exact Bool.beq_comm
theorem badName_run (n : T) : badName (step E W) (.parser w) (.str n) = pure (Text.badName w n) := by
  unfold badName Text.badName; prim [within_one]
  have e : cs "." = [46] := rfl
  rw [e]
  by_cases h1 : n.isEmpty = true
  · simp [h1]
  · by_cases h2 : n.contains (sepOf w) = true
    · simp only [Bool.eq_false_iff.2 h1, h2, Bool.false_or, Bool.true_or, Bool.not_false, Bool.true_eq_false, ite_true, ite_false]
    · cases w
      · simp only [Bool.eq_false_iff.2 h1, Bool.eq_false_iff.2 h2, Bool.false_eq_true, ite_false]; prim [Bool.not_false, Bool.true_eq_false, Bool.false_or, Bool.false_and]
      · have : ([47] : T).isEmpty = false := rfl
        simp only [Bool.eq_false_iff.2 h1, Bool.eq_false_iff.2 h2, ite_true]; prim [this, Bool.not_false, Bool.true_eq_false, Bool.false_or, Bool.true_and, within_one]
        by_cases h3 : n.contains 47 = true
        · simp only [h3, ite_true, Bool.true_or]
        · simp only [Bool.eq_false_iff.2 h3, Bool.false_or, Bool.false_eq_true, ite_false]
/-- The texts of ValueError of `with_name` -/
def nameText (E : Env) (w : Bool) (p : Parts) (n : T) : T := if Text.badName w n = true then cs "Invalid name " ++ E.rep n else reprOf E w p ++ cs " has an empty name"
theorem To.step {β : Type} {m m' : PM β} {s' : PS} {Q : β → PS → Prop} (e : m s = m' s') (l : Le E s s') (k : To E m' s' Q) : To E m s Q := by
  obtain ⟨a, t, e', l', q⟩ := k; exact ⟨a, t, e.trans e', l.trans l', q⟩
theorem Er.step {β : Type} {m m' : PM β} {s' : PS} {x : Ob} (e : m s = m' s') (l : Le E s s') (k : Er E m' s' x) : Er E m s x := by
  obtain ⟨t, e', l'⟩ := k; exact ⟨t, e.trans e', l.trans l'⟩
theorem le_cells (l : List T) : Le E s { s with cells := s.cells ++ [l] } := ⟨fun _ _ _ h => h, fun _ _ h => h, .refl _, .app _ _, .refl _⟩
theorem set_last {β : Type} {l : List β} (h : l ≠ []) (x : β) : l.set (at_ l.length (-1)) x = l.dropLast ++ [x] := by
  have : at_ l.length (-1) = l.dropLast.length := by unfold at_; rw [List.length_dropLast]; simp; omega
  rw [this]; conv => lhs; arg 1; rw [← List.dropLast_concat_getLast h]
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]; rfl
theorem copy_run {β : Type} (l : List T) (F : Ob → PM β) : ((step E W).call "_.copy()" [.lst (ofT l)] >>= F) s = F (.cell s.cells.length) { s with cells := s.cells ++ [l] } := by
  have : (step E W).call "_.copy()" [.lst (ofT l)] s = (.ok (.cell s.cells.length), { s with cells := s.cells ++ [strs (ofT l)] }) := rfl
  rw [bind_run, this, strs_ofT]
theorem truth_cell {β : Type} {j : Nat} {l : List T} (h : s.cells[j]? = some l) (F : Bool → PM β) : ((step E W).truth (.cell j) >>= F) s = F (!l.isEmpty) s := by
  have : (step E W).truth (.cell j) s = (.ok !(s.cells.getD j []).isEmpty, s) := rfl
  rw [bind_run, this, List.getD_eq_getElem?_getD, h]; rfl
theorem modify_last {β : Type} (l0 : List β) (x : β) (f : β → β) : (l0 ++ [x]).modify l0.length f = l0 ++ [f x] := by
  induction l0 with
  | nil => rfl
  | cons a l0 ih => simp only [List.cons_append, List.length_cons, List.modify_succ_cons, ih]
theorem set_cell {β : Type} {l0 : List (List T)} {l : List T} (n : T) (h : s.cells = l0 ++ [l]) (F : Ob → PM β) :
    ((step E W).call "_[_] = _" [.cell l0.length, .int (-1), .str n] >>= F) s = F .none { s with cells := l0 ++ [l.set (at_ l.length (-1)) n] } := by
  have : (step E W).call "_[_] = _" [.cell l0.length, .int (-1), .str n] s = (.ok .none, { s with cells := s.cells.modify l0.length fun l => l.set (at_ l.length (-1)) n }) := rfl
  rw [bind_run, this, h]; dsimp only; congr 2
  exact modify_last _ _ _
/-- `with_name`: a new path with the parts of `Text.withName`, or ValueError -/
theorem withName_run (D : Deep E 8 W) (h : Is E s w i raw) (n : T) : match Text.withName w (pts w raw) n with
    | some q => Gives E (withName W (.path w i, .str n)) s w q
    | none => Er E (withName W (.path w i, .str n)) s (.exc "ValueError" [.str (nameText E w (pts w raw) n)]) := by
  have K := fun (s : PS) (h : Is E s w i raw) q (hq : parse w (show_ w q) = q) v hv => c_fromParts (i := i) (s := s) D (q := q) hq (v := v) hv
  have Dr := fun s => r_repr (s := s) (i := i) (raw := raw) (w := w) (D.to (by decide : 5 ≤ 8))
  have D2 : Deep E 2 W := D.to (by decide)
  have Hq := fun q => Text.real_withName (q := q) (n := n) (pts_real w raw)
  unfold withName nameText
  obtain ⟨W', rfl⟩ := D.one
  prim [badName_run, fail]
  unfold Text.withName at Hq ⊢
  by_cases b : Text.badName w n = true
  · simp only [b, Bool.true_or, ite_true]; exact er_raise _
  · simp only [Bool.eq_false_iff.2 b, Bool.false_or, Bool.false_eq_true, ite_false] at Hq ⊢
    have Tt := a_tail (i := i) (raw := raw) (w := w) (s := s) D2 h
    cases e : (pts w raw).2.2 with
    | nil =>
      rw [e] at Tt
      simp only [List.isEmpty_nil, ite_true]
      refine ve Tt fun s1 l1 => ?_
      refine Er.step ((copy_run _ _).trans (truth_cell (l := []) (by simp) _)) (le_cells _) ?_
      prim [List.isEmpty_nil, Bool.not_true]
      exact ve (Dr _ ((h.le l1).le (le_cells _))) fun s2 _ => er_raise _
    | cons a l =>
      rw [e] at Tt
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      refine vb Tt fun s1 l1 => ?_
      refine To.step (((copy_run _ _).trans (truth_cell (s := { s1 with cells := s1.cells ++ [a :: l] }) (l := a :: l) (by simp) _)).trans (set_cell (s := { s1 with cells := s1.cells ++ [a :: l] }) (l0 := s1.cells) (l := a :: l) n rfl _)) (le_cells _) ?_
      have h := (h.le l1).le (le_cells ((a :: l).set (at_ (a :: l).length (-1)) n))
      have hv : Tl { s1 with cells := s1.cells ++ [(a :: l).set (at_ (a :: l).length (-1)) n] } (.cell s1.cells.length) ((a :: l).dropLast ++ [n]) :=
        .inr ⟨_, rfl, by rw [set_last (by simp)]; simp⟩
      refine vb (a_drive D2 h) fun s2 l2 => vb (a_root D2 (h.le l2)) fun s3 l3 => ?_
      have hq := (Hq _ (by rw [e]; rfl)).2.1
      exact K _ ((h.le l2).le l3) _ hq _ ((hv.le l2).le l3)
theorem c_withName (D : Deep E 9 W) (h : Is E s w i raw) (n : T) : match Text.withName w (pts w raw) n with
    | some q => Gives E (W.call "_.with_name(_)" [.path w i, .str n]) s w q
    | none => Er E (W.call "_.with_name(_)" [.path w i, .str n]) s (.exc "ValueError" [.str (nameText E w (pts w raw) n)]) := by
  obtain ⟨_, rfl, D⟩ := D; exact withName_run D h n
/-- A path with the parts `o`, or ValueError with the text `t` for none -/
def Out (E : Env) (m : PM Ob) (s : PS) (w : Bool) (o : Option Parts) (t : T) : Prop := match o with
  | some q => Gives E m s w q
  | none => Er E m s (.exc "ValueError" [.str t])
theorem Out.after {β : Type} {m : PM β} {f : β → PM Ob} {v : β} {o : Option Parts} {t : T} (h : Val E m s v) (k : ∀ s', Le E s s' → Out E (f v) s' w o t) : Out E (m >>= f) s w o t := by
  cases o with
  | some q => exact vb h k
  | none => exact ve h k
/-- The texts of ValueError of `with_stem` and `with_suffix` -/
def stemText (E : Env) (w : Bool) (p : Parts) (n : T) : T :=
  if (suffixOf (nameOf p)).isEmpty then nameText E w p n else if n.isEmpty then reprOf E w p ++ cs " has a non-empty suffix" else nameText E w p (n ++ suffixOf (nameOf p))
def suffixText (E : Env) (w : Bool) (p : Parts) (x : T) : T :=
  if (stemOf (nameOf p)).isEmpty then reprOf E w p ++ cs " has an empty name" else if !x.isEmpty && x.head? != some 46 then cs "Invalid suffix " ++ E.rep x else nameText E w p (stemOf (nameOf p) ++ x)
theorem withStem_run (D : Deep E 9 W) (h : Is E s w i raw) (n : T) : Out E (withStem W (.path w i, .str n)) s w (Text.withStem w (pts w raw) n) (stemText E w (pts w raw) n) := by
  unfold withStem Text.withStem stemText
  refine Out.after (a_suffix (D.to (by decide)) h) fun s1 l1 => ?_
  have h := h.le l1
  have K := fun n => c_withName D h n
  have Dr := r_repr (D.to (by decide : 5 ≤ 9)) h
  obtain ⟨W', rfl⟩ := D.one; prim [fail]
  by_cases h1 : (suffixOf (nameOf (pts w raw))).isEmpty = true
  · simp only [h1]; prim [Bool.not_true]; exact K n
  · simp only [Bool.eq_false_iff.2 h1]; prim [Bool.not_false]
    by_cases h2 : n.isEmpty = true
    · simp only [h2]; prim [Bool.not_true]; exact ve Dr fun _ _ => er_raise _
    · simp only [Bool.eq_false_iff.2 h2]; prim [Bool.not_false]; exact K _
theorem withSuffix_run (D : Deep E 9 W) (h : Is E s w i raw) (n : T) : Out E (withSuffix W (.path w i, .str n)) s w (Text.withSuffix w (pts w raw) n) (suffixText E w (pts w raw) n) := by
  unfold withSuffix Text.withSuffix suffixText
  refine Out.after (a_stem (D.to (by decide)) h) fun s1 l1 => ?_
  have h := h.le l1
  have K := fun n => c_withName D h n
  have Dr := r_repr (D.to (by decide : 5 ≤ 9)) h
  have e : cs "." = [46] := rfl
  obtain ⟨W', rfl⟩ := D.one; prim [fail, e, prefix_head]
  by_cases h1 : (stemOf (nameOf (pts w raw))).isEmpty = true
  · simp only [h1]; prim [Bool.not_true]; exact ve Dr fun _ _ => er_raise _
  · simp only [Bool.eq_false_iff.2 h1]; prim [Bool.not_false]
    by_cases h2 : n.isEmpty = true
    · simp only [h2]; prim [Bool.not_true, Bool.false_and]; exact K _
    · simp only [Bool.eq_false_iff.2 h2]; prim [Bool.not_false, Bool.true_and]
      by_cases h3 : (n.head? == some 46) = true
      · have h3' : (n.head? != some 46) = false := by simpa using h3
        simp only [h3, h3']; prim [Bool.not_true]; exact K _
      · have h3' : (n.head? != some 46) = true := by simpa using h3
        simp only [Bool.eq_false_iff.2 h3, h3']; prim [Bool.not_false]; exact er_raise _
end
end PyLean.TextLibs.Pl.Obj
