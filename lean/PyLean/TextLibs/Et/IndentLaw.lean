import PyLean.TextLibs.Et.LawBase

/-! `indent` changes only texts and tails that are white space, and nothing else of a tree. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.TextLibs.Lh (ite_run)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- Elements are numbers here, so that one can be a child in two places. The state: the text and the tail of each, `''` for None, and the names of all other attributes that were set. -/
structure Ind where
  text : Nat → T
  tail : Nat → T
  other : List String
def wsT : T := cs " \t\r\n"
/-- None, `''` or only space, tab, CR and LF -/
def White (t : T) : Prop := ∀ x ∈ t, x ∈ wsT
/-- `t.strip(w)` -/
def stripT (w t : T) : T := ((t.dropWhile (· ∈ w)).reverse.dropWhile (· ∈ w)).reverse
/-- The world of `indent` on elements with the children `K` -/
def indW (K : Nat → List Nat) : World (Q Ind) Z := { base _ with
  attr := fun m o => match m, o with
    | "text", .int i => fun s => (.ok (.str (s.1.text i.toNat)), s)
    | "tail", .int i => fun s => (.ok (.str (s.1.tail i.toNat)), s)
    | m, _ => no m
  setattr := fun m o v => match m, o, v with
    | "text", .int i, .str t => fun s => (.ok (), ({ s.1 with text := fun j => if j = i.toNat then t else s.1.text j }, s.2))
    | "tail", .int i, .str t => fun s => (.ok (), ({ s.1 with tail := fun j => if j = i.toNat then t else s.1.tail j }, s.2))
    | m, _, _ => fun s => (.ok (), ({ s.1 with other := m :: s.1.other }, s.2))
  num := fun m a => match m, a with
    | "len(_)", [.int i] => give (K i.toNat).length
    | m, _ => no m
  test := fun m a => match m, a with
    | "isinstance(_, ElementTree)", [.int _] => give false
    | "_ < _", [.int a, .int b] => give (decide (a < b))
    | m, _ => no m
  call := fun m a => match m, a with
    | "iter(_)", [.int i] => push ((K i.toNat).map fun j : Nat => Z.int j)
    | "_.strip(_)", [.str t, .str w] => give (.str (stripT w t))
    | "_ + _", [.str a, .str b] => give (.str (a ++ b))
    | "_ * _", [.int n, .str t] => give (.str (List.replicate n.toNat t).flatten)
    | m, _ => no m }
/-- The indentation of a level -/
def indT (space : T) (k : Nat) : T := 10 :: (List.replicate k space).flatten
/-- What may become of a text: it stays, or it was white space and is now the indentation of a level from `level` on. -/
def Var (space : T) (level : Nat) (a b : T) : Prop := b = a ∨ White a ∧ ∃ k, level ≤ k ∧ b = indT space k
/-- What may become of the state -/
def Kept (space : T) (level : Nat) (s s' : Ind) : Prop := (∀ i, Var space level (s.text i) (s'.text i)) ∧ (∀ i, Var space level (s.tail i) (s'.tail i)) ∧ s'.other = s.other
section
variable {space : T} {level : Nat}
theorem Var.trans {a b c : T} (h : Var space level a b) (h' : Var space level b c) : Var space level a c := by
  rcases h with rfl | ⟨h, hb⟩
  · exact h'
  · rcases h' with rfl | ⟨_, hc⟩
    · exact .inr ⟨h, hb⟩
    · exact .inr ⟨h, hc⟩
theorem Kept.refl (s : Ind) : Kept space level s s := ⟨fun _ => .inl rfl, fun _ => .inl rfl, rfl⟩
theorem Kept.trans {a b c : Ind} (h : Kept space level a b) (h' : Kept space level b c) : Kept space level a c := ⟨fun i => (h.1 i).trans (h'.1 i), fun i => (h.2.1 i).trans (h'.2.1 i), h'.2.2.trans h.2.2⟩
/-- Whatever comes of `m`, the state is kept, and a value has `P`. -/
def Safe (space : T) (level : Nat) {α : Type} (m : M (Q Ind) Z α) (P : α → Prop) : Prop := ∀ s, Kept space level s.1 (m s).2.1 ∧ ∀ a, (m s).1 = .ok a → P a
variable {α β : Type}
theorem Safe.bind {m : M (Q Ind) Z α} {f : α → M (Q Ind) Z β} {P : α → Prop} {P' : β → Prop} (h : Safe space level m P) (h' : ∀ a, P a → Safe space level (f a) P') : Safe space level (m >>= f) P' := by
  intro s; have := h s; rw [bind_run]
  rcases e : m s with ⟨x | a, s'⟩ <;> rw [e] at this
  · exact ⟨this.1, fun _ h => by cases h⟩
  · have h2 := h' a (this.2 a rfl) s'
    exact ⟨this.1.trans h2.1, h2.2⟩
theorem Safe.pure {a : α} {P : α → Prop} (h : P a) : Safe space level (pure a : M (Q Ind) Z α) P := fun s => ⟨Kept.refl _, fun _ e => by cases e; exact h⟩
theorem Safe.raise {e : Z} {P : α → Prop} : Safe space level (raise e : M (Q Ind) Z α) P := fun s => ⟨Kept.refl _, fun _ e => by cases e⟩
/-- A step that changes only the iterators -/
theorem Safe.step {m : M (Q Ind) Z α} (h : ∀ s, (m s).2.1 = s.1) : Safe space level m fun _ => True := fun s => ⟨by rw [h]; exact Kept.refl _, fun _ _ => trivial⟩
theorem Safe.ite {c : Prop} [Decidable c] {a b : M (Q Ind) Z α} {P : α → Prop} (h : c → Safe space level a P) (h' : ¬c → Safe space level b P) : Safe space level (if c then a else b) P := by
  split
  · next x => exact h x
  · next x => exact h' x
theorem Safe.weak {m : M (Q Ind) Z α} {P P' : α → Prop} (h : Safe space level m P) (hp : ∀ a, P a → P' a) : Safe space level m P' := fun s => ⟨(h s).1, fun a e => hp a ((h s).2 a e)⟩
theorem safe_next (z : Z) : Safe space level ((base Ind).next z) fun _ => True := Safe.step fun s => by
  show (next_ z s).2.1 = _
  cases z <;> try rfl
  unfold next_; rcases s with ⟨a, _ | ⟨_ | ⟨_, _⟩, _⟩⟩ <;> rfl
theorem safe_while {γ : Type} {W : World (Q Ind) Z} {body : β → M (Q Ind) Z (β ⊕ γ)} {I : β → Prop} {P : γ → Prop} (h : ∀ b, I b → Safe space level (body b) fun r => match r with | .inl b => I b | .inr c => P c) :
    ∀ n b, I b → Safe space level (whileX W body n b) P
  | 0, _, _ => Safe.raise
  | n + 1, b, hb => by
    unfold whileX; refine (h b hb).bind fun r hr => ?_
    cases r with
    | inl b => exact safe_while h n b hr
    | inr c => exact Safe.pure hr
variable (K : Nat → List Nat)
theorem iter_same (o : Z) (s : Q Ind) : ((indW K).call "iter(_)" [o] s).2.1 = s.1 := by cases o <;> rfl
theorem safe_over {body : β → Z → M (Q Ind) Z β} {I : β → Prop} {n : Nat} {o : Z} {b : β} (hb : I b) (h : ∀ b x, I b → Safe space level (body b x) I) : Safe space level (over (indW K) n o b body) I := by
  unfold over; refine (Safe.step (iter_same K o)).bind fun i _ => ?_
  unfold forX; refine safe_while (I := I) (fun b hb => ?_) n b hb
  refine (safe_next i).bind fun x _ => ?_
  cases x with
  | none => exact Safe.pure hb
  | some x => exact (h b x hb).bind fun b hb => Safe.pure hb
end
theorem drop_nil {p : Nat → Bool} : ∀ {l : T}, l.dropWhile p = [] → ∀ x ∈ l, p x = true
  | [], _ => by simp
  | a :: l, h => by
    rw [List.dropWhile_cons] at h; split at h
    · next ha =>
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact drop_nil h x hx
    · cases h
theorem take_all {p : Nat → Bool} : ∀ {l : T}, ∀ x ∈ l.takeWhile p, p x = true
  | [], _, h => by simp at h
  | a :: l, x, h => by
    rw [List.takeWhile_cons] at h; split at h
    · next ha =>
      rcases List.mem_cons.1 h with rfl | h
      · exact ha
      · exact take_all x h
    · cases h
theorem strip_white {t : T} (h : stripT wsT t = []) : White t := by
  unfold stripT at h
  have h1 : (t.dropWhile (· ∈ wsT)).reverse.dropWhile (· ∈ wsT) = [] := by simpa using h
  have h1 := drop_nil h1
  intro x hx
  by_cases hd : x ∈ t.dropWhile (· ∈ wsT)
  · simpa using h1 x (List.mem_reverse.2 hd)
  · have := List.takeWhile_append_dropWhile (p := (· ∈ wsT)) (l := t)
    rw [← this, List.mem_append] at hx
    have := take_all x (hx.resolve_right hd); simpa using this
section
variable (K : Nat → List Nat) (space : T) (level : Nat)
/-- An indentation of a level from `level` on -/
def IsInd (z : Z) : Prop := ∃ k, level ≤ k ∧ z = .str (indT space k)
/-- The attribute `text` or `tail` -/
def Name2 (n : String) : Prop := n = "text" ∨ n = "tail"
theorem isWhite_run {n : String} (hn : Name2 n) (i : Int) (s : Q Ind) : isWhite (indW K) n (.int i) s = (.ok (decide (stripT wsT (if n = "text" then s.1.text i.toNat else s.1.tail i.toNat) = [])), s) := by
  have ht (t : T) : (!(Z.str t).truth) = decide (t = []) := by cases t <;> simp [Z.truth]
  rcases hn with rfl | rfl <;> exact congrArg (fun b => (Except.ok b, s)) (ht _)
theorem set_kept {n : String} (hn : Name2 n) (i : Int) (v : Z) (hv : IsInd space level v) (s : Q Ind) (h : White (if n = "text" then s.1.text i.toNat else s.1.tail i.toNat)) : Kept space level s.1 ((indW K).setattr n (.int i) v s).2.1 := by
  obtain ⟨k, hk, rfl⟩ := hv
  rcases hn with rfl | rfl
  · refine ⟨fun j => ?_, fun _ => .inl rfl, rfl⟩
    show Var _ _ _ (if j = i.toNat then _ else _); split
    · next e => subst e; exact .inr ⟨h, k, hk, rfl⟩
    · exact .inl rfl
  · refine ⟨fun _ => .inl rfl, fun j => ?_, rfl⟩
    show Var _ _ _ (if j = i.toNat then _ else _); split
    · next e => subst e; exact .inr ⟨h, k, hk, rfl⟩
    · exact .inl rfl
theorem isBlank_run {n : String} (hn : Name2 n) (i : Int) (s : Q Ind) : isBlank (indW K) n (.int i) s = (.ok (decide (stripT wsT (if n = "text" then s.1.text i.toNat else s.1.tail i.toNat) = [])), s) := by
  unfold isBlank
  have h1 : (indW K).attr n (.int i) s = (.ok (.str (if n = "text" then s.1.text i.toNat else s.1.tail i.toNat)), s) := by rcases hn with rfl | rfl <;> rfl
  refine (bind_ok h1).trans ?_
  have hw := isWhite_run K hn i s
  generalize (if n = "text" then s.1.text i.toNat else s.1.tail i.toNat) = t at hw ⊢
  cases t with
  | nil => rfl
  | cons x t => exact (bind_ok (s' := s) (a := true) rfl).trans hw
/-- `if <blank>: elem.<name> = v` for both tests -/
theorem safe_set {n : String} (hn : Name2 n) (o v : Z) (hv : IsInd space level v) (m : M (Q Ind) Z Bool) (hm : m = isWhite (indW K) n o ∨ m = isBlank (indW K) n o) :
    Safe space level (do if (← m) = true then (indW K).setattr n o v) fun _ => True := by
  have hint : (∃ i, o = .int i) ∨ (∀ s, ∃ e, m s = (.error e, s)) := by
    cases o with
    | int i => exact .inl ⟨i, rfl⟩
    | _ => right; intro s; rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> exact ⟨_, rfl⟩
  rcases hint with ⟨i, rfl⟩ | h
  · intro s
    have hr : m s = (.ok (decide (stripT wsT (if n = "text" then s.1.text i.toNat else s.1.tail i.toNat) = [])), s) := by
      rcases hm with rfl | rfl
      · exact isWhite_run K hn i s
      · exact isBlank_run K hn i s
    rw [show ((do if (← m) = true then (indW K).setattr n (.int i) v) : M (Q Ind) Z Unit) s = _ from bind_ok hr]
    refine ⟨?_, fun _ _ => trivial⟩
    by_cases h : stripT wsT (if n = "text" then s.1.text i.toNat else s.1.tail i.toNat) = []
    · rw [decide_eq_true h, ite_eq_left rfl]; exact set_kept K space level hn i v hv s (strip_white h)
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]; exact Kept.refl _
  · intro s; obtain ⟨e, he⟩ := h s
    rw [bind_run, he]; exact ⟨Kept.refl _, fun _ h => by cases h⟩
/-- The same with what comes after it -/
theorem safe_set_then {α : Type} {P : α → Prop} {n : String} (hn : Name2 n) (o v : Z) (hv : IsInd space level v) (m : M (Q Ind) Z Bool) (hm : m = isWhite (indW K) n o ∨ m = isBlank (indW K) n o)
    {f : Unit → M (Q Ind) Z α} (hf : Safe space level (f ()) P) : Safe space level (m >>= fun b => if b = true then (indW K).setattr n o v >>= f else f ()) P := by
  have h := (safe_set K space level hn o v hv m hm).bind (f := f) fun _ _ => hf
  have e : (m >>= fun b => if b = true then (indW K).setattr n o v >>= f else f ()) = ((do if (← m) = true then (indW K).setattr n o v) >>= f) := by
    funext s; simp only [bind_run]; rcases m s with ⟨x | b, s'⟩
    · rfl
    · dsimp only; cases b <;> rfl
  rw [e]; exact h
/-- The list of indentations: the item `j` is that of the level `level + j`. -/
def Inds (l : List Z) : Prop := ∀ j x, l[j]? = some x → x = Z.str (indT space (level + j))
theorem Inds.is {l : List Z} (h : Inds space level l) {j : Nat} (hj : j < l.length) : IsInd space level (l.getD j .none) := by
  refine ⟨level + j, by omega, ?_⟩; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact h j _ (List.getElem?_eq_getElem hj)
theorem indT_succ (k : Nat) : indT space k ++ space = indT space (k + 1) := by unfold indT; rw [List.replicate_succ']; simp
theorem children_safe (n : Nat) : ∀ (d : Nat) (elem : Z) (lev : Nat) (ind : List Z), Inds space level ind → lev < ind.length →
    Safe space level (indentChildren (indW K) n (.str space) d elem lev ind) fun l => Inds space level l ∧ ind.length ≤ l.length := by
  intro d; induction d with
  | zero => intro _ _ _ _ _; exact Safe.raise
  | succ d ih =>
    intro elem lev ind hi hl
    unfold indentChildren
    have hnext : Safe space level (nextIndent (indW K) (.str space) lev ind) fun r => IsInd space level r.1 ∧ Inds space level r.2 ∧ ind.length ≤ r.2.length ∧ lev + 1 < r.2.length := by
      unfold nextIndent
      split
      · next x h => exact Safe.pure ⟨⟨level + (lev + 1), by omega, hi _ _ h⟩, hi, Nat.le_refl _, by rw [List.getElem?_eq_some_iff] at h; exact h.1⟩
      · next h =>
        have hlen : ind.length = lev + 1 := by have := List.getElem?_eq_none_iff.1 h; omega
        have hg : ind.getD lev .none = .str (indT space (level + lev)) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact hi lev _ (List.getElem?_eq_getElem hl)
        have ha : add (indW K) (ind.getD lev (indW K).none) (.str space) = pure (.str (indT space (level + lev + 1))) := by
          rw [show (indW K).none = Z.none from rfl, hg, ← indT_succ]; rfl
        rw [ha]
        refine (Safe.pure (P := fun x => x = .str (indT space (level + lev + 1))) rfl).bind fun x hx => Safe.pure ⟨⟨_, by omega, hx⟩, ?_, by simp, by simp; omega⟩
        intro j y hy
        rw [List.getElem?_append] at hy; split at hy
        · exact hi j y hy
        · next hj =>
          have : j = ind.length := by
            rcases Nat.lt_or_ge (j - ind.length) 1 with h | h
            · omega
            · rw [List.getElem?_eq_none (by simpa using h)] at hy; cases hy
          subst this; simp at hy; rw [← hy, hx, hlen]; rfl
    refine hnext.bind fun ⟨ci, ind'⟩ ⟨h1, h2, h3, h6⟩ => ?_
    dsimp only
    refine safe_set_then K space level (.inl rfl) elem ci h1 _ (.inr rfl) ?_
    refine (safe_over K (I := fun b : Option Z × List Z => Inds space level b.2 ∧ ind'.length ≤ b.2.length) ⟨h2, Nat.le_refl _⟩ ?_).bind ?_
    · rintro ⟨_, l⟩ child ⟨h4, h5⟩
      dsimp only at h4 h5 ⊢
      have hnum : Safe space level ((indW K).num "len(_)" [child]) fun _ => True := Safe.step fun s => by cases child <;> rfl
      have hend (l : List Z) (h4 : Inds space level l) (h5 : ind'.length ≤ l.length) := safe_set_then K space level (P := fun b : Option Z × List Z => Inds space level b.2 ∧ ind'.length ≤ b.2.length) (.inr rfl) child ci h1 _ (.inr rfl) (f := fun _ => pure (some child, l)) (Safe.pure ⟨h4, h5⟩)
      refine hnum.bind fun c _ => Safe.ite (fun _ => ?_) fun _ => hend l h4 h5
      exact (ih child (lev + 1) l h4 (by dsimp only at h6; omega)).bind fun l' h' => hend l' h'.1 (Nat.le_trans h5 h'.2)
    · rintro ⟨c, l⟩ ⟨h4, h5⟩
      unfold lastTail
      cases c with
      | none => exact Safe.raise
      | some c =>
        dsimp only at h3 h4 h5 ⊢
        exact safe_set_then K space level (.inr rfl) c (l.getD lev .none) (h4.is space level (by omega)) _ (.inl rfl) (f := fun _ => pure l) (Safe.pure ⟨h4, by omega⟩)
end
/-- For any elements, each with any list of children (one may be a child in several places, or below itself), any texts, any `space`, any `level` or none, and however the call ends: `indent` sets no attribute but `text` and `tail`; each text and tail is as it was, or it was None, empty or only space, tab, CR and LF before and is now a line end and `space` some number of times, at least `level`. -/
def IndentLaw : Prop := ∀ (K : Nat → List Nat) (n i : Nat) (space : Option T) (level : Option Int) (s : Q Ind),
  Kept (space.getD (cs "  ")) (level.getD 0).toNat s.1 (indent (indW K) n (.int i, space.map .str, level.map .int) s).2.1
theorem indentLaw_proven : IndentLaw := by
  intro K n i space level s
  have h : Safe (space.getD (cs "  ")) (level.getD 0).toNat (indent (indW K) n (.int i, space.map .str, level.map .int)) fun _ => True := by
    unfold indent; dsimp only
    have h1 : (level.map Z.int).getD ((indW K).int 0) = .int (level.getD 0) := by cases level <;> rfl
    have h2 : (space.map Z.str).getD ((indW K).s "  ") = .str (space.getD (cs "  ")) := by cases space <;> rfl
    rw [h1, h2]
    generalize level.getD 0 = l; generalize space.getD (cs "  ") = sp
    refine (Safe.pure (P := fun b => b = false) rfl).bind fun b hb => ?_
    subst hb; rw [ite_eq_right Bool.false_ne_true]
    refine (Safe.pure (P := fun t => t = Z.int i) rfl).bind fun t ht => ?_
    subst ht
    refine (Safe.pure (P := fun b => b = decide (l < 0)) rfl).bind fun b hb => ?_
    refine Safe.ite (fun _ => ?_) fun hl => ?_
    · exact (Safe.step fun _ => rfl).bind fun _ _ => Safe.raise
    refine (Safe.step fun _ => rfl).bind fun _ _ => Safe.ite (fun _ => Safe.pure trivial) fun _ => ?_
    have h0 : ¬l < 0 := by intro h; exact hl (by rw [hb]; exact decide_eq_true h)
    refine (Safe.pure (P := fun x => x = Z.str (List.replicate l.toNat sp).flatten) rfl).bind fun x hx => ?_
    subst hx
    refine (Safe.pure (P := fun x => x = Z.str (indT sp l.toNat)) rfl).bind fun x hx => ?_
    refine (children_safe K sp l.toNat n n (.int i) 0 [x] ?_ (by simp)).bind fun _ _ => Safe.pure trivial
    intro j y hy
    cases j with
    | zero => simp at hy; rw [← hy, hx]; rfl
    | succ j => simp at hy
  exact (h s).1
end PyLean.TextLibs.Et
