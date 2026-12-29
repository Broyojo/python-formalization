import PyLean.TextLibs.Pdb.Exec
import PyLean.TextLibs.Pdb.MadeLaw

/-! The laws of Pdb/Exec.lean: what a line that is no command does -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Loops -/
/-- A loop with a variable, turn by turn: P says what a turn from x gives. The last variable and the result come out. -/
inductive Turns {σ α : Type} (P : σ → World → S → R (σ ⊕ α) → Prop) (w : World) : σ → S → σ → R α → Prop
  | stop {x s a s1} : P x w s (.ok (.inr a), s1) → Turns P w x s x (.ok a, s1)
  | fail {x s e s1} : P x w s (.error e, s1) → Turns P w x s x (.error e, s1)
  | next {x s x1 s1 z r} : P x w s (.ok (.inl x1), s1) → Turns P w x1 s1 z r → Turns P w x s z r
/-- f has a bound n for the turns: what A allows is what f gives for each bound that is large enough, and what f gives is allowed by A. -/
def Fin {β : Type} (f : Nat → Option β) (A : β → Prop) : Prop := (∀ y, A y → ∃ n, ∀ m, n ≤ m → f m = some y) ∧ ∀ n y, f n = some y → A y
theorem fin_one {β : Type} {f : Nat → Option β} {A : β → Prop} (h : Fin f A) {y z : β} (a : A y) (b : A z) : y = z := by
  obtain ⟨n, hn⟩ := h.1 y a; obtain ⟨m, hm⟩ := h.1 z b
  exact Option.some.inj ((hn (n + m) (by omega)).symm.trans (hm (n + m) (by omega)))
theorem fin_const {β : Type} {A : β → Prop} {r : β} (h : ∀ y, A y ↔ y = r) : Fin (fun _ => some r) A :=
  ⟨fun y a => ⟨0, fun _ _ => by rw [(h y).1 a]⟩, fun _ y e => (h y).2 (Option.some.inj e).symm⟩
theorem fin_then {α β : Type} {r : R α} {k : Nat → α → S → Option (R β)} {K : R β → α → S → Prop} (h : ∀ a s, Fin (fun n => k n a s) (fun y => K y a s)) : Fin (fun n => ThenO r (k n)) (fun y => On r y (K y)) := by
  rcases r with ⟨e | a, s⟩
  · exact fin_const fun y => ⟨fun l => l.1 e s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
  · exact ⟨fun y l => (h a s).1 y (l.2 a s rfl), fun n y e => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (h a s).2 n y e⟩⟩
theorem fin_step {α β : Type} {P : R α → Prop} {r : R α} {k : Nat → α → S → Option (R β)} {K : R β → α → S → Prop} (h1 : ∀ x, P x ↔ x = r) (h : ∀ a s, Fin (fun n => k n a s) (fun y => K y a s)) :
    Fin (fun n => ThenO r (k n)) (fun y => Step P y (K y)) := by
  have := fin_then (r := r) h
  exact ⟨fun y l => this.1 y (l r ((h1 r).2 rfl)), fun n y e x hx => by rw [(h1 x).1 hx]; exact this.2 n y e⟩
theorem fin_else {α β : Type} {r : R α} {c} {g : X → S → R β} {k : Nat → α → S → Option (R β)} {H : R β → X → S → Prop} {K : R β → α → S → Prop} (h1 : ∀ y e s, H y e s ↔ y = g e s) (h : ∀ a s, Fin (fun n => k n a s) (fun y => K y a s)) :
    Fin (fun n => ElseO r c g (k n)) (fun y => Or r c y (H y) (K y)) := by
  rcases r with ⟨e | a, s⟩
  · refine fin_const fun y => ?_
    have k := @or_iff α β (.error e, s) c y (H y) (fun _ _ => y = (.error e, s)) g (fun _ _ => (.error e, s)) (h1 y) fun _ _ => Iff.rfl
    exact ⟨fun l => k.1 ⟨l.1, fun _ _ q => by cases q⟩, fun l => ⟨(k.2 l).1, fun _ _ q => by cases q⟩⟩
  · exact ⟨fun y l => (h a s).1 y (l.2 a s rfl), fun n y e => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (h a s).2 n y e⟩⟩
theorem fin_if {β : Type} {c : Prop} [Decidable c] {f g : Nat → Option β} {A B : β → Prop} (h1 : Fin f A) (h2 : Fin g B) : Fin (fun n => if c then f n else g n) (fun y => (c → A y) ∧ (¬c → B y)) := by
  by_cases h : c
  · simp only [if_pos h]; exact ⟨fun y l => h1.1 y (l.1 h), fun n y e => ⟨fun _ => h1.2 n y e, fun k => absurd h k⟩⟩
  · simp only [if_neg h]; exact ⟨fun y l => h2.1 y (l.2 h), fun n y e => ⟨fun k => absurd k h, fun _ => h2.2 n y e⟩⟩
theorem iter_fin {σ α : Type} {t : σ → M (σ ⊕ α)} {P : σ → World → S → R (σ ⊕ α) → Prop} (h : ∀ x w s r, P x w s r ↔ r = t x w s) (w x s) :
    Fin (fun n => iter t n x w s) (fun q => Turns P w x s q.1 q.2) := by
  constructor
  · rintro ⟨z, r⟩ l
    simp only at l
    induction l with
    | stop a => refine ⟨1, fun m hm => ?_⟩; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; simp only [iter, ← (h _ _ _ _).1 a]
    | fail a => refine ⟨1, fun m hm => ?_⟩; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; simp only [iter, ← (h _ _ _ _).1 a]
    | next a _ ih =>
      obtain ⟨n, ih⟩ := ih
      refine ⟨n + 1, fun m hm => ?_⟩; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [iter, ← (h _ _ _ _).1 a]; exact ih m (by omega)
  · intro n
    induction n generalizing x s with
    | zero => intro y e; cases e
    | succ n ih =>
      rintro ⟨z, r⟩ e
      simp only [iter] at e
      rcases ht : t x w s with ⟨e1 | x1 | a, s1⟩
      · rw [ht] at e; cases e; exact .fail ((h _ _ _ _).2 ht.symm)
      · rw [ht] at e; exact .next ((h _ _ _ _).2 ht.symm) (ih x1 s1 _ e)
      · rw [ht] at e; cases e; exact .stop ((h _ _ _ _).2 ht.symm)
/-- What comes behind a loop -/
theorem fin_loop {σ α β : Type} {t : σ → M (σ ⊕ α)} {P : σ → World → S → R (σ ⊕ α) → Prop} {w x s} {k : σ → R α → R β} {K : R β → σ → R α → Prop} (h : ∀ x w s r, P x w s r ↔ r = t x w s) (h1 : ∀ y z r, K y z r ↔ y = k z r) :
    Fin (fun n => (iter t n x w s).map fun q => k q.1 q.2) (fun y => ∃ z r, Turns P w x s z r ∧ K y z r) := by
  have l := iter_fin h w x s
  constructor
  · rintro y ⟨z, r, a, b⟩
    obtain ⟨n, hn⟩ := l.1 (z, r) a
    exact ⟨n, fun m hm => by simp only [hn m hm, Option.map_some, ← (h1 _ _ _).1 b]⟩
  · intro n y e
    simp only [Option.map_eq_some_iff] at e
    obtain ⟨⟨z, r⟩, a, b⟩ := e
    exact ⟨z, r, l.2 n _ a, (h1 _ _ _).2 b.symm⟩

/-! ### A with statement over a manager of the outside; attributes that are given back -/
/-- The exit is told the class of the exception, None without one, and what it raises replaces the result. -/
def Left {α : Type} (name : String) (w : World) (r : R α) (y : R α) : Prop :=
  (∀ a s, r = (.ok a, s) → On (w.call ⟨cs "exit " ++ cs name, [.none], []⟩ s) y fun _ s1 => y = (.ok a, s1)) ∧
  ∀ e s, r = (.error e, s) → On (w.call ⟨cs "exit " ++ cs name, [.str (e.mro.headD [])], []⟩ s) y fun _ s1 => y = (.error e, s1)
theorem left_iff {α : Type} {name w} {r y : R α} : Left name w r y ↔ y = leaving name w r := by
  rcases r with ⟨e | a, s⟩
  · exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l.2 e s rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (on_iff fun _ _ => Iff.rfl).2 l⟩⟩
  · exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l.1 a s rfl), fun l => ⟨fun _ _ q => (by cases q; exact (on_iff fun _ _ => Iff.rfl).2 l), fun _ _ q => by cases q⟩⟩
/-- `with name(args): m` -/
def Within {α : Type} (name : String) (args : List V) (P : S → R α → Prop) (w : World) (s : S) (y : R α) : Prop := On (w.call ⟨cs "enter " ++ cs name, args, []⟩ s) y fun _ s => ∀ r, P s r → Left name w r y
theorem within_iff {α : Type} {name args} {P : S → R α → Prop} {m : M α} {w s y} (h : ∀ s r, P s r ↔ r = m w s) : Within name args P w s y ↔ y = withM name args m w s := by
  unfold withM; rw [bind_run]
  exact on_iff fun _ s => ⟨fun l => left_iff.1 (l _ ((h _ _).2 rfl)), fun l r hr => by rw [(h _ _).1 hr]; exact left_iff.2 l⟩
theorem fin_puts {α : Type} {P : R α → Prop} {m : M α} {w s} {l} {y : R α} (h : ∀ x, P x ↔ x = m w s) : (∀ r s1, P (r, s1) → y = (r, s1.put l)) ↔ y = finally_ m (puts l) w s := by
  unfold finally_; rcases hm : m w s with ⟨r, s1⟩; rw [hm] at h
  exact ⟨fun k => k r s1 ((h _).2 rfl), fun k _ _ q => by have := (h _).1 q; cases this; exact k⟩

/-! ### Names -/
/-- What `{**a, **b}` is: the names of a in their order, then those of b that a has not; the values of b go before those of a. -/
def MergeLaw (p : Names → Names → Names) : Prop := ∀ a b, (names a).Nodup → (names b).Nodup → names (p a b) = names a ++ (names b).filter (fun n => n ∉ names a) ∧ ∀ n, (p a b).lookup n = (b.lookup n).or (a.lookup n)
theorem names_upd (l n v) : names (upd l n v) = if n ∈ names l then names l else names l ++ [n] := by
  unfold upd names
  by_cases h : n ∈ l.map (·.1)
  · rw [if_pos h, if_pos h, List.map_map]; refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp]; split
    · rename_i q; exact q.symm
    · rfl
  · rw [if_neg h, if_neg h]; simp
theorem lookup_none {l : Names} {n} (h : n ∉ names l) : l.lookup n = none := List.lookup_eq_none_iff.2 fun p hp => by
  simp only [bne_iff_ne, ne_eq]; intro q; exact h (by rw [q]; exact List.mem_map_of_mem hp)
theorem lookup_upd (l : Names) (n v m) : (upd l n v).lookup m = if m = n then some v else l.lookup m := by
  unfold upd
  by_cases h : n ∈ l.map (·.1)
  · rw [if_pos h]
    induction l with
    | nil => simp at h
    | cons x l ih =>
      rw [List.map_cons, List.lookup_cons, List.lookup_cons]
      by_cases q : x.1 = n
      · simp only [if_pos q]
        by_cases e : m = n
        · simp [e]
        · have e1 : (m == n) = false := by simpa using e
          have e2 : (m == x.1) = false := by rw [q]; exact e1
          rw [e1, e2, if_neg e]; simp only
          by_cases hl : n ∈ l.map (·.1)
          · rw [ih hl, if_neg e]
          · congr 1; conv => rhs; rw [← List.map_id l]
            exact List.map_congr_left fun y hy => if_neg fun q => hl (by rw [← q]; exact List.mem_map_of_mem hy)
      · simp only [if_neg q]
        have hl : n ∈ l.map (·.1) := by rw [List.map_cons] at h; rcases List.mem_cons.1 h with k | k; exact absurd k.symm q; exact k
        rw [ih hl]
        by_cases e : m = n
        · have : (m == x.1) = false := by rw [e]; simpa using fun k => q k.symm
          rw [this, if_pos e]
        · rw [if_neg e, if_neg e]
  · rw [if_neg h, List.lookup_append]
    by_cases e : m = n
    · rw [if_pos e, e, lookup_none h]; simp
    · rw [if_neg e]; have : (m == n) = false := by simpa using e
      simp [List.lookup, this]
theorem merge_proven : MergeLaw merged := by
  intro a b ha hb
  unfold merged
  induction b generalizing a with
  | nil => simp [names]
  | cons x b ih =>
    have hb : x.1 ∉ names b ∧ (names b).Nodup := by simpa [names] using hb
    have hn : (names (upd a x.1 x.2)).Nodup := by
      rw [names_upd]; split
      · exact ha
      · rename_i q; exact List.nodup_append.2 ⟨ha, by simp, fun u hu v hv => by simp at hv; subst hv; intro k; subst k; exact q hu⟩
    obtain ⟨h1, h2⟩ := ih (upd a x.1 x.2) hn hb.2
    rw [List.foldl_cons]
    refine ⟨?_, fun n => ?_⟩
    · rw [h1, names_upd]
      have ex : names (x :: b) = x.1 :: names b := rfl
      rw [ex]
      by_cases q : x.1 ∈ names a
      · rw [if_pos q, List.filter_cons, if_neg (by simpa using q)]
      · rw [if_neg q, List.filter_cons, if_pos (by simpa using q), List.append_assoc, List.singleton_append]; congr 2
        refine List.filter_congr fun y hy => ?_
        have : y ≠ x.1 := fun k => hb.1 (k ▸ hy)
        simp [this]
    · rw [h2, lookup_upd, List.lookup_cons]
      by_cases e : n = x.1
      · rw [if_pos e, e, lookup_none hb.1]; simp
      · have : (n == x.1) = false := by simpa using e
        rw [if_neg e, this]

/-! ### _enable_multiline_input -/
/-- The start of a line that follows another one: nothing when there is none before it and when that is blank. Else this is made of a blank start, a rest that begins with no blank and does not end in CR or LF, and CRs and LFs: there are as many blanks as in the start, and 4 more when the rest ends in a colon. -/
def IndentAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "readline.get_current_history_length" [] s) y fun i s => On (w.ask "readline.get_history_item" [i] s) y fun l s =>
  (l.truth = true → IsText l s y fun t => (isspace t = true → y = (.ok .none, s)) ∧ (¬isspace t = true → ∀ start a r ends, t = start ++ a :: r ++ ends →
    (∀ c ∈ start, UnicodeObj.isSpace c = true) → UnicodeObj.isSpace a = false → (∀ c ∈ ends, c = 13 ∨ c = 10) → (∀ c, (a :: r).getLast? = some c → c ≠ 13 ∧ c ≠ 10) → ∀ n, ((a :: r).getLast? = some 58 → n = start.length + 4) → ((a :: r).getLast? ≠ some 58 → n = start.length) →
    On (w.ask "readline.insert_text" [.str (List.replicate n 32)] s) y fun _ s => y = (.ok .none, s))) ∧
  (¬l.truth = true → y = (.ok .none, s))
theorem isText_iff2 {β : Type} {v} {s : S} {y : R β} {K} {k : T → S → R β} {w} (h : ∀ t, v = .str t → (K t ↔ y = k t s)) : IsText v s y K ↔ y = Then (text v w s) k := by
  by_cases e : ∃ t, v = .str t
  · obtain ⟨t, rfl⟩ := e
    exact ⟨fun l => (h t rfl).1 (l.1 t rfl), fun l => ⟨fun _ q => (by cases q; exact (h t rfl).2 l), fun q => absurd rfl (q t)⟩⟩
  · have e1 : ∀ t, v ≠ .str t := fun t q => e ⟨t, q⟩
    have : text v w s = (.error badShape, s) := by cases v <;> first | rfl | exact absurd rfl (e1 _)
    rw [this]; exact ⟨fun l => l.2 e1, fun l => ⟨fun t q => absurd q (e1 t), fun _ => l⟩⟩
def noTail (t : T) : T := (t.reverse.dropWhile fun c => c = 13 ∨ c = 10).reverse
theorem noTail_of {x ends : T} (h : ∀ c ∈ ends, c = 13 ∨ c = 10) (k : ∀ c, x.getLast? = some c → c ≠ 13 ∧ c ≠ 10) : noTail (x ++ ends) = x := by
  unfold noTail
  rw [List.reverse_append, List.dropWhile_append_of_pos (by intro c hc; simpa using h c (List.mem_reverse.1 hc))]
  have : x.reverse.dropWhile (fun c => decide (c = 13 ∨ c = 10)) = x.reverse := by
    cases hx : x.reverse with
    | nil => rfl
    | cons c r =>
      have hc : x.getLast? = some c := by rw [← List.head?_reverse, hx]; rfl
      have := k c hc
      rw [List.dropWhile_cons, if_neg (by simpa using this)]
  rw [this, List.reverse_reverse]
theorem lstrip_of {start : T} {a r} (h : ∀ c ∈ start, UnicodeObj.isSpace c = true) (k : UnicodeObj.isSpace a = false) : lstrip (start ++ a :: r) = a :: r := by
  unfold lstrip; rw [List.dropWhile_append_of_pos h, List.dropWhile_cons, if_neg (by simp [k])]
theorem tail_is (t : T) : ∃ ends, t = noTail t ++ ends ∧ (∀ c ∈ ends, c = 13 ∨ c = 10) ∧ ∀ c, (noTail t).getLast? = some c → c ≠ 13 ∧ c ≠ 10 := by
  refine ⟨(t.reverse.takeWhile fun c => c = 13 ∨ c = 10).reverse, ?_, fun c hc => ?_, fun c hc => ?_⟩
  · unfold noTail; rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · have := List.all_eq_true.1 (List.all_takeWhile (p := fun c => decide (c = 13 ∨ c = 10)) (l := t.reverse)) c (List.mem_reverse.1 hc); simpa using this
  · unfold noTail at hc; rw [List.getLast?_reverse] at hc
    have := List.head?_dropWhile_not (fun c => decide (c = 13 ∨ c = 10)) t.reverse
    rw [hc] at this; simpa using this
theorem lead_is {t : T} (h : ∃ c ∈ t, UnicodeObj.isSpace c = false) : ∃ start a r, t = start ++ a :: r ∧ (∀ c ∈ start, UnicodeObj.isSpace c = true) ∧ UnicodeObj.isSpace a = false := by
  induction t with
  | nil => obtain ⟨c, hc, _⟩ := h; cases hc
  | cons x t ih =>
    cases hx : UnicodeObj.isSpace x with
    | false => exact ⟨[], x, t, rfl, (fun c q => absurd q List.not_mem_nil), hx⟩
    | true =>
      obtain ⟨c, hc, k⟩ := h
      obtain ⟨start, a, r, e, h1, h2⟩ := ih (by rcases List.mem_cons.1 hc with q | q; rw [q, hx] at k; cases k; exact ⟨c, q, k⟩)
      exact ⟨x :: start, a, r, by rw [e]; rfl, fun c q => by rcases List.mem_cons.1 q with q | q; rw [q]; exact hx; exact h1 c q, h2⟩
theorem indent_iff {w s y} : IndentAt w s y ↔ y = autoIndent w s := by
  unfold autoIndent
  simp only [bind_run, ask_run, ite_run, pure_run]
  refine on_iff fun _ s => on_iff fun l s => if_iff2 (fun hl => isText_iff2 fun t ht => if_iff2 (fun _ => Iff.rfl) fun hs => ?_) fun _ => Iff.rfl
  subst ht
  show _ ↔ y = Then (w.ask "readline.insert_text" [.str (List.replicate (if (noTail t).getLast? = some 58 then (noTail t).length - (lstrip (noTail t)).length + 4 else (noTail t).length - (lstrip (noTail t)).length) 32)] s) fun _ s => (.ok .none, s)
  have one : ∀ start a r ends, t = start ++ a :: r ++ ends → (∀ c ∈ start, UnicodeObj.isSpace c = true) → UnicodeObj.isSpace a = false → (∀ c ∈ ends, c = 13 ∨ c = 10) → (∀ c, (a :: r).getLast? = some c → c ≠ 13 ∧ c ≠ 10) →
      ∀ n, ((a :: r).getLast? = some 58 → n = start.length + 4) → ((a :: r).getLast? ≠ some 58 → n = start.length) → n = if (noTail t).getLast? = some 58 then (noTail t).length - (lstrip (noTail t)).length + 4 else (noTail t).length - (lstrip (noTail t)).length := by
    intro start a r ends e h1 h2 h3 h4 n h5 h6
    have hg : (start ++ a :: r).getLast? = (a :: r).getLast? := by rw [List.getLast?_append]; cases h : (a :: r).getLast? with | none => simp at h | some c => rfl
    have e1 : noTail t = start ++ a :: r := by rw [e]; exact noTail_of h3 (by rw [hg]; exact h4)
    rw [e1, lstrip_of h1 h2, hg, List.length_append, Nat.add_sub_cancel]
    by_cases q : (a :: r).getLast? = some 58
    · rw [if_pos q]; exact h5 q
    · rw [if_neg q]; exact h6 q
  constructor
  · intro h
    obtain ⟨ends, e, h3, h4⟩ := tail_is t
    have hn : t ≠ [] := by intro q; subst q; simp [V.truth] at hl
    have hc : ∃ c ∈ t, UnicodeObj.isSpace c = false := by
      apply Classical.byContradiction; intro q
      refine hs ?_
      unfold isspace; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hn, not_false_eq_true, true_and, List.all_eq_true]
      intro c hc; cases k : UnicodeObj.isSpace c with | true => rfl | false => exact absurd ⟨c, hc, k⟩ q
    have hc' : ∃ c ∈ noTail t, UnicodeObj.isSpace c = false := by
      obtain ⟨c, hc, k⟩ := hc
      rw [e] at hc; rcases List.mem_append.1 hc with q | q
      · exact ⟨c, q, k⟩
      · rcases h3 c q with q | q <;> (subst q; exact absurd k (by decide))
    obtain ⟨start, a, r, e2, h1, h2⟩ := lead_is hc'
    have hg : (start ++ a :: r).getLast? = (a :: r).getLast? := by rw [List.getLast?_append]; cases h : (a :: r).getLast? with | none => simp at h | some c => rfl
    have h4' : ∀ c, (a :: r).getLast? = some c → c ≠ 13 ∧ c ≠ 10 := by rw [← hg, ← e2]; exact h4
    have e' : t = start ++ a :: r ++ ends := by rw [← e2]; exact e
    have := h start a r ends e' h1 h2 h3 h4' (if (a :: r).getLast? = some 58 then start.length + 4 else start.length) (fun q => if_pos q) (fun q => if_neg q)
    rw [← one start a r ends e' h1 h2 h3 h4' _ (fun q => if_pos q) (fun q => if_neg q)]
    exact (on_iff fun _ _ => Iff.rfl).1 this
  · intro h start a r ends e h1 h2 h3 h4 n h5 h6
    rw [one start a r ends e h1 h2 h3 h4 n h5 h6]
    exact (on_iff fun _ _ => Iff.rfl).2 h
/-- The with statement: without readline (an ImportError) the body as it is. Else completenames is complete_multiline_names and the start-up hook is input_auto_indent while the body runs; behind it, whatever happened, the hook is taken away, then completenames is what it was; when the first of these raises, that comes out, and completenames stays. -/
def MultiAt (body : M V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "import readline" [] s) ["ImportError"] y (fun _ s => y = body w s) fun _ s => Get s "self.completenames" "Pdb" y fun old =>
  ∀ r s2, Step (fun x => x = w.ask "readline.set_startup_hook" [.meth (cs "input_auto_indent")] (s.put [(cs "self.completenames", .meth (cs "complete_multiline_names"))])) (r, s2) (fun _ s => (r, s2) = body w s) →
    On (w.ask "readline.set_startup_hook" [] s2) y fun _ s => y = (r, s.put [(cs "self.completenames", old)])
theorem multi_iff {body w s y} : MultiAt body w s y ↔ y = multilineInput body w s := by
  have e : multilineInput body w s = Else (w.ask "import readline" [] s) ["ImportError"] (fun _ s => body w s) fun _ s => Then (getA (cs "self.completenames") "Pdb" w s) fun old s =>
      match Then (w.ask "readline.set_startup_hook" [.meth (cs "input_auto_indent")] (s.put [(cs "self.completenames", .meth (cs "complete_multiline_names"))])) fun _ s => body w s with
      | (r, s2) => Then (w.ask "readline.set_startup_hook" [] s2) fun _ s => (r, s.put [(cs "self.completenames", old)]) := by
    unfold multilineInput
    rw [bind_run, try_run]
    simp only [bind_run, ask_run]
    rcases w.ask "import readline" [] s with ⟨e | a, s1⟩
    · simp only [then_error, Else]; split
      · simp only [pure_run, then_ok, ite_run, if_true]
      · rfl
    · simp only [then_ok, pure_run, Else, ite_run, bind_run, finally_, set_run, ask_run, then_then]; rfl
  rw [e]
  refine or_iff (fun _ _ => Iff.rfl) fun _ s => get_iff fun old => ?_
  have k : ∀ x : R V, Step (fun x => x = w.ask "readline.set_startup_hook" [.meth (cs "input_auto_indent")] (s.put [(cs "self.completenames", .meth (cs "complete_multiline_names"))])) x (fun _ s => x = body w s) ↔
      x = Then (w.ask "readline.set_startup_hook" [.meth (cs "input_auto_indent")] (s.put [(cs "self.completenames", .meth (cs "complete_multiline_names"))])) fun _ s => body w s := fun x => step_iff (fun _ => Iff.rfl) fun _ _ => Iff.rfl
  rcases hm : Then (w.ask "readline.set_startup_hook" [.meth (cs "input_auto_indent")] (s.put [(cs "self.completenames", .meth (cs "complete_multiline_names"))])) (fun _ s => body w s) with ⟨r, s2⟩
  exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l r s2 ((k _).2 hm.symm)), fun l r' s' q => by have := ((k _).1 q).trans hm; cases this; exact (on_iff fun _ _ => Iff.rfl).2 l⟩
end PyLean.TextLibs.Pdb.Out
