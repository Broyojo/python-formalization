import PyLean.TextLibs.Mb.KeepBad

/-! What `Babyl` finds in real bytes: the messages of a file and their labels, the bytes of a message, and that bytes that were added are given back as they were. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Mb.Law

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)

/-! ### Line ends there and back -/

theorem unl_nl {ls : B} (hs : Sep ls) (b : B) : unl ls (nl ls b) = b := by
  have g : ∀ (b : B) (n : Nat), (nl ls b).length ≤ n → replB ls [10] n (nl ls b) = b := by
    intro b; induction b with
    | nil => intro n _; cases n <;> rfl
    | cons c r ih =>
      intro n hn
      by_cases hc : c = 10
      · subst hc
        have e : nl ls (10 :: r) = ls ++ nl ls r := rfl
        rw [e] at hn ⊢
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := List.length_pos_iff.2 hs.ne; simp at hn; omega⟩
        rcases hs with h | h <;> subst h <;> simp only [List.cons_append, List.nil_append, replB] <;> simp at hn <;> simp [ih m (by omega)]
      · have e : nl ls (c :: r) = c :: nl ls r := by show (if c = 10 then ls else [c]) ++ nl ls r = _; rw [ite_eq_right hc]; rfl
        rw [e] at hn ⊢
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
        have np : ls.isPrefixOf (c :: nl ls r) = false := by
          rcases hs with h | h <;> subst h
          · simp [List.isPrefixOf, Ne.symm hc]
          · have : (nl [13, 10] r).head? ≠ some 10 := by
              cases r with
              | nil => simp [nl]
              | cons d r => simp only [nl, List.flatMap_cons]; split; simp; simp; assumption
            cases h : nl [13, 10] r with
            | nil => simp [List.isPrefixOf]
            | cons d t => rw [h] at this; simp at this; simp [List.isPrefixOf, Ne.symm this]
        rw [replB, ite_eq_right (by rw [np]; decide), ih m (by simp at hn; omega)]
  exact g b _ (Nat.le_refl _)
/-- A text of whole lines -/
def Whole (b : B) : Prop := b = [] ∨ ∃ x, b = x ++ [10]
theorem Whole.app {b : B} (h : Whole b) (x : B) : lines (b ++ x) = lines b ++ lines x := by
  rcases h with h | ⟨a, h⟩ <;> subst h
  · rfl
  · rw [List.append_assoc, List.singleton_append, lines_app]
theorem whole_sep {ls : B} (hs : Sep ls) (b : B) : Whole (b ++ ls) := by obtain ⟨a, e, _⟩ := hs.split; exact .inr ⟨b ++ a, by rw [e]; simp⟩

/-! ### The scan -/

/-- `Babyl._generate_toc` on lines; `q` is the place before the next one. -/
def scanB (ls : B) : List B → Nat → List Int → List Int → List (List Item) → List Int × List Int × List (List Item)
  | [], q, a, b, g => (a, b ++ [(q : Int) - ls.length], g)
  | l :: r, q, a, b, g =>
    let b' := if b.length < a.length then b ++ [(q : Int) - ls.length] else b
    if l = 31 :: 12 :: ls then match r with
      | [] => (a ++ [((q + l.length : Nat) : Int)], b' ++ [((q + l.length : Nat) : Int) - ls.length], g ++ [labelsOf []])
      | x :: r => scanB ls r (q + l.length + x.length) (a ++ [((q + l.length : Nat) : Int)]) b' (g ++ [labelsOf x])
    else if l = [31] ∨ l = 31 :: ls then scanB ls r (q + l.length) a b' g else scanB ls r (q + l.length) a b g
/-- Behind each line ^_^L there are a line of labels and one more line, which is no mark. -/
def Fine (ls : B) : List B → Prop
  | [] => True
  | l :: r => (l = 31 :: 12 :: ls → ∃ x m r', r = x :: m :: r' ∧ m ≠ 31 :: 12 :: ls ∧ m ≠ [31] ∧ m ≠ 31 :: ls) ∧ Fine ls r
section
variable {E : Env} {X : BoxW Mem Nat Nat} {i : Nat} {p : T}
/-- The loop keeps `next_pos` as the end of the last line that it read itself, so the place after a line of labels is one line behind until the next line. That is the place of the stop only if a message has no line but its labels, which the hypothesis `n0` leaves out. -/
theorem bab_scan {d : B} : ∀ {n : Nat} {L : List B} {u : Mem} {q : Nat} {a b : List Int} {g : List (List Item)}, lines (d.drop (u.pos i)) = L → L.length < n → u.files i = d → u.pos i ≤ d.length →
    (q = u.pos i ∨ (∃ l r, L = l :: r ∧ l ≠ 31 :: 12 :: E.ls ∧ l ≠ [31] ∧ l ≠ 31 :: E.ls)) →
    Fine E.ls L →
    babScan (memW E X) (i, p) n (q : Int) a b g u = (.ok (scanB E.ls L (u.pos i) a b g), { u with pos := upd u.pos i d.length }) := by
  intro n; induction n with
  | zero => intro L u q a b g _ hn; exact absurd hn (by omega)
  | succ n ih =>
    intro L u q a b g hL hn hd hp hq fi
    have ll : (memW E X).linesep = E.ls := rfl
    cases L with
    | nil =>
      have hh := lines_nil.1 hL
      have hz : u.pos i = d.length := by have := congrArg List.length hh; simp at this; omega
      have qe : q = u.pos i := by rcases hq with h | ⟨l, r, h, _⟩; exact h; simp at h
      have rl : (memW E X).readline (i, p) u = (.ok [], u) := by rw [readline_run, hd, hL]; simp [upd_id]
      unfold babScan
      rw [bind_of rl, bind_of (tell_run u)]
      simp only [ll]
      rw [ite_run, ite_eq_right (by simp), ite_run, ite_eq_right (by simp), ite_run, if_pos trivial, ret_run, ← hz, upd_id, qe]; rfl
    | cons l r =>
      obtain ⟨h1, h2⟩ := lines_cons hL
      have hl : l ≠ [] := lines_ne (b := d.drop (u.pos i)) (by rw [hL]; exact List.mem_cons_self)
      have hz : u.pos i + l.length ≤ d.length := by have := congrArg List.length h1; simp at this; omega
      rw [List.drop_drop] at h2
      have rl : (memW E X).readline (i, p) u = (.ok l, { u with pos := upd u.pos i (u.pos i + l.length) }) := by rw [readline_run, hd, hL]; rfl
      have tl : (memW E X).tell (i, p) { u with pos := upd u.pos i (u.pos i + l.length) } = (.ok ((u.pos i + l.length : Nat) : Int), { u with pos := upd u.pos i (u.pos i + l.length) }) := by simp [memW]
      unfold babScan
      rw [bind_of rl, bind_of tl]
      simp only [ll]
      rw [ite_run]
      by_cases c1 : l = 31 :: 12 :: E.ls
      · have qe : q = u.pos i := by rcases hq with h | ⟨l', r', h, h', _⟩; exact h; cases h; exact absurd c1 h'
        rw [ite_eq_left c1, qe]
        obtain ⟨x, m, r', re, m1, m2, m3⟩ := fi.1 c1
        subst re
        · generalize hr : m :: r' = r at *
          obtain ⟨g1, g2⟩ := lines_cons h2
          have hz2 : u.pos i + l.length + x.length ≤ d.length := by have := congrArg List.length g1; simp at this; omega
          rw [List.drop_drop] at g2
          have rl2 : (memW E X).readline (i, p) { u with pos := upd u.pos i (u.pos i + l.length) } = (.ok x, { u with pos := upd u.pos i (u.pos i + l.length + x.length) }) := by
            rw [readline_run]; simp only [upd_same, upd_upd, hd, h2]; rfl
          rw [bind_of rl2]
          have := ih (L := r) (u := { u with pos := upd u.pos i (u.pos i + l.length + x.length) }) (q := u.pos i + l.length) (a := a ++ [((u.pos i + l.length : Nat) : Int)]) (b := if b.length < a.length then b ++ [((u.pos i : Nat) : Int) - E.ls.length] else b) (g := g ++ [labelsOf x])
            (by simpa using g2) (by simp at hn; omega) hd (by simpa using hz2)
            (.inr ⟨m, r', hr.symm, m1, m2, m3⟩) fi.2.2
          simp only [upd_same, upd_upd] at this
          rw [this]; simp only [scanB, c1, ite_true]
      · have go := fun (b : List Int) => ih (L := r) (u := { u with pos := upd u.pos i (u.pos i + l.length) }) (q := u.pos i + l.length) (a := a) (b := b) (g := g) (by simpa using h2) (by simp at hn; omega) hd (by simpa using hz) (.inl (by simp)) fi.2
        simp only [upd_same, upd_upd] at go
        rw [ite_eq_right c1, ite_run]
        by_cases c2 : l = [31] ∨ l = 31 :: E.ls
        · have qe : q = u.pos i := by rcases hq with h | ⟨l', r', h, _, h', h''⟩; exact h; cases h; exact absurd c2 (by simp [h', h''])
          rw [ite_eq_left c2, go, qe]; conv => rhs; rw [scanB.eq_def]
          dsimp only; rw [ite_eq_right c1, ite_eq_left c2]
        · rw [ite_eq_right c2, ite_run, ite_eq_right hl, go]; conv => rhs; rw [scanB.eq_def]
          dsimp only; rw [ite_eq_right c1, ite_eq_right c2]
end
/-- A text of a Babyl message that the scan finds again: a line of labels, then at least one more line, and no line is ^_^L, and none but the first is ^_ -/
def GoodBab (ls c : B) : Prop := ∃ l r, lines (c ++ ls) = l :: r ∧ r ≠ [] ∧ l ≠ 31 :: 12 :: ls ∧ ∀ x ∈ r, x ≠ 31 :: 12 :: ls ∧ x ≠ 31 :: ls ∧ x ≠ [31]
/-- What stands before the first message: whole lines, none of which is ^_^L, and ^_ -/
def Head (ls y : B) : Prop := Whole y ∧ ∀ l ∈ lines y, l ≠ 31 :: 12 :: ls
theorem scanB_plain {ls : B} : ∀ {r x : List B} {q : Nat} {a b : List Int} {g : List (List Item)}, (∀ l ∈ r, l ≠ 31 :: 12 :: ls ∧ ((l ≠ 31 :: ls ∧ l ≠ [31]) ∨ ¬b.length < a.length)) →
    scanB ls (r ++ x) q a b g = scanB ls x (q + r.flatten.length) a b g
  | [], x, q, a, b, g, _ => by simp
  | l :: r, x, q, a, b, g, h => by
    have h1 := h l List.mem_cons_self
    have ih := scanB_plain (r := r) (x := x) (q := q + l.length) (a := a) (b := b) (g := g) fun l m => h l (List.mem_cons_of_mem _ m)
    rw [List.cons_append, scanB.eq_def]; dsimp only; rw [ite_eq_right h1.1, ih]
    rw [show (q + (l :: r).flatten.length) = q + l.length + r.flatten.length by simp; omega]
    rcases h1.2 with h2 | h2
    · rw [ite_eq_right (by simp [h2.1, h2.2])]
    · rw [ite_eq_right h2, ih]; simp

/-- The ^_ behind the header, and the messages: each is ^L, a line end, the text, a line end and ^_. -/
def tail (ls : B) (l : List B) : B := 31 :: glue (12 :: ls) (ls ++ [31]) l
theorem tail_cons (ls c : B) (l : List B) : tail ls (c :: l) = (31 :: 12 :: ls) ++ (c ++ ls ++ tail ls l) := by simp [tail, glue]
theorem tail_lines {ls : B} (hs : Sep ls) (c : B) (l : List B) : lines (tail ls (c :: l)) = (31 :: 12 :: ls) :: (lines (c ++ ls) ++ lines (tail ls l)) := by
  rw [tail_cons, show (31 :: 12 :: ls) = [31, 12] ++ ls from rfl, Whole.app (whole_sep hs [31, 12]), Whole.app (whole_sep hs c)]
  rcases hs with h | h <;> subst h <;> simp [lines]
theorem places_shift (ls c : B) (q : Nat) (l : List B) : places (12 :: ls) (ls ++ [31]) (q + 1) (c :: l) = (((q + (31 :: 12 :: ls).length : Nat) : Int), ((q + (31 :: 12 :: ls).length + c.length : Nat) : Int)) :: places (12 :: ls) (ls ++ [31]) (q + (31 :: 12 :: ls).length + (c ++ ls).length + 1) l := by
  simp only [places, List.length_cons, List.length_append, List.length_nil]
  rw [show q + 1 + (ls.length + 1) = q + (ls.length + 1 + 1) by omega, show q + (ls.length + 1 + 1) + c.length + (ls.length + (0 + 1)) = q + (ls.length + 1 + 1) + (c.length + ls.length) + 1 by omega]
theorem scanB_tail {ls : B} (hs : Sep ls) : ∀ {l : List B} {q : Nat} {a b : List Int} {g : List (List Item)}, (∀ c ∈ l, GoodBab ls c) → b.length ≤ a.length → a.length ≤ b.length + 1 →
    ∃ z, scanB ls (lines (tail ls l)) q a b g = (a ++ (places (12 :: ls) (ls ++ [31]) (q + 1) l).map (·.1), (if b.length < a.length then b ++ [(q : Int) - ls.length] else b) ++ (places (12 :: ls) (ls ++ [31]) (q + 1) l).map (·.2) ++ [z], g ++ l.map fun c => labelsOf (W.lineOf (c ++ ls)))
  | [], q, a, b, g, _, _, _ => by
    refine ⟨((q + 1 : Nat) : Int) - ls.length, ?_⟩
    have e : lines (tail ls []) = [[31]] := rfl
    rw [e, scanB.eq_def]; dsimp only; rw [ite_eq_right (by simp), ite_eq_left (.inl rfl), scanB.eq_def]; simp [places]
  | c :: l, q, a, b, g, h, h1, h2 => by
    obtain ⟨x, r, e1, rn, xn, e2⟩ := h c List.mem_cons_self
    have e3 : (c ++ ls).length = x.length + r.flatten.length := by rw [← lines_sum (c ++ ls), e1]; simp
    generalize hb : (if b.length < a.length then b ++ [(q : Int) - ls.length] else b) = b'
    have hl : b'.length = a.length := by rw [← hb]; split <;> (try simp) <;> omega
    obtain ⟨z, ih⟩ := scanB_tail hs (l := l) (q := q + (31 :: 12 :: ls).length + (c ++ ls).length) (a := a ++ [((q + (31 :: 12 :: ls).length : Nat) : Int)]) (b := b') (g := g ++ [labelsOf x]) (fun c m => h c (List.mem_cons_of_mem _ m)) (by simp; omega) (by simp; omega)
    refine ⟨z, ?_⟩
    rw [tail_lines hs, e1, scanB.eq_def]; dsimp only
    rw [ite_eq_left rfl, List.cons_append]; dsimp only
    rw [hb, scanB_plain fun l m => ⟨(e2 l m).1, .inl (e2 l m).2⟩, show q + (31 :: 12 :: ls).length + x.length + r.flatten.length = q + (31 :: 12 :: ls).length + (c ++ ls).length by omega, ih, places_shift]
    have lx : W.lineOf (c ++ ls) = x := by rw [lineOf_lines, e1]; rfl
    rw [ite_eq_left (by simp; omega)]
    simp only [List.map_cons, List.append_assoc, List.singleton_append, lx, List.cons_append, List.nil_append]
    congr 4; simp only [List.length_append]; omega
theorem fine_app {ls : B} : ∀ {r x : List B}, (∀ l ∈ r, l ≠ 31 :: 12 :: ls) → Fine ls x → Fine ls (r ++ x)
  | [], _, _, h => h
  | l :: r, x, g, h => ⟨fun e => absurd e (g l List.mem_cons_self), fine_app (fun l m => g l (List.mem_cons_of_mem _ m)) h⟩
theorem fine_tail {ls : B} (hs : Sep ls) : ∀ {l : List B}, (∀ c ∈ l, GoodBab ls c) → Fine ls (lines (tail ls l))
  | [], _ => ⟨fun e => by simp at e, trivial⟩
  | c :: l, h => by
    obtain ⟨x, r, e1, rn, xn, e2⟩ := h c List.mem_cons_self
    have ih := fine_tail hs (l := l) fun c m => h c (List.mem_cons_of_mem _ m)
    rw [tail_lines hs, e1]
    cases r with
    | nil => exact absurd rfl rn
    | cons m r =>
      have k := e2 m List.mem_cons_self
      have f := fine_app (r := m :: r) (fun l h => (e2 l h).1) ih
      exact ⟨fun _ => ⟨x, m, r ++ lines (tail ls l), rfl, k.1, k.2.2, k.2.1⟩, fun ex => absurd ex xn, f⟩
end PyLean.TextLibs.Mb.Law
