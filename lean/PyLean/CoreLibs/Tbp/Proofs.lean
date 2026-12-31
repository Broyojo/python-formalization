import PyLean.CoreLibs.Tbp.Laws

/-! Each of these functions of Python/traceback.c gives what its law says. -/

namespace PyLean.CoreLibs.Tbp

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Exs hiding World Fns fns Law law
open PyLean.CoreLibs.Tbo hiding World Fns fns Law law
open PyLean.CoreLibs.Gal (Made md ml)
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Wkr (bb sb wb w1 pb mb s1 opt_none opt_some)
open PyLean.CoreLibs.Uni (bf bf' ifc ifd)
open PyLean.CoreLibs.Tva (ok last)
open PyLean.CoreLibs.Osv (u8)

/-! ### Lists -/
theorem cstr_iff : ∀ {l b : List Nat}, IsCstr l b ↔ b = cstr l
  | [], b => by
    constructor
    · rintro ⟨_, h | ⟨r, h⟩⟩
      · exact h.symm
      · cases b <;> cases h
    · rintro rfl; exact ⟨nofun, .inl rfl⟩
  | c :: l, b => by
    by_cases e : c = 0
    · subst e
      have : cstr (0 :: l) = [] := by simp [cstr]
      rw [this]
      constructor
      · rintro ⟨n, h | ⟨r, h⟩⟩
        · exact absurd (h ▸ List.mem_cons_self) n
        · cases b with
          | nil => rfl
          | cons d b => cases h; exact absurd List.mem_cons_self n
      · rintro rfl; exact ⟨nofun, .inr ⟨l, rfl⟩⟩
    · have : cstr (c :: l) = c :: cstr l := by simp [cstr, e]
      rw [this]
      constructor
      · rintro ⟨n, h | ⟨r, h⟩⟩
        · subst h; rw [← cstr_iff.1 ⟨fun q => n (.tail _ q), .inl rfl⟩]
        · cases b with
          | nil => cases h; exact absurd rfl e
          | cons d b => cases h; exact congrArg _ (cstr_iff.1 ⟨fun q => n (.tail _ q), .inr ⟨r, rfl⟩⟩)
      · rintro rfl
        obtain ⟨n, h⟩ := (cstr_iff (l := l)).2 rfl
        refine ⟨fun q => ?_, h.elim (fun h => .inl (congrArg _ h)) fun ⟨r, h⟩ => .inr ⟨r, congrArg (c :: ·) h⟩⟩
        cases q with
        | head => exact e rfl
        | tail _ q => exact n q
theorem nul_iff {b : List Nat} : (cstr b).length ≠ b.length ↔ 0 ∈ b := by
  obtain ⟨n, h⟩ := (cstr_iff (l := b)).2 rfl
  constructor
  · intro g
    rcases h with h | ⟨r, h⟩
    · exact absurd (congrArg _ h.symm) g
    · rw [h]; simp
  · intro g e
    rcases h with h | ⟨r, h⟩
    · rw [h] at g; exact n g
    · have := congrArg List.length h; simp at this; omega
theorem tail_iff {l t : List Nat} : IsTail l t ↔ t = tail l := by
  have key : ∀ (l t : List Nat), (47 ∉ t ∧ (l = t ∨ ∃ a, l = t ++ 47 :: a)) ↔ t = l.takeWhile (· ≠ 47) := by
    intro l; induction l with
    | nil => intro t; constructor
             · rintro ⟨_, h | ⟨r, h⟩⟩
               · exact h.symm
               · cases t <;> cases h
             · rintro rfl; exact ⟨nofun, .inl rfl⟩
    | cons c l ih =>
      intro t
      by_cases e : c = 47
      · subst e; rw [show (47 :: l).takeWhile (fun x => decide (x ≠ 47)) = [] by simp]
        constructor
        · rintro ⟨n, h | ⟨r, h⟩⟩
          · exact absurd (h ▸ List.mem_cons_self) n
          · cases t with
            | nil => rfl
            | cons d b => cases h; exact absurd List.mem_cons_self n
        · rintro rfl; exact ⟨nofun, .inr ⟨l, rfl⟩⟩
      · rw [show (c :: l).takeWhile (fun x => decide (x ≠ 47)) = c :: l.takeWhile (fun x => decide (x ≠ 47)) by simp [e]]
        constructor
        · rintro ⟨n, h | ⟨r, h⟩⟩
          · subst h; rw [← (ih l).1 ⟨fun q => n (.tail _ q), .inl rfl⟩]
          · cases t with
            | nil => cases h; exact absurd rfl e
            | cons d b => cases h; exact congrArg _ ((ih _).1 ⟨fun q => n (.tail _ q), .inr ⟨r, rfl⟩⟩)
        · rintro rfl
          obtain ⟨n, h⟩ := (ih _).2 rfl
          refine ⟨fun q => ?_, h.elim (fun h => .inl (congrArg _ h)) fun ⟨r, h⟩ => .inr ⟨r, congrArg (c :: ·) h⟩⟩
          cases q with
          | head => exact e rfl
          | tail _ q => exact n q
  have k := key l.reverse t.reverse
  unfold tail
  rw [← List.reverse_eq_iff (as := t), ← k]
  unfold IsTail
  refine and_congr (by simp) (or_congr (by simp) ⟨fun ⟨a, h⟩ => ⟨a.reverse, by simp [h]⟩, fun ⟨a, h⟩ => ⟨a.reverse, ?_⟩⟩)
  have := congrArg List.reverse h; simpa using this
theorem in_iff {b t r : List Nat} : IsIn b t r ↔ r = (if 0 < b.length ∧ b[b.length - 1]? ≠ some 47 then b ++ [47] else b) ++ t := by
  have e : (b = [] ∨ ∃ a, b = a ++ [47]) ↔ ¬(0 < b.length ∧ b[b.length - 1]? ≠ some 47) := by
    constructor
    · rintro (rfl | ⟨a, rfl⟩) ⟨h, g⟩
      · cases h
      · simp at g
    · intro h
      by_cases z : b = []
      · exact .inl z
      · have : b.getLast? = some 47 := by
          rw [List.getLast?_eq_getElem?]; exact Classical.byContradiction fun g => h ⟨List.length_pos_iff.2 z, g⟩
        exact .inr (List.getLast?_eq_some_iff.1 this)
  unfold IsIn
  by_cases h : 0 < b.length ∧ b[b.length - 1]? ≠ some 47
  · rw [if_pos h]
    have n := fun g => (e.1 g) h
    exact ⟨fun g => by rw [g.2 n]; simp, fun g => ⟨fun a => absurd a n, fun _ => by rw [g]; simp⟩⟩
  · rw [if_neg h]
    exact ⟨fun g => g.1 (e.2 h), fun g => ⟨fun _ => g, fun n => absurd (e.2 h) n⟩⟩
theorem blank_iff {c : Nat} : blank c = true ↔ c = 32 ∨ c = 9 ∨ c = 12 := by simp [blank, or_assoc]
theorem blanks_iff : ∀ {l : List Nat} {i : Nat}, Blanks l i ↔ i = (l.takeWhile blank).length
  | [], i => by
    constructor
    · rintro ⟨a, r, h, rfl, _⟩; cases a <;> cases h; rfl
    · rintro rfl; exact ⟨[], [], rfl, rfl, nofun, nofun⟩
  | c :: l, i => by
    cases e : blank c with
    | false =>
      rw [show (c :: l).takeWhile blank = [] by simp [e]]
      have e' : ¬(c = 32 ∨ c = 9 ∨ c = 12) := fun h => by rw [blank_iff.2 h] at e; cases e
      constructor
      · rintro ⟨a, r, h, rfl, g, _⟩
        cases a with
        | nil => rfl
        | cons d a => cases h; exact absurd (g c List.mem_cons_self) e'
      · rintro rfl; exact ⟨[], _, rfl, rfl, nofun, fun _ _ h => by cases h; exact e'⟩
    | true =>
      rw [show (c :: l).takeWhile blank = c :: l.takeWhile blank by simp [e]]
      constructor
      · rintro ⟨a, r, h, rfl, g, n⟩
        cases a with
        | nil => exact absurd (blank_iff.1 e) (n c l h.symm)
        | cons d a => cases h; exact congrArg Nat.succ (blanks_iff.1 ⟨a, r, rfl, rfl, fun c q => g c (.tail _ q), n⟩)
      · rintro rfl
        obtain ⟨a, r, h, q, g, n⟩ := (blanks_iff (l := l)).2 rfl
        refine ⟨c :: a, r, congrArg _ h, congrArg Nat.succ q, fun d m => ?_, n⟩
        cases m with
        | head => exact blank_iff.1 e
        | tail _ m => exact g d m

section
variable {O S α : Type} [DecidableEq O] {W : World O S} {s : St O S}
theorem paths_iff {p g : O} {t : List Nat} {y : R O S (Option O)} : ∀ k i s, PathsAt W p g t y k i s ↔ Gives (paths_ W p g t k i) s y
  | 0, _, _ => ok
  | k + 1, i, s => by
    have ih := paths_iff (p := p) (g := g) (t := t) (y := y) k (i + 1)
    refine call_iff (fun _ => sb ok) fun v s => w1 (bf' (ih _) (call_iff (fun _ => sb (ih _)) fun b s => ?_))
    have c1 : b.length + 1 + t.length ≥ 4097 - 1 ↔ 4095 ≤ b.length + t.length := by omega
    dsimp only
    by_cases h : b.length + 1 + t.length ≥ 4097 - 1
    · rw [if_pos h]; exact Iff.trans ⟨fun q => q.1 (.inl (c1.1 h)), fun q => ⟨fun _ => q, fun n => absurd (.inl (c1.1 h)) n⟩⟩ (ih _)
    · rw [if_neg h]
      by_cases z : (cstr b).length ≠ b.length
      · rw [if_pos z]; exact Iff.trans ⟨fun q => q.1 (.inr (nul_iff.1 z)), fun q => ⟨fun _ => q, fun n => absurd (.inr (nul_iff.1 z)) n⟩⟩ (ih _)
      · rw [if_neg z]
        have n : ¬(4095 ≤ b.length + t.length ∨ 0 ∈ b) := fun a => a.elim (fun a => h (c1.2 a)) fun a => z (nul_iff.2 a)
        refine Iff.trans ⟨fun q => q.2 n _ (in_iff.2 rfl), fun q => ⟨fun a => absurd a n, fun _ r a => by rw [in_iff.1 a]; exact q⟩⟩ ?_
        exact call_iff (fun _ => sb (ih _)) fun _ _ => ok
theorem find_iff {n io : O} {y : R O S (Option O)} : FindAt W n io s y ↔ Gives (findSource_ W n io) s y := by
  refine call_iff (fun _ => sb ok) fun b s => call_iff (fun _ => sb ok) fun p s => ?_
  cases p with
  | none => exact (opt_none rfl).trans ok
  | some p =>
    refine (opt_some rfl).trans (w1 (bf' ok (call_iff (fun _ => ok) fun g s' => ?_)))
    exact Iff.trans ⟨fun q => q _ _ (cstr_iff.2 rfl) (tail_iff.2 rfl), fun q c t a b => by rw [tail_iff.1 b, cstr_iff.1 a]; exact q⟩ (paths_iff _ _ _)
theorem tens_none {n : Int} (h : ¬0 < n) : tens n = [] := by
  have : n.toNat = 0 := by omega
  simp [tens, this]
theorem tens_few {n : Int} (h : 0 < n) (g : n < 10) : tens n = [spaces n.toNat] := by
  have a : n.toNat / 10 = 0 := by omega
  have b : n.toNat % 10 = n.toNat := by omega
  have c : n.toNat ≠ 0 := by omega
  simp [tens, a, b, c]
theorem tens_more {n : Int} (g : ¬n < 10) : tens n = spaces 10 :: tens (n - 10) := by
  have a : n.toNat / 10 = (n - 10).toNat / 10 + 1 := by omega
  have b : n.toNat % 10 = (n - 10).toNat % 10 := by omega
  have c : spaces 10 = "          " := by decide +kernel
  rw [tens, a, b, c, List.replicate_succ, List.cons_append]; rfl
theorem indent_go {f : O} {y : R O S Int} : ∀ (k : Nat) (n : Int) (s : St O S), n.toNat ≤ k → (WritesAt W f y (tens n) s ↔ Gives (writeIndent_.go W f k n) s y)
  | 0, n, s, h => by rw [tens_none (by omega)]; exact ok
  | k + 1, n, s, h => by
    show _ ↔ Gives (if 0 < n then _ else _) s y
    by_cases p : 0 < n
    · rw [if_pos p]
      by_cases g : n < 10
      · rw [tens_few p g, if_pos g]
        refine call_iff (fun _ => ok) fun _ s => ?_
        exact (by rw [tens_none (by omega)] : WritesAt W f y [] s ↔ WritesAt W f y (tens (n - 10)) s).trans (indent_go k (n - 10) s (by omega))
      · rw [tens_more g, if_neg g]
        exact call_iff (fun _ => ok) fun _ s => indent_go k (n - 10) s (by omega)
    · rw [if_neg p, tens_none p]; exact ok
theorem indent_iff {n : Int} {f : O} {y : R O S Int} : WritesAt W f y (tens n) s ↔ Gives (writeIndent_ W n f) s y := indent_go _ _ _ (Nat.le_refl _)
theorem put_iff {f x : O} {ind : Int} {tr : Option Int} {w : Bool} {i : Nat} {y : R O S (Shown O)} : PutAt W y f x ind tr w i s ↔ Gives (put_ W f x ind tr w i) s y := by
  have is {r : Int} {s : St O S} : (∀ t l, (tr = none → t = none) → (tr ≠ none → t = some ((i : Int) - ind)) → (w = true → l = some x) → (w = false → l = none) → Is y (r, t, l) s) ↔
      Gives (pure (r, tr.map fun _ => (i : Int) - ind, if w then some x else none)) s y := by
    refine Iff.trans ?_ ok
    constructor
    · intro h
      exact h _ _ (fun e => by rw [e]; rfl) (fun e => by cases tr; exact absurd rfl e; rfl) (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)
    · intro h t l h1 h2 h3 h4
      have e1 : t = tr.map fun _ => (i : Int) - ind := by cases tr; exact h1 rfl; exact h2 nofun
      have e2 : l = if w then some x else none := by cases w; exact h4 rfl; exact h3 rfl
      rw [e1, e2]; exact h
  have fin (z : O) (s : St O S) : (Behind (fun r => WritesAt W f r (tens ind) s) y fun r s => (r < 0 → ∀ t l, (tr = none → t = none) → (tr ≠ none → t = some ((i : Int) - ind)) → (w = true → l = some x) → (w = false → l = none) → Is y (-1, t, l) s) ∧ (¬r < 0 →
      Call (W.write f z s) (fun s => ∀ t l, (tr = none → t = none) → (tr ≠ none → t = some ((i : Int) - ind)) → (w = true → l = some x) → (w = false → l = none) → Is y (-1, t, l) s) fun _ s =>
        Call (W.writeStr f "\n" s) (fun s => ∀ t l, (tr = none → t = none) → (tr ≠ none → t = some ((i : Int) - ind)) → (w = true → l = some x) → (w = false → l = none) → Is y (-1, t, l) s) fun _ s =>
          ∀ t l, (tr = none → t = none) → (tr ≠ none → t = some ((i : Int) - ind)) → (w = true → l = some x) → (w = false → l = none) → Is y (0, t, l) s)) ↔
      Gives (writeIndent_ W ind f >>= fun r => if r < 0 then pure (-1, tr.map fun _ => (i : Int) - ind, if w then some x else none) else call_ (W.write f z) >>= fun r => match r with
        | none => pure (-1, tr.map fun _ => (i : Int) - ind, if w then some x else none)
        | some _ => call_ (W.writeStr f "\n") >>= fun r => match r with
          | none => pure (-1, tr.map fun _ => (i : Int) - ind, if w then some x else none)
          | some _ => pure (0, tr.map fun _ => (i : Int) - ind, if w then some x else none)) s y :=
    beh (m := writeIndent_ W ind f) (y := y) (fun r => indent_iff (W := W) (s := s) (y := r)) fun r s => if_iff (c := r < 0) is (call_iff (f := W.write f z) (fun _ => is) fun _ s => call_iff (f := W.writeStr f "\n") (fun _ => is) fun _ s => is)
  refine if_iff (fin x s) ?_
  exact call_iff (fun _ => sb (fin x _)) fun z s => fin z s
theorem read_iff {t : O} {K : Option O → St O S → Prop} {k : Option O → P O S α} {y : R O S α} (h : ∀ l s, K l s ↔ Gives (k l) s y) : ∀ n l s, ReadAt W t K n l s ↔ Gives (read_ W t n l >>= k) s y
  | 0, l, s => pb (h l s)
  | n + 1, l, s => bb (call_iff (fun _ => bb (sb (pb (h _ _)))) fun x s => read_iff h n _ s)
theorem close_iff {t : O} {k : P O S α} {K : St O S → Prop} {y : R O S α} (h : ∀ s, K s ↔ Gives k s y) : CloseAt W t K s ↔ Gives (closing_ W t k) s y :=
  call_iff (fun _ => sb (h _)) fun _ _ => h _
theorem last_iff {f : O} {ind : Int} {tr : Option Int} {w : Bool} {l : Option O} {y : R O S (Shown O)} : LastAt W y f ind tr w l s ↔ Gives (last_ W f ind tr w l) s y := by
  cases l with
  | none => exact (opt_none rfl).trans ok
  | some x =>
    refine (opt_some rfl).trans (w1 (bf' ok ?_))
    exact Iff.trans ⟨fun g => g _ (blanks_iff.2 rfl), fun g i h => by rw [blanks_iff.1 h]; exact g⟩ put_iff
theorem wrap_iff {io f : O} {l ind : Int} {tr : Option Int} {w : Bool} {b : O} {e : List Nat} {y : R O S (Shown O)} : WrapAt W y io f l ind tr w b e s ↔ Gives (wrap_ W io f l ind tr w b e) s y :=
  call_iff (fun _ => sb (close_iff fun _ => ok)) fun t s =>
    read_iff (W := W) (t := t) (K := fun l s => CloseAt W t (LastAt W y f ind tr w l) s) (k := fun l => closing_ W t (last_ W f ind tr w l)) (fun _ _ => close_iff fun _ => last_iff) _ _ _
theorem opened_iff {io n f : O} {l ind : Int} {tr : Option Int} {w : Bool} {b : O} {y : R O S (Shown O)} : OpenedAt W y io n f l ind tr w b s ↔ Gives (opened_ W io n f l ind tr w b) s y := by
  refine call_iff (fun _ => ok) fun fd s => ?_
  have fr (e : List Nat) (s : St O S) : (Made (W.seek fd s) fun ok s => (ok = true → WrapAt W y io f l ind tr w b e s) ∧ (ok = false → Is y (0, tr, none) s)) ↔
      Gives (make (W.seek fd) >>= fun r => if r = true then wrap_ W io f l ind tr w b e else pure (0, tr, none)) s y := md fun _ _ => bf wrap_iff ok
  refine call_iff (fun _ => sb (fr _ _)) fun e s => ?_
  cases e with
  | none => exact (opt_none rfl).trans (sb (fr _ _))
  | some e => exact (opt_some rfl).trans (fr _ _)
theorem display_iff {f : O} {n : Option O} {l ind : Int} {tr : Option Int} {w : Bool} {y : R O S (Shown O)} : DisplayAt W y f n l ind tr w s ↔ Gives (display_ W f n l ind tr w) s y := by
  cases n with
  | none => exact (opt_none rfl).trans ok
  | some n =>
    refine (opt_some rfl).trans (w1 ?_)
    have e : (∃ c, W.chars n s = 60 :: c ∧ (60 :: c).getLast? = some 62) ↔ ((W.chars n s).head? = some 60 ∧ (W.chars n s).getLast? = some 62) := by
      constructor
      · rintro ⟨c, a, b⟩; rw [a]; exact ⟨rfl, b⟩
      · rintro ⟨a, b⟩
        cases q : W.chars n s with
        | nil => rw [q] at a; cases a
        | cons c r => rw [q] at a b; cases a; exact ⟨r, rfl, b⟩
    rw [e]
    refine if_iff ok (call_iff (fun _ => ok) fun io s => ?_)
    refine call_iff (fun _ => sb (beh (fun _ => find_iff) fun b s => ?_)) fun _ _ => opened_iff
    cases b with
    | none => exact (opt_none rfl).trans ok
    | some b => exact (opt_some rfl).trans opened_iff
theorem ignore_iff {d : Nat} {y : R O S Int} : IgnoreAt W d s y ↔ Gives (ignore_ W d) s y := by
  refine w1 ?_
  cases h : s.cur with
  | none => exact (opt_none h).trans ok
  | some e =>
    refine (opt_some h).trans (beh (fun r => Iff.trans ?_ (Exs.law.matches' W.toTb.toWorld d (some W.keyboardInterrupt) s r)) fun b s => bf ok (sb ok))
    constructor
    · intro g
      refine ⟨fun q => (by rw [h] at q; cases q), ?_⟩
      intro e' q; rw [h] at q; cases q; exact g
    · intro g; exact g.2 e h
theorem line_iff {d : Nat} {f : O} {n m : Option O} {l : Int} {y : R O S Int} : LineAt W d f n l m s y ↔ Gives (displayLine_ W d f n l m) s y := by
  unfold LineAt
  cases n with
  | none => exact Iff.trans ⟨fun g => g.1 (.inl rfl), fun g => ⟨fun _ => g, nofun⟩⟩ (by cases m <;> exact ok)
  | some n => cases m with
    | none => exact Iff.trans ⟨fun g => g.1 (.inr rfl), fun g => ⟨fun _ => g, nofun⟩⟩ ok
    | some m =>
      refine Iff.trans (b := Call (W.fmtU [.t "  File \"", .U n, .t "\", line ", .d l, .t ", in ", .U m, .t "\n"] s) (Is y (-1)) fun x s => Call (W.write f x s) (Is y (-1)) fun _ s =>
        Behind (fun r => DisplayAt W r f (some n) l 4 (some 4) true s) y fun r s => ((r.1 ≠ 0 ∨ r.2.2 = none) → IgnoreAt W d s y) ∧ (¬(r.1 ≠ 0 ∨ r.2.2 = none) → Is y 0 s)) ?_ ?_
      · constructor
        · intro g; exact g.2 n m rfl rfl
        · intro g
          constructor
          · intro h; rcases h with h | h <;> cases h
          · intro n' m' a b; cases a; cases b; exact g
      · exact call_iff (fun _ => ok) fun x s => call_iff (fun _ => ok) fun _ s => beh (fun _ => display_iff) fun r s => if_iff ignore_iff ok
theorem repeat_iff {f : O} {n : Int} {y : R O S Int} : RepeatAt W f n s y ↔ Gives (repeated_ W f n) s y := by
  have say (t : String) : (Call (W.fmtU [.t "  [Previous line repeated ", .d (n - 3), .t t] s) (Is y (-1)) fun x s => Call (W.write f x s) (Is y (-1)) fun _ s => Is y 0 s) ↔
      Gives (call_ (W.fmtU [.t "  [Previous line repeated ", .d (n - 3), .t t]) >>= fun r => match r with
        | none => pure (-1)
        | some x => call_ (W.write f x) >>= fun r => match r with | none => pure (-1) | some _ => pure 0) s y :=
    call_iff (fun _ => ok) fun _ _ => call_iff (fun _ => ok) fun _ _ => ok
  unfold RepeatAt repeated_
  by_cases h : 4 < n
  · rw [if_pos (by omega : n - 3 > 1)]
    exact Iff.trans ⟨fun g => g.1 h, fun g => ⟨fun _ => g, fun q => absurd h (by omega)⟩⟩ (say _)
  · rw [if_neg (by omega : ¬n - 3 > 1)]
    exact Iff.trans ⟨fun g => g.2 (by omega), fun g => ⟨fun q => absurd q h, fun _ => g⟩⟩ (say _)
theorem turn_iff {d : Nat} {f : O} (a : Option O × Seen O) (s : St O S) (y : R O S ((Option O × Seen O) ⊕ Int)) : TurnAt W d f a s y ↔ Gives (turn_ W d f a) s y := by
  have note {cnt : Int} {K : St O S → Prop} {k : P O S ((Option O × Seen O) ⊕ Int)} {s : St O S} (h : ∀ s, K s ↔ Gives k s y) :
      ((3 < cnt → Behind (RepeatAt W f cnt s) y fun r s => (r < 0 → Is y (.inr (-1)) s) ∧ (¬r < 0 → K s)) ∧ (cnt ≤ 3 → K s)) ↔
      Gives (if 3 < cnt then (repeated_ W f cnt >>= fun r => if r < 0 then pure (.inr (-1)) else k) else k) s y := by
    refine Iff.trans (and_congr Iff.rfl ?_) (if_iff (beh (fun _ => repeat_iff) fun r s => if_iff ok (h s)) (h s))
    exact ⟨fun g h => g (by omega), fun g h => g (by omega)⟩
  obtain ⟨t, last, cnt⟩ := a
  cases t with
  | none => exact (opt_none rfl).trans (note fun _ => ok)
  | some t =>
    refine (opt_some rfl).trans (w1 ?_)
    let p : O × Int × O := (W.coFile (W.codeOf (W.frame t s) s) s, if W.lineno t s = -1 then codeLine_ W.toTb t s else W.lineno t s, W.coName (W.codeOf (W.frame t s) s) s)
    have hp : ∀ q, IsPlace W t s q ↔ q = p := by
      rintro ⟨a, b, c⟩
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have : b = p.2.1 := by
          show b = if W.lineno t s = -1 then _ else _
          by_cases e : W.lineno t s = -1
          · rw [if_pos e]; exact h4 e
          · rw [if_neg e]; exact h3 e
        have h1 : a = p.1 := h1
        have h2 : c = p.2.2 := h2
        rw [h1, this, h2]
      · intro e
        obtain rfl : a = p.1 := congrArg (·.1) e
        obtain rfl : b = p.2.1 := congrArg (·.2.1) e
        obtain rfl : c = p.2.2 := congrArg (·.2.2) e
        exact ⟨rfl, rfl, fun e => if_neg e, fun e => if_pos e⟩
    refine Iff.trans ⟨fun g => g p ((hp p).2 rfl), fun g q h => by rw [(hp q).1 h]; exact g⟩ ?_
    have go {cnt : Int} {last : Option (O × Int × O)} {s : St O S} : ((cnt < 3 → Behind (LineAt W d f (some p.1) p.2.1 (some p.2.2) s) y fun r s => (r < 0 → Is y (.inr (-1)) s) ∧ (¬r < 0 → Call (W.signals s) (Is y (.inr (-1))) fun _ s => Is y (.inl (W.next t s, last, cnt + 1)) s)) ∧
        (3 ≤ cnt → Is y (.inl (W.next t s, last, cnt + 1)) s)) ↔
        Gives (if cnt + 1 ≤ 3 then (displayLine_ W d f (some p.1) p.2.1 (some p.2.2) >>= fun r => if r < 0 then pure (.inr (-1)) else call_ W.signals >>= fun r => match r with
          | none => pure (.inr (-1))
          | some _ => withS fun s => pure (.inl (W.next t s, last, cnt + 1))) else withS fun s => pure (.inl (W.next t s, last, cnt + 1))) s y := by
      refine Iff.trans (and_congr ?_ ?_) (if_iff (beh (fun _ => line_iff) fun r s => if_iff ok (call_iff (fun _ => ok) fun _ s => w1 ok)) (w1 ok))
      · exact ⟨fun g h => g (by omega), fun g h => g (by omega)⟩
      · exact ⟨fun g h => g (by omega), fun g h => g (by omega)⟩
    have c : (last = none ∨ last.map (·.1) ≠ some p.1 ∨ last.map (·.2.1) = some (-1) ∨ last.map (·.2.1) ≠ some p.2.1 ∨ last.map (·.2.2) ≠ some p.2.2) ↔ ¬(last = some p ∧ p.2.1 ≠ -1) := by
      constructor
      · rintro h ⟨rfl, g⟩
        rcases h with h | h | h | h | h
        · cases h
        · exact h rfl
        · exact g (Option.some.inj h)
        · exact h rfl
        · exact h rfl
      · intro h
        cases last with
        | none => exact .inl rfl
        | some q =>
          by_cases a : q = p
          · subst a
            have : p.2.1 = -1 := Classical.byContradiction fun g => h ⟨rfl, g⟩
            exact .inr (.inr (.inl (congrArg some this)))
          · by_cases a1 : q.1 = p.1
            · by_cases a2 : q.2.1 = p.2.1
              · by_cases a3 : q.2.2 = p.2.2
                · exact absurd (Prod.ext a1 (Prod.ext a2 a3)) a
                · exact .inr (.inr (.inr (.inr fun e => a3 (Option.some.inj e))))
              · exact .inr (.inr (.inr (.inl fun e => a2 (Option.some.inj e))))
            · exact .inr (.inl fun e => a1 (Option.some.inj e))
    refine Iff.trans ?_ (ifc c (note fun _ => go) go)
    constructor
    · rintro ⟨g1, g2⟩
      exact ⟨g2, fun h => by have := g1 h; have e : last = some p := h.1; rw [e]; exact this⟩
    · rintro ⟨g1, g2⟩
      exact ⟨fun h => by have := g2 h; have e : last = some p := h.1; rw [e] at this; exact this, g1⟩
/-! ### The chain -/
theorem chain_next {v : O} (n : Nat) : chain W.toTb (some v) s (n + 1) = chain W.toTb (W.next v s) s n := by
  show up _ v (n + 1) = _
  induction n with
  | zero => show (some v).bind (fun a => W.next a s) = _; show W.next v s = _; cases W.next v s <;> rfl
  | succ n ih =>
    show (up _ v (n + 1)).bind _ = _
    rw [ih]; cases W.next v s <;> rfl
/-- The chain from v has n members. -/
def Long (W : World O S) (s : St O S) (v : Option O) (n : Nat) : Prop := chain W.toTb v s n = none ∧ ∀ k < n, chain W.toTb v s k ≠ none
def depthTurn (W : World O S) (a : Option O × Nat) : P O S ((Option O × Nat) ⊕ Nat) := withS fun s => match a.1 with | none => return .inr a.2 | some t => return .inl (W.next t s, a.2 + 1)
def skipTurn (W : World O S) (limit : Int) (a : Option O × Int) : P O S ((Option O × Int) ⊕ Option O) := withS fun s => match a.1 with
  | none => return .inr none
  | some t => if limit < a.2 then return .inl (W.next t s, a.2 - 1) else return .inr (some t)
theorem depth_run : ∀ f v k z, (loop (depthTurn W) (v, k)).run f s = some z → ∃ n, Long W s v n ∧ z = (.ok (k + n), s) := by
  intro f; induction f with
  | zero => intro v k z h; cases h
  | succ f ih =>
    intro v k z h; rw [loop_run] at h
    cases v with
    | none => cases h; exact ⟨0, ⟨rfl, fun _ q => absurd q (Nat.not_lt_zero _)⟩, rfl⟩
    | some v =>
      obtain ⟨n, ⟨a, b⟩, c⟩ := ih (W.next v s) (k + 1) z h
      refine ⟨n + 1, ⟨(chain_next n).trans a, fun j q => ?_⟩, by rw [c]; congr 2; omega⟩
      cases j with
      | zero => exact nofun
      | succ j => rw [chain_next]; exact b j (by omega)
theorem depth_ends : ∀ n v k, Long W s v n → Gives (loop (depthTurn W) (v, k)) s (.ok (k + n), s) := by
  intro n; induction n with
  | zero =>
    intro v k h
    cases v with
    | none => exact ⟨1, rfl⟩
    | some v => exact absurd h.1 nofun
  | succ n ih =>
    intro v k h
    cases v with
    | none => exact absurd rfl (h.2 0 (Nat.succ_pos _))
    | some v =>
      obtain ⟨m, g⟩ := ih (W.next v s) (k + 1) ⟨(chain_next n).symm.trans h.1, fun j q => by rw [← chain_next]; exact h.2 (j + 1) (by omega)⟩
      refine ⟨m + 1, ?_⟩
      rw [loop_run]; show (loop (depthTurn W) (W.next v s, k + 1)).run m s = _
      rw [g]; congr 3; omega
theorem skip_ends {limit : Int} : ∀ (j : Nat) v (n : Int), (n - limit).toNat = j → Gives (loop (skipTurn W limit) (v, n)) s (.ok (chain W.toTb v s j), s) := by
  intro j; induction j with
  | zero =>
    intro v n h
    refine ⟨1, ?_⟩
    rw [loop_run]
    cases v with
    | none => rfl
    | some v => show bindR ((if limit < n then _ else _ : P O S ((Option O × Int) ⊕ Option O)).run 0 s) _ = _; rw [if_neg (by omega)]; rfl
  | succ j ih =>
    intro v n h
    cases v with
    | none => exact ⟨1, rfl⟩
    | some v =>
      obtain ⟨m, g⟩ := ih (W.next v s) (n - 1) (by omega)
      refine ⟨m + 1, ?_⟩
      rw [loop_run]; show bindR ((if limit < n then _ else _ : P O S ((Option O × Int) ⊕ Option O)).run m s) _ = _; rw [if_pos (by omega), chain_next]; exact g
theorem gives_one {m : P O S α} {s : St O S} {y z : R O S α} : Gives m s y → Gives m s z → y = z := by
  rintro ⟨a, h⟩ ⟨b, g⟩
  have h := m.mono (Nat.le_max_left a b) h
  have g := m.mono (Nat.le_max_right a b) g
  exact Option.some.inj (h.symm.trans g)
theorem internal_iff {d : Nat} {tb : Option O} {f : O} {limit : Int} {y : R O S Int} : InternalAt W d tb f limit s y ↔ Gives (printInternal_ W d tb f limit) s y := by
  have rest (n : Nat) : Runs (TurnAt W d f) (chain W.toTb tb s (n - limit).toNat, none, 0) s y ↔ Gives (skip_ W limit tb n >>= fun t => loop (turn_ W d f) (t, none, 0)) s y := by
    rw [gives_bind]
    have e := skip_ends (W := W) (s := s) (limit := limit) _ tb n rfl
    constructor
    · intro h; exact ⟨_, e, (loop_iff turn_iff).1 h⟩
    · rintro ⟨z, g, h⟩
      cases gives_one g e
      exact (loop_iff turn_iff).2 h
  show _ ↔ Gives (loop (depthTurn W) (tb, 0) >>= fun n => skip_ W limit tb n >>= fun t => loop (turn_ W d f) (t, none, 0)) s y
  rw [gives_bind]
  constructor
  · rintro ⟨n, a, b, h⟩
    exact ⟨_, depth_ends n tb 0 ⟨a, b⟩, by rw [Nat.zero_add]; exact (rest n).1 h⟩
  · rintro ⟨z, ⟨m, g⟩, h⟩
    obtain ⟨n, ⟨a, b⟩, rfl⟩ := depth_run m tb 0 z g
    have h : Gives (skip_ W limit tb (0 + n : Nat) >>= fun t => loop (turn_ W d f) (t, none, 0)) s y := h
    rw [Nat.zero_add] at h
    exact ⟨n, a, b, (rest n).2 h⟩
theorem print_iff {d : Nat} {v : Option O} {hd : String} {f : O} {y : R O S Int} : PrintAt W d v hd f s y ↔ Gives (print_ W d v hd f) s y := by
  cases v with
  | none => exact (opt_none rfl).trans ok
  | some v =>
    refine (opt_some rfl).trans (w1 ?_)
    have go (limit : Int) (s : St O S) : (Call (W.writeStr f hd s) (Is y (-1)) fun _ s => Behind (InternalAt W d (some v) f limit s) y fun r s => (r < 0 → Is y (-1) s) ∧ (¬r < 0 → Is y 0 s)) ↔
        Gives (call_ (W.writeStr f hd) >>= fun r => match r with
          | none => pure (-1)
          | some _ => printInternal_ W d (some v) f limit >>= fun r => if r < 0 then pure (-1) else pure 0) s y :=
      call_iff (fun _ => ok) fun _ _ => beh (fun _ => internal_iff) fun _ _ => if_iff ok ok
    refine bf' (beh (fun _ => Exs.law.badCallAt _ _ _ _ _) fun _ _ => ok) (call_iff (fun _ => ok) fun l s => ?_)
    cases l with
    | none => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ (go _ _)
    | some l =>
      refine Iff.trans ⟨fun g => g.2 l rfl, fun g => ⟨nofun, fun x e => by cases e; exact g⟩⟩ (w1 (bf' (go _ _) ?_))
      show _ ↔ Gives (if 2 ^ 63 - 1 < W.value l s then _ else if (if W.value l s < -2 ^ 63 then -1 else W.value l s) ≤ 0 then _ else _) s y
      by_cases a : 2 ^ 63 - 1 < W.value l s
      · rw [if_pos a]
        exact Iff.trans ⟨fun g => g.2.2 (by omega), fun g => ⟨fun h => by omega, fun _ h => by omega, fun _ => g⟩⟩ (go _ _)
      · rw [if_neg a]
        by_cases b : W.value l s ≤ 0
        · rw [if_pos (by split <;> omega)]
          exact Iff.trans ⟨fun g => g.1 b, fun g => ⟨fun _ => g, fun h => by omega, fun h => by omega⟩⟩ ok
        · rw [if_neg (by split <;> omega)]
          exact Iff.trans ⟨fun g => g.2.1 (by omega) (by omega), fun g => ⟨fun h => absurd h b, fun _ _ => g, fun h => by omega⟩⟩ (go _ _)
end

theorem law : Law fns where
  findSource _ _ _ _ _ := find_iff
  writeIndent _ _ _ _ _ := indent_iff
  display _ _ _ _ _ _ _ _ _ := display_iff
  ignore _ _ _ _ := ignore_iff
  displayLine _ _ _ _ _ _ _ _ := line_iff
  repeated _ _ _ _ _ := repeat_iff
  printInternal _ _ _ _ _ _ _ := internal_iff
  print _ _ _ _ _ _ _ := print_iff
  printTb _ _ _ _ _ _ := print_iff
end PyLean.CoreLibs.Tbp
