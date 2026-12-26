import PyLean.TextLibs.DifflibRatio

/-!
`quick_ratio` (`Lib/difflib.py:623-650`) for any elements, step by step, and in closed form for elements that a `dict` tells
apart by `is` or by `==`, such as `float('nan')`, which does not equal itself.
-/

namespace PyLean.TextLibs.Difflib

open PyLean PyLean.Binary64

variable {α : Type}

/-! ### Any elements -/

/-- `m` is `fullbcount` after the elements of a list, `:635-636`: each gets the count that `get(elt, 0)` finds plus 1. -/
inductive Tallied (o : Ops α) : List α → DictO α Nat → Prop
  | nil : Tallied o [] []
  | snoc {p : List α} {m m' : DictO α Nat} {x : α} {h : Nat} : Tallied o p m → o.dictHash x = .ok h →
      dput o x h (fun v => v.getD 0 + 1) m = .ok m' → Tallied o (p ++ [x]) m'

/-- `fullbcount.get(x, 0)` raises `e`. -/
def TallyFails (o : Ops α) (m : DictO α Nat) (x : α) (e : PyExc) : Prop :=
  o.dictHash x = .error e ∨ ∃ h, o.dictHash x = .ok h ∧ dget o x h m = .error e

/-- `numb`, `:643-646`: what `avail` has for `x`, else what `fullbcount` has, else 0. -/
def Left (o : Ops α) (full : DictO α Nat) (avail : DictO α Int) (x : α) (h : Nat) (n : Int) : Prop :=
  dget o x h avail = .ok (some n) ∨ dget o x h avail = .ok none ∧ ∃ c, dget o x h full = .ok c ∧ n = (c.getD 0 : Nat)

/-- After the elements of a list, `:642-649`, `avail` is this and `matches` is `m`: each element finds `numb`, leaves one less and
is a match when `numb > 0`. -/
inductive Spent (o : Ops α) (full : DictO α Nat) : List α → DictO α Int → Nat → Prop
  | nil : Spent o full [] [] 0
  | snoc {p : List α} {v v' : DictO α Int} {m : Nat} {x : α} {h : Nat} {n : Int} : Spent o full p v m → o.dictHash x = .ok h →
      Left o full v x h n → dput o x h (fun _ => n - 1) v = .ok v' → Spent o full (p ++ [x]) v' (if n > 0 then m + 1 else m)

/-- The first lookup of `x` that raises, in `avail` or then in `fullbcount`, raises `e`. -/
def SpendFails (o : Ops α) (full : DictO α Nat) (v : DictO α Int) (x : α) (e : PyExc) : Prop :=
  o.dictHash x = .error e ∨ ∃ h, o.dictHash x = .ok h ∧
    (dget o x h v = .error e ∨ dget o x h v = .ok none ∧ dget o x h full = .error e)

/-- `f` is `quick_ratio`, for any elements. With counts in `fullbcount`: the matches that `Spent` counts and both lengths go to
`_calculate_ratio`; or the first element of `a` whose lookup raises decides. Without: `b` is counted first and the counts stay;
or the first element of `b` whose lookup raises decides, and the counts so far stay. -/
def QuickAnyIs (f : ∀ {α : Type}, Ops α → SMO α → SMO α × Py F64) : Prop :=
  ∀ (α : Type) (o : Ops α) (s : SMO α),
    (∀ full, s.fullb = some full →
      (∀ v m, Spent o full s.a v m → f o s = (s, calcRatioPy (m : Nat) (s.a.length + s.b.length : Nat))) ∧
      ∀ p x rest v m e, s.a = p ++ x :: rest → Spent o full p v m → SpendFails o full v x e → f o s = (s, .error e)) ∧
    (s.fullb = none →
      (∀ full, Tallied o s.b full → f o s = f o { s with fullb := some full }) ∧
      ∀ p x rest m e, s.b = p ++ x :: rest → Tallied o p m → TallyFails o m x e → f o s = ({ s with fullb := some m }, .error e))

theorem dput_of_dget (o : Ops α) {V : Type} (x : α) (h : Nat) (f : Option V → V) : ∀ m : DictO α V, match dget o x h m with
    | .error e => dput o x h f m = .error e
    | .ok _ => ∃ m', dput o x h f m = .ok m' := by
  intro m
  induction m with
  | nil => exact ⟨_, rfl⟩
  | cons e r ih =>
    obtain ⟨k, hk, v⟩ := e
    simp only [dget, dput]
    cases keyIs o k hk x h with
    | error e => rfl
    | ok b =>
      cases b with
      | true => exact ⟨_, rfl⟩
      | false =>
        simp only
        cases hd : dget o x h r with
        | error e => rw [hd] at ih; simp only at ih ⊢; rw [ih]
        | ok c =>
          rw [hd] at ih
          obtain ⟨m', hm⟩ := ih
          exact ⟨_, by rw [hm]⟩

theorem countO_append (o : Ops α) (q : List α) : ∀ (p : List α) (m m' : DictO α Nat), countO o p m = (m', .ok ()) →
    countO o (p ++ q) m = countO o q m' := by
  intro p
  induction p with
  | nil => intro m m' h; simp only [countO, Prod.mk.injEq, and_true] at h; rw [h]; rfl
  | cons x r ih =>
    intro m m' h
    simp only [List.cons_append, countO] at h ⊢
    split at h
    · simp at h
    · split at h
      · simp at h
      · exact ih _ _ h

theorem tallied_count {o : Ops α} {p : List α} {m : DictO α Nat} (h : Tallied o p m) : countO o p [] = (m, .ok ()) := by
  induction h with
  | nil => rfl
  | snoc _ h1 h2 ih => rw [countO_append o _ _ _ _ ih]; simp only [countO, h1, h2]

theorem tally_fails {o : Ops α} {p rest : List α} {m : DictO α Nat} {x : α} {e : PyExc} (h : Tallied o p m)
    (hf : TallyFails o m x e) : countO o (p ++ x :: rest) [] = (m, .error e) := by
  rw [countO_append o _ _ _ _ (tallied_count h)]
  rcases hf with hf | ⟨k, h1, h2⟩
  · simp only [countO, hf]
  · have := dput_of_dget o x k (fun v => v.getD 0 + 1) m
    rw [h2] at this
    simp only [countO, h1, this]

theorem spent_quick {o : Ops α} {full : DictO α Nat} {p : List α} {v : DictO α Int} {m : Nat} (h : Spent o full p v m) :
    ∀ rest, quickO o full (p ++ rest) [] 0 = quickO o full rest v m := by
  induction h with
  | nil => intro rest; rfl
  | snoc _ h1 h2 h3 ih =>
    intro rest
    rw [List.append_assoc, ih]
    rcases h2 with h2 | ⟨h2, c, h4, rfl⟩
    · simp only [List.singleton_append, quickO, h1, h2, h3]
    · simp only [List.singleton_append, quickO, h1, h2, h4, h3]

theorem spend_fails {o : Ops α} {full : DictO α Nat} {p rest : List α} {v : DictO α Int} {m : Nat} {x : α} {e : PyExc}
    (h : Spent o full p v m) (hf : SpendFails o full v x e) : quickO o full (p ++ x :: rest) [] 0 = .error e := by
  rw [spent_quick h]
  rcases hf with hf | ⟨k, h1, h2 | ⟨h2, h3⟩⟩
  · simp only [quickO, hf]
  · simp only [quickO, h1, h2]
  · simp only [quickO, h1, h2, h3]

def QuickAny : Prop := QuickAnyIs quickM
theorem quickAny_proven : QuickAny := by
  intro α o s
  constructor
  · intro full hs
    have hself : { s with fullb := some full } = s := by rw [← hs]
    constructor
    · intro v m h
      have := spent_quick h []
      rw [List.append_nil] at this
      simp only [quickM, quickPairO, hs, this, quickO, hself]
    · intro p x rest v m e ha h hf
      have := spend_fails (rest := rest) h hf
      rw [← ha] at this
      simp only [quickM, quickPairO, hs, this, hself]
  · intro hs
    constructor
    · intro full h
      simp only [quickM, quickPairO, hs, tallied_count h]
    · intro p x rest m e hb h hf
      have := tally_fails (rest := rest) h hf
      rw [← hb] at this
      simp only [quickM, quickPairO, hs, this]

/-- Every list is counted, or a first element of it raises. -/
theorem tally_or (o : Ops α) : ∀ n, ∀ l : List α, l.length = n → (∃ m, Tallied o l m) ∨
    ∃ p x rest m e, l = p ++ x :: rest ∧ Tallied o p m ∧ TallyFails o m x e := by
  intro n
  induction n with
  | zero => intro l hl; rw [List.length_eq_zero_iff.mp hl]; exact .inl ⟨_, .nil⟩
  | succ n ih =>
    intro l hl
    rcases List.eq_nil_or_concat l with rfl | ⟨q, x, rfl⟩
    · simp at hl
    · simp only [List.concat_eq_append] at *
      rcases ih q (by simpa using hl) with ⟨m, h⟩ | ⟨p, y, rest, m, e, rfl, h, hf⟩
      · cases hx : o.dictHash x with
        | error e => exact .inr ⟨q, x, [], m, e, rfl, h, .inl hx⟩
        | ok k =>
          have hd := dput_of_dget o x k (fun v => v.getD 0 + 1) m
          cases hg : dget o x k m with
          | error e => exact .inr ⟨q, x, [], m, e, rfl, h, .inr ⟨k, hx, hg⟩⟩
          | ok c => rw [hg] at hd; obtain ⟨m', hd⟩ := hd; exact .inl ⟨m', .snoc h hx hd⟩
      · exact .inr ⟨p, y, rest ++ [x], m, e, by simp, h, hf⟩

theorem spend_or (o : Ops α) (full : DictO α Nat) : ∀ n, ∀ l : List α, l.length = n → (∃ v m, Spent o full l v m) ∨
    ∃ p x rest v m e, l = p ++ x :: rest ∧ Spent o full p v m ∧ SpendFails o full v x e := by
  intro n
  induction n with
  | zero => intro l hl; rw [List.length_eq_zero_iff.mp hl]; exact .inl ⟨_, _, .nil⟩
  | succ n ih =>
    intro l hl
    rcases List.eq_nil_or_concat l with rfl | ⟨q, x, rfl⟩
    · simp at hl
    · simp only [List.concat_eq_append] at *
      rcases ih q (by simpa using hl) with ⟨v, m, h⟩ | ⟨p, y, rest, v, m, e, rfl, h, hf⟩
      · cases hx : o.dictHash x with
        | error e => exact .inr ⟨q, x, [], v, m, e, rfl, h, .inl hx⟩
        | ok k =>
          cases hg : dget o x k v with
          | error e => exact .inr ⟨q, x, [], v, m, e, rfl, h, .inr ⟨k, hx, .inl hg⟩⟩
          | ok c =>
            have put : ∀ f, ∃ v', dput o x k f v = .ok v' := by
              intro f
              have := dput_of_dget o x k f v
              rw [hg] at this
              exact this
            cases c with
            | some n =>
              obtain ⟨v', hp⟩ := put fun _ => n - 1
              exact .inl ⟨v', _, .snoc h hx (.inl hg) hp⟩
            | none =>
              cases hc : dget o x k full with
              | error e => exact .inr ⟨q, x, [], v, m, e, rfl, h, .inr ⟨k, hx, .inr ⟨hg, hc⟩⟩⟩
              | ok c =>
                obtain ⟨v', hp⟩ := put fun _ => ((c.getD 0 : Nat) : Int) - 1
                exact .inl ⟨v', _, .snoc h hx (.inr ⟨hg, c, hc, rfl⟩) hp⟩
      · exact .inr ⟨p, y, rest ++ [x], v, m, e, by simp, h, hf⟩

/-- One function satisfies `QuickAnyIs`. -/
theorem quickAny_unique {f : ∀ {α : Type}, Ops α → SMO α → SMO α × Py F64} (h : QuickAnyIs f) (o : Ops α) (s : SMO α) :
    f o s = quickM o s := by
  have key : ∀ (s : SMO α) full, s.fullb = some full → f o s = quickM o s := by
    intro s full hs
    have h1 := (h α o s).1 full hs
    have h2 := (quickAny_proven α o s).1 full hs
    rcases spend_or o full _ s.a rfl with ⟨v, m, g⟩ | ⟨p, x, rest, v, m, e, g1, g2, g3⟩
    · exact (h1.1 v m g).trans (h2.1 v m g).symm
    · exact (h1.2 p x rest v m e g1 g2 g3).trans (h2.2 p x rest v m e g1 g2 g3).symm
  cases hs : s.fullb with
  | some full => exact key s full hs
  | none =>
    have h1 := (h α o s).2 hs
    have h2 := (quickAny_proven α o s).2 hs
    rcases tally_or o _ s.b rfl with ⟨m, g⟩ | ⟨p, x, rest, m, e, g1, g2, g3⟩
    · exact (h1.1 m g).trans ((key _ m rfl).trans (h2.1 m g).symm)
    · exact (h1.2 p x rest m e g1 g2 g3).trans (h2.2 p x rest m e g1 g2 g3).symm

/-! ### Elements that need not equal themselves -/

/-- The elements as a `dict` compares its keys: `x is y`, or `x == y` for equal hashes. So `float('nan')` is the same key as itself,
and another one than any other NaN. -/
def keyOps (o : Ops α) : Ops α := { o with eq := fun x y => keyIs o x (hashOf o x) y (hashOf o y) }

/-- `quick_ratio()` on a matcher with no counts yet, or with those of `b`, for elements that are hashable and that `is` or `==`
sorts into classes, none of them asked to equal itself: twice the size of the intersection of `a` and `b` as multisets of
`dict` keys, over both lengths. Lawful elements are the case in which `==` alone does that. -/
def QuickKeys : Prop :=
  ∀ (α : Type) (o : Ops α) (s : SMO α), Lawful (keyOps o) (s.a ++ s.b) →
    s.fullb = none ∨ s.fullb = some (counts (keyOps o) s.b) →
    quickM o s = ({ s with fullb := some (counts (keyOps o) s.b) },
      calcRatioPy (common (keyOps o) s.a s.b : Nat) (s.a.length + s.b.length : Nat))

/-- The stored hashes are those of the keys. -/
def Stored (o : Ops α) {V : Type} (m : DictO α V) : Prop := ∀ e ∈ m, o.hash e.1 = .ok e.2.1

theorem keyIs_keyOps {o : Ops α} {k x : α} {h hx : Nat} (h1 : o.hash k = .ok h) (h2 : o.hash x = .ok hx) :
    keyIs (keyOps o) k h x hx = keyIs o k h x hx := by
  simp only [keyIs, keyOps, hashOf_eq h1, hashOf_eq h2]
  cases o.same k x <;> by_cases hh : h = hx <;> simp [hh]

theorem dget_keyOps {o : Ops α} {V : Type} {x : α} {hx : Nat} (h : o.hash x = .ok hx) : ∀ m : DictO α V, Stored o m →
    dget (keyOps o) x hx m = dget o x hx m := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons e r ih =>
    intro hm
    obtain ⟨k, hk, v⟩ := e
    have h1 : o.hash k = .ok hk := hm (k, hk, v) (by simp)
    simp only [dget, keyIs_keyOps h1 h, ih fun e he => hm e (by simp [he])]

theorem dput_keyOps {o : Ops α} {V : Type} {x : α} {hx : Nat} (h : o.hash x = .ok hx) (f : Option V → V) : ∀ m : DictO α V, Stored o m →
    dput (keyOps o) x hx f m = dput o x hx f m ∧ ∀ m', dput o x hx f m = .ok m' → Stored o m' := by
  intro m
  induction m with
  | nil =>
    intro _
    refine ⟨rfl, fun m' hm => ?_⟩
    simp only [dput, Except.ok.injEq] at hm
    subst hm
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact h
  | cons e r ih =>
    intro hm
    obtain ⟨k, hk, v⟩ := e
    have h1 : o.hash k = .ok hk := hm (k, hk, v) (by simp)
    have hr : Stored o r := fun e he => hm e (by simp [he])
    obtain ⟨i1, i2⟩ := ih hr
    refine ⟨by simp only [dput, keyIs_keyOps h1 h, i1], fun m' hd => ?_⟩
    simp only [dput] at hd
    split at hd
    · cases hd
    · simp only [Except.ok.injEq] at hd
      subst hd
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact h1
      · exact hr e he
    · split at hd
      · cases hd
      · rename_i m1 h2
        simp only [Except.ok.injEq] at hd
        subst hd
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact h1
        · exact i2 m1 h2 e he

theorem hash_of_dict {o : Ops α} {x : α} {h : Nat} (e : o.dictHash x = .ok h) : o.hash x = .ok h := by
  simp only [Ops.dictHash] at e
  split at e
  · rename_i e1; rw [e1]; exact e
  · cases e

theorem countO_keyOps (o : Ops α) : ∀ (l : List α) (m : DictO α Nat), Stored o m →
    countO (keyOps o) l m = countO o l m := by
  intro l
  induction l with
  | nil => intro m _; rfl
  | cons x r ih =>
    intro m hm
    have hk : (keyOps o).dictHash x = o.dictHash x := rfl
    simp only [countO, hk]
    cases hx : o.dictHash x with
    | error e => rfl
    | ok h =>
      obtain ⟨h1, h2⟩ := dput_keyOps (hash_of_dict hx) (fun v => v.getD 0 + 1) m hm
      simp only [h1]
      cases hd : dput o x h (fun v => v.getD 0 + 1) m with
      | error e => rfl
      | ok m' => exact ih m' (h2 m' hd)

theorem quickO_keyOps (o : Ops α) (full : DictO α Nat) (hf : Stored o full) : ∀ (l : List α) (v : DictO α Int) (m : Nat), Stored o v →
    quickO (keyOps o) full l v m = quickO o full l v m := by
  intro l
  induction l with
  | nil => intro v m _; rfl
  | cons x r ih =>
    intro v m hv
    have hk : (keyOps o).dictHash x = o.dictHash x := rfl
    simp only [quickO, hk]
    cases hx : o.dictHash x with
    | error e => rfl
    | ok h =>
      have hh := hash_of_dict hx
      simp only [dget_keyOps hh v hv, dget_keyOps hh full hf]
      split
      · rfl
      · rename_i n _
        obtain ⟨h1, h2⟩ := dput_keyOps hh (fun _ => n - 1) v hv
        simp only [h1]
        cases hd : dput o x h (fun _ => n - 1) v with
        | error e => rfl
        | ok v' => exact ih v' _ (h2 v' hd)

theorem quickKeys_proven : QuickKeys := by
  intro α o s L hs
  have hb : ∀ x ∈ s.b, x ∈ s.a ++ s.b := fun x hx => by simp [hx]
  have hc : Stored o (counts (keyOps o) s.b) := by
    intro e he
    simp only [counts, tab, List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact hash_of L (hb x (mem_distinct _ _ x hx))
  have hself : ({ s with fullb := some (counts (keyOps o) s.b) } : SMO α).fullb = some (counts (keyOps o) s.b) := rfl
  have h1 := ((quickBody_proven α (keyOps o) s).1 s.b (hs.elim (fun h => .inr ⟨h, rfl⟩) .inl)).1 L
  rw [← h1]
  have hn : Stored o ([] : DictO α Nat) := fun e he => by simp at he
  have hn' : Stored o ([] : DictO α Int) := fun e he => by simp at he
  rcases hs with hs | hs
  · have g := count_run L s.b.length s.b rfl hb []
    rw [List.append_nil] at g
    have g2 : countO o s.b [] = (counts (keyOps o) s.b, .ok ()) := by rw [← countO_keyOps o s.b [] hn, g]; rfl
    simp only [quickM, quickPairO, hs, g2, countO_keyOps o s.b [] hn, quickO_keyOps o _ hc s.a [] 0 hn']
  · simp only [quickM, quickPairO, hs, quickO_keyOps o _ hc s.a [] 0 hn']

end PyLean.TextLibs.Difflib
