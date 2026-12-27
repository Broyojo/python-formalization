import PyLean.TextLibs.Lh.SizeRun

/-! What is in the files of a `RotatingFileHandler` after any sequence of records -/

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg

/-- The records go to `emit` one after the other; the outcome of the first that raises. -/
def emitAll (W : World Dir X) : List Rc → M Dir X Unit
  | [] => pure ()
  | r :: l => do rotBaseEmit W (.o 0, .rc r); emitAll W l
/-- The handler begins with no file (`delay=True`) or with an empty one that is open. -/
def Dir.begin (d : Bool) : Dir := if d then {} else { file := fun i => if i = 0 then some [] else none, opened := true }
def filesOf (m c : Nat) (l : List Rc) : List (List Rc) := l.foldl (emitL m c) []

theorem emitL_length (m c : Nat) (l : List (List Rc)) (r : Rc) (h : l.length ≤ c + 1) : (emitL m c l r).length ≤ c + 1 := by
  cases l with
  | nil => simp [emitL]
  | cons x t => rw [emitL_cons]; split <;> simp_all <;> omega
theorem emitL_ne (m c : Nat) (l : List (List Rc)) (r : Rc) : emitL m c l r ≠ [] := by
  cases l with
  | nil => simp [emitL]
  | cons x t => rw [emitL_cons]; split <;> simp
/-- The mirrored bodies compute `filesOf`. -/
theorem emitAll_run (m c : Nat) (d : Bool) (n : Nat) (hc : 0 < c) (hn : c ≤ n) : ∀ (rs : List Rc) (l : List (List Rc)) (s : Dir), s.has l → (s.opened = true → l ≠ []) → l.length ≤ c + 1 →
    ∃ s', emitAll (dirW2 m c d n) rs s = (.ok (), s') ∧ s'.has (rs.foldl (emitL m c) l)
  | [], l, s, h, _, _ => ⟨s, rfl, h⟩
  | r :: rs, l, s, h, ho, hl => by
    obtain ⟨s1, e1, h1, _⟩ := emit_run m c d n s l r hc hn h ho hl
    obtain ⟨s2, e2, h2⟩ := emitAll_run m c d n hc hn rs _ s1 h1 (fun _ => emitL_ne m c l r) (emitL_length m c l r hl)
    refine ⟨s2, ?_, h2⟩
    unfold emitAll; rw [CoreLibs.Cli.bind_run, e1]; exact e2

/-- The invariant of the files `l`, the open one first, after the records `rs` -/
structure Good (m c : Nat) (l : List (List Rc)) (rs : List Rc) : Prop where
  some_ : ∀ x ∈ l, x ≠ []
  few : l.length ≤ c + 1
  last : ∃ gone, rs = gone ++ l.reverse.flatten
  all : l.length ≤ c → rs = l.reverse.flatten
  size : 0 < m → ∀ x ∈ l, x.length = 1 ∨ ∃ y r, x = y ++ [r] ∧ total y + r.chars < m
theorem good_step {m c : Nat} {l : List (List Rc)} {rs : List Rc} (r : Rc) (hc : 0 < c) (h : Good m c l rs) (hb : ∀ q ∈ rs, 0 < q.bytes) : Good m c (emitL m c l r) (rs ++ [r]) := by
  cases l with
  | nil =>
    obtain ⟨a, b, e, d, f⟩ := h
    have := d (by simp); simp at this; subst this
    refine ⟨by simp [emitL], by simp [emitL], ⟨[], by simp [emitL]⟩, fun _ => by simp [emitL], fun _ x hx => ?_⟩
    simp [emitL] at hx; subst hx; exact .inl rfl
  | cons x t =>
    have few' := emitL_length m c (x :: t) r h.few
    obtain ⟨a, b, ⟨g, e⟩, d, f⟩ := h
    rw [emitL_cons] at few' ⊢
    by_cases p : 0 < m ∧ total x ≠ 0 ∧ m ≤ total x + r.chars
    · rw [if_pos p] at few' ⊢
      refine ⟨?_, few', ?_, ?_, ?_⟩
      · intro y hy; rcases List.mem_cons.1 hy with rfl | hy
        · simp
        · exact a y (List.mem_of_mem_take hy)
      · refine ⟨g ++ ((x :: t).drop c).reverse.flatten, ?_⟩
        rw [e]
        have : (x :: t).reverse.flatten = ((x :: t).drop c).reverse.flatten ++ ((x :: t).take c).reverse.flatten := by
          rw [← List.flatten_append, ← List.reverse_append, List.take_append_drop]
        rw [this]; simp [List.append_assoc]
      · intro hl
        have : (x :: t).length ≤ c := by simp only [List.length_cons, List.length_take] at hl ⊢; omega
        rw [d this, List.take_of_length_le this]; simp
      · intro hm y hy; rcases List.mem_cons.1 hy with rfl | hy
        · exact .inl rfl
        · exact f hm y (List.mem_of_mem_take hy)
    · rw [if_neg p] at few' ⊢
      refine ⟨?_, few', ⟨g, by rw [e]; simp⟩, fun hl => ?_, fun hm y hy => ?_⟩
      · intro y hy; rcases List.mem_cons.1 hy with rfl | hy
        · simp
        · exact a y (List.mem_cons_of_mem _ hy)
      · rw [d (by simpa using hl)]; simp
      · rcases List.mem_cons.1 hy with rfl | hy
        · refine .inr ⟨x, r, rfl, ?_⟩
          have : total x ≠ 0 := by
            obtain ⟨q, x', rfl⟩ := List.exists_cons_of_ne_nil (a x (by simp))
            have := hb q (by rw [e]; simp)
            simp [total]; omega
          rcases Nat.lt_or_ge (total x + r.chars) m with h | h
          · exact h
          · exact absurd ⟨hm, this, h⟩ p
        · exact f hm y (List.mem_cons_of_mem _ hy)
theorem good_all (m c : Nat) (hc : 0 < c) : ∀ (rs l0 : List Rc) (l : List (List Rc)), Good m c l l0 → (∀ q ∈ l0 ++ rs, 0 < q.bytes) → Good m c (rs.foldl (emitL m c) l) (l0 ++ rs)
  | [], l0, l, h, _ => by simpa using h
  | r :: rs, l0, l, h, hb => by
    have := good_all m c hc rs (l0 ++ [r]) _ (good_step r hc h fun q hq => hb q (by simp [hq])) (by simpa using hb)
    simpa using this
theorem good_files (m c : Nat) (hc : 0 < c) (rs : List Rc) (hb : ∀ q ∈ rs, 0 < q.bytes) : Good m c (filesOf m c rs) rs := by
  have := good_all m c hc rs [] [] ⟨by simp, by simp, ⟨[], rfl⟩, fun _ => rfl, by simp⟩ (by simpa using hb)
  simpa [filesOf] using this

/-- With `backupCount` over 0, after any records, and for any `maxBytes`, no exception was raised, and: the files are the one without a number and then `.1`, `.2`, ... without a gap, at most `backupCount` with a number; from the highest number down to the open file they hold the last records, each once, whole and in order; as long as
there are fewer than `backupCount` backups, all records. -/
def RotationLaw : Prop := ∀ (m c n : Nat) (d : Bool) (rs : List Rc), 0 < c → c ≤ n → (∀ r ∈ rs, 0 < r.bytes) → ∃ s l, emitAll (dirW2 m c d n) rs (.begin d) = (.ok (), s) ∧ (rs ≠ [] → s.has l) ∧
  l.length ≤ c + 1 ∧ (∃ gone, rs = gone ++ l.reverse.flatten) ∧ (l.length ≤ c → rs = l.reverse.flatten)
theorem run_begin (m c n : Nat) (d : Bool) (rs : List Rc) (hc : 0 < c) (hn : c ≤ n) : ∃ s, emitAll (dirW2 m c d n) rs (.begin d) = (.ok (), s) ∧ (rs ≠ [] → s.has (filesOf m c rs)) := by
  cases rs with
  | nil => exact ⟨_, rfl, fun h => absurd rfl h⟩
  | cons r rs =>
    cases d with
    | true =>
      obtain ⟨s, e, h⟩ := emitAll_run m c true n hc hn (r :: rs) [] (.begin true) (by funext i; simp [Dir.begin]) (by simp [Dir.begin]) (by simp)
      exact ⟨s, e, fun _ => h⟩
    | false =>
      obtain ⟨s, e, h⟩ := emitAll_run m c false n hc hn (r :: rs) [[]] (.begin false) (by funext i; cases i <;> simp [Dir.begin]) (by simp) (by simp)
      refine ⟨s, e, fun _ => ?_⟩
      have : emitL m c [[]] r = emitL m c [] r := by rw [emitL_cons, if_neg (by simp [total])]; rfl
      unfold filesOf; rw [List.foldl_cons, ← this]; exact h
theorem rotationLaw_proven : RotationLaw := fun m c n d rs hc hn hb => by
  obtain ⟨s, e, h⟩ := run_begin m c n d rs hc hn
  obtain ⟨_, b, g, a, _⟩ := good_files m c hc rs hb
  exact ⟨s, _, e, h, b, g, a⟩
/-- For texts with one byte for each character: a file is smaller than `maxBytes`, or has one record alone. -/
def SizeLaw : Prop := ∀ (m c n : Nat) (d : Bool) (rs : List Rc), 0 < c → c ≤ n → 0 < m → (∀ r ∈ rs, 0 < r.bytes ∧ r.chars = r.bytes) → ∃ s, emitAll (dirW2 m c d n) rs (.begin d) = (.ok (), s) ∧
  (rs ≠ [] → ∀ i x, s.file i = some x → total x < m ∨ x.length = 1)
theorem sizeLaw_proven : SizeLaw := fun m c n d rs hc hn hm hb => by
  obtain ⟨s, e, h⟩ := run_begin m c n d rs hc hn
  have G := good_files m c hc rs fun r hr => (hb r hr).1
  refine ⟨s, e, fun hr i x hx => ?_⟩
  rw [h hr] at hx
  have mem := List.mem_of_getElem? hx
  rcases G.size hm x mem with h1 | ⟨y, r, rfl, hy⟩
  · exact .inr h1
  · refine .inl ?_
    obtain ⟨g, e⟩ := G.last
    have : r ∈ rs := by rw [e]; simp only [List.mem_append, List.mem_flatten, List.mem_reverse]; exact .inr ⟨_, mem, by simp⟩
    have := (hb r this).2
    simp only [total, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hy ⊢; omega
/-- The same without that condition: the size of each file is at most `maxBytes`, or it has one record alone. -/
def SizeLawBytes : Prop := ∀ (m c n : Nat) (d : Bool) (rs : List Rc), 0 < c → c ≤ n → 0 < m → (∀ r ∈ rs, 0 < r.chars ∧ r.chars ≤ r.bytes) → ∃ s, emitAll (dirW2 m c d n) rs (.begin d) = (.ok (), s) ∧
  (rs ≠ [] → ∀ i x, s.file i = some x → total x ≤ m ∨ x.length = 1)
/-- `abc` and then `ééé`, with `maxBytes=10`: 4 bytes and 4 characters are 8, so the second record goes to the same file, which has 11 bytes then. -/
theorem sizeLawBytes_refuted : ¬SizeLawBytes := fun H => by
  obtain ⟨s, e, h⟩ := H 10 1 1 false [⟨1, 4, 4⟩, ⟨2, 4, 7⟩] (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s', e', h'⟩ := run_begin 10 1 1 false [⟨1, 4, 4⟩, ⟨2, 4, 7⟩] (by decide) (by decide)
  rw [e] at e'; cases e'
  have := h (by simp) 0 [⟨1, 4, 4⟩, ⟨2, 4, 7⟩] (by rw [h' (by simp)]; rfl)
  revert this; decide
end PyLean.TextLibs.Lh
