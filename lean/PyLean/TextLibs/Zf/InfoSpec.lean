import PyLean.TextLibs.Zf.Info

/-! What the functions of Info.lean do, one by one. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_)

/-! ### Extra fields -/

/-- The bytes and the id are kept as they are given, and a second `__init__` changes only the id. -/
def ExtraSpec (new : B → Option Int → Extra) (init : Extra → B → Option Int → Extra) : Prop := (∀ v i, new v i = ⟨v, i⟩) ∧ ∀ x v i, init x v i = ⟨x.val, i⟩
theorem extraSpec_proven : ExtraSpec mkExtra extraInit := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
/-- Under four bytes are an item without an id, and nothing is left. Else the first two bytes are the id and the next two the length of the data; the item ends with the data, or with the bytes if there are fewer. -/
def ReadOneSpec (f : B → Extra × B) : Prop := (∀ raw : B, raw.length < 4 → f raw = (⟨raw, none⟩, [])) ∧
  ∀ a b c d r, f (a :: b :: c :: d :: r) = (⟨a :: b :: c :: d :: r.take (c + 256 * d), some ((a + 256 * b : Nat) : Int)⟩, r.drop (c + 256 * d))
theorem unle2 (a b : Nat) : unle [a, b] = a + 256 * b := by simp [unle]
theorem readOne_proven : ReadOneSpec readOne := by
  refine ⟨fun raw h => ?_, fun a b c d r => ?_⟩
  · have h4 : (raw.take 4).length ≠ 4 := by rw [List.length_take]; omega
    simp only [readOne, if_neg h4, mkExtra, extraInit, extraNew, Nat.add_zero]
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
  · have e : (4 + (c + 256 * d)) = (c + 256 * d) + 4 := by omega
    simp [readOne, mkExtra, extraInit, extraNew, unle2, e, List.take_succ_cons, List.drop_succ_cons]
theorem readOne_less (r : B) (h : r ≠ []) : (readOne r).2.length < r.length := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩
  · exact absurd rfl h
  · rw [readOne_proven.1 _ (by simp)]; simp
  · rw [readOne_proven.1 _ (by simp)]; simp
  · rw [readOne_proven.1 _ (by simp)]; simp
  · rw [readOne_proven.2]; simp only [List.length_drop, List.length_cons]; omega
theorem splitN_any : ∀ (n m : Nat) (d : B), d.length ≤ n → d.length ≤ m → splitN n d = splitN m d := by
  intro n
  induction n with
  | zero => intro m d h _; have : d = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h); subst this; cases m <;> rfl
  | succ n ih =>
    intro m d h h'
    by_cases hd : d = []
    · subst hd; cases m <;> rfl
    · have hl := readOne_less d hd
      have : 0 < d.length := List.length_pos_iff.2 hd
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [splitN, if_neg hd]
      rw [ih m _ (by omega) (by omega)]
theorem split_nil : split [] = [] := rfl
theorem split_cons {d : B} (h : d ≠ []) : split d = (readOne d).1 :: split (readOne d).2 := by
  have hl := readOne_less d h
  have : 0 < d.length := List.length_pos_iff.2 h
  obtain ⟨n, hn⟩ : ∃ k, d.length = k + 1 := ⟨d.length - 1, by omega⟩
  unfold split; rw [hn]; simp only [splitN, if_neg h]; rw [splitN_any n _ _ (by omega) (Nat.le_refl _)]
/-- The field `i` with the data `d`: two bytes for each of the id and the length -/
def field (p : Nat × B) : B := le 2 p.1 ++ le 2 p.2.length ++ p.2
def Field (p : Nat × B) : Prop := p.1 < 65536 ∧ p.2.length < 65536
/-- `split` cuts any fields apart; what cannot be a field is one more item: fewer than four bytes without an id, or a field with fewer bytes than its length says, with its id. -/
def SplitSpec (f : B → List Extra) : Prop := ∀ l : List (Nat × B), (∀ p ∈ l, Field p) →
  (∀ t : B, t.length < 4 → f (l.flatMap field ++ t) = l.map (fun p => ⟨field p, some p.1⟩) ++ if t = [] then [] else [⟨t, none⟩]) ∧
  ∀ i n t, i < 65536 → n < 65536 → t.length < n → f (l.flatMap field ++ (le 2 i ++ le 2 n ++ t)) = l.map (fun p => ⟨field p, some p.1⟩) ++ [⟨le 2 i ++ le 2 n ++ t, some i⟩]
theorem le2 (n : Nat) : le 2 n = [n % 256, n / 256 % 256] := rfl
theorem readOne_field (i n : Nat) (hi : i < 65536) (hn : n < 65536) (r : B) : readOne (le 2 i ++ le 2 n ++ r) = (⟨le 2 i ++ le 2 n ++ r.take n, some (i : Int)⟩, r.drop n) := by
  have e1 : n % 256 + 256 * (n / 256 % 256) = n := by omega
  have e2 : i % 256 + 256 * (i / 256 % 256) = i := by omega
  have := readOne_proven.2 (i % 256) (i / 256 % 256) (n % 256) (n / 256 % 256) r
  rw [e1, e2] at this; exact this
theorem split_fields (l : List (Nat × B)) (h : ∀ p ∈ l, Field p) (t : B) : split (l.flatMap field ++ t) = l.map (fun p => (⟨field p, some (p.1 : Int)⟩ : Extra)) ++ split t := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    have e : (p :: l).flatMap field ++ t = le 2 p.1 ++ le 2 p.2.length ++ (p.2 ++ (l.flatMap field ++ t)) := by simp only [List.flatMap_cons, field, List.append_assoc]
    rw [e, split_cons (by rw [le2]; simp), readOne_field _ _ hp.1 hp.2]
    simp only [List.take_left, List.drop_left, List.map_cons, List.cons_append]
    rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]; rfl
theorem split_proven : SplitSpec split := by
  intro l h
  refine ⟨fun t ht => ?_, fun i n t hi hn ht => ?_⟩
  · rw [split_fields l h]; congr 1
    split
    · next e => subst e; rfl
    · next e => rw [split_cons e, readOne_proven.1 t ht]; rfl
  · rw [split_fields l h]; congr 1
    rw [split_cons (by rw [le2]; simp), readOne_field _ _ hi hn, List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]; rfl
/-- `strip` leaves out the fields with these ids, and changes nothing else; less than a header at the end stays. -/
def StripSpec (f : B → List Int → B) : Prop := ∀ (l : List (Nat × B)) (xs : List Int), (∀ p ∈ l, Field p) →
  (∀ t : B, t.length < 4 → f (l.flatMap field ++ t) xs = (l.filter fun p => !xs.contains (p.1 : Int)).flatMap field ++ t) ∧
  ∀ i n t, i < 65536 → n < 65536 → t.length < n → f (l.flatMap field ++ (le 2 i ++ le 2 n ++ t)) xs = (l.filter fun p => !xs.contains (p.1 : Int)).flatMap field ++ if (i : Int) ∈ xs then [] else le 2 i ++ le 2 n ++ t
theorem strip_fields (l : List (Nat × B)) (xs : List Int) (q : List Extra) :
    (((l.map (fun p => (⟨field p, some (p.1 : Int)⟩ : Extra)) ++ q).filter (keep xs)).map (·.val)).flatten =
    (l.filter fun p => !xs.contains (p.1 : Int)).flatMap field ++ ((q.filter (keep xs)).map (·.val)).flatten := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.cons_append, List.filter_cons]
    by_cases c : xs.contains (p.1 : Int) = true
    · simp only [keep, c, Bool.not_true, Bool.false_eq_true, if_false]; exact ih
    · simp only [keep, Bool.eq_false_iff.2 c, Bool.not_false, if_true, List.map_cons, List.flatten_cons, List.flatMap_cons, ih, List.append_assoc]
theorem strip_proven : StripSpec strip := by
  intro l xs h
  refine ⟨fun t ht => ?_, fun i n t hi hn ht => ?_⟩
  · rw [strip, (split_proven l h).1 t ht, strip_fields]; congr 1
    split
    · next e => subst e; rfl
    · exact List.append_nil t
  · rw [strip, (split_proven l h).2 i n t hi hn ht, strip_fields]; congr 1
    by_cases c : (i : Int) ∈ xs
    · simp [keep, c]
    · simp [keep, c]
/-- Every text of bytes is fields and one of the two ends. -/
theorem fields_all : ∀ (n : Nat) (d : B), d.length ≤ n → (∀ x ∈ d, x < 256) → ∃ l : List (Nat × B), (∀ p ∈ l, Field p) ∧
    ((∃ t : B, t.length < 4 ∧ d = l.flatMap field ++ t) ∨ ∃ i n t, i < 65536 ∧ n < 65536 ∧ t.length < n ∧ d = l.flatMap field ++ (le 2 i ++ le 2 n ++ t)) := by
  intro n
  induction n with
  | zero => intro d h _; exact ⟨[], by simp, .inl ⟨d, by omega, rfl⟩⟩
  | succ n ih =>
    intro d h hb
    rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, r⟩⟩⟩⟩
    · exact ⟨[], by simp, .inl ⟨[], by simp, rfl⟩⟩
    · exact ⟨[], by simp, .inl ⟨[a], by simp, rfl⟩⟩
    · exact ⟨[], by simp, .inl ⟨[a, b], by simp, rfl⟩⟩
    · exact ⟨[], by simp, .inl ⟨[a, b, c], by simp, rfl⟩⟩
    · have ha := hb a (by simp); have hb' := hb b (by simp); have hc := hb c (by simp); have he := hb e (by simp)
      have e1 : le 2 (a + 256 * b) = [a, b] := by rw [le2]; congr 1; · omega
                                                  congr 1; omega
      have e2 : le 2 (c + 256 * e) = [c, e] := by rw [le2]; congr 1; · omega
                                                  congr 1; omega
      by_cases hr : r.length < c + 256 * e
      · exact ⟨[], by simp, .inr ⟨a + 256 * b, c + 256 * e, r, by omega, by omega, hr, by rw [e1, e2]; rfl⟩⟩
      · obtain ⟨l, hl, hd⟩ := ih (r.drop (c + 256 * e)) (by simp only [List.length_drop, List.length_cons] at h ⊢; omega) fun x hx => hb x (by have := List.mem_of_mem_drop hx; simp [this])
        have hlen : (r.take (c + 256 * e)).length = c + 256 * e := by rw [List.length_take]; omega
        have hf : a :: b :: c :: e :: r = field (a + 256 * b, r.take (c + 256 * e)) ++ r.drop (c + 256 * e) := by
          simp only [field, hlen, e1, e2, List.append_assoc, List.take_append_drop]; rfl
        refine ⟨(a + 256 * b, r.take (c + 256 * e)) :: l, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
          · exact hl p hp
        · rw [hf]
          rcases hd with ⟨t, ht, hd⟩ | ⟨i, m, t, hi, hm, ht, hd⟩
          · exact .inl ⟨t, ht, by rw [List.flatMap_cons, List.append_assoc, ← hd]⟩
          · exact .inr ⟨i, m, t, hi, hm, ht, by rw [List.flatMap_cons, List.append_assoc, ← hd]⟩

/-! ### Names -/

/-- The text before the first NUL, with a slash for each separator of the platform -/
def SanitizeSpec (f : Os → T → T) : Prop := ∀ o s, f o s = (s.takeWhile (· ≠ 0)).map fun c => if c = o.sep ∨ some c = o.alt then 47 else c
theorem replace_free {a b : Nat} {s : T} (h : ¬(a ≠ b ∧ s.contains a = true)) : s = replaceC a b s := by
  unfold replaceC
  refine (List.map_id' s).symm.trans (List.map_congr_left fun c hc => ?_)
  split
  · next e =>
    subst e
    by_cases hb : c = b
    · exact hb
    · exact absurd ⟨hb, by simpa using hc⟩ h
  · rfl
theorem cutNul : ∀ s : T, beforeNul s = s.takeWhile (· ≠ 0)
  | [] => rfl
  | c :: r => by
    have ih := cutNul r
    unfold beforeNul at ih ⊢
    rw [List.findIdx?_cons, List.takeWhile_cons]
    by_cases h : c = 0
    · subst h; simp
    · simp only [beq_iff_eq, h, if_false, ne_eq, not_false_eq_true, decide_true, if_true]
      rw [← ih]
      cases r.findIdx? (· == 0) <;> simp
theorem ite_replace (a : Nat) (s : T) : (if a ≠ 47 ∧ s.contains a = true then replaceC a 47 s else s) = replaceC a 47 s := by
  split
  · rfl
  · next h => exact replace_free h
theorem sanitize_proven : SanitizeSpec sanitize := by
  intro o s
  simp only [sanitize]
  rw [cutNul, ite_replace]
  rcases o.alt with _ | a
  · simp [replaceC]
  · dsimp only; rw [ite_replace]
    simp only [replaceC, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp, Option.some.injEq]
    by_cases h1 : c = o.sep
    · simp [h1]
    · by_cases h2 : c = a
      · simp [h1, h2, h2 ▸ h1]
      · simp [h1, h2]
/-- A name ends with a slash, or, on a platform with a second separator, with one of the two. -/
def IsDirSpec (f : Os → Info → Bool) : Prop := ∀ o z, f o z = true ↔ ∃ p c, z.name = p ++ [c] ∧ (c = 47 ∨ o.alt ≠ none ∧ (c = o.sep ∨ some c = o.alt))
theorem isDir_proven : IsDirSpec isDir := by
  intro o z
  unfold isDir endsWith
  rcases List.eq_nil_or_concat z.name with h | ⟨p, c, h⟩
  · rw [h]; simp; cases o.alt <;> simp
  · rw [h]
    have key : (∃ q d, p ++ [c] = q ++ [d] ∧ (d = 47 ∨ o.alt ≠ none ∧ (d = o.sep ∨ some d = o.alt))) ↔ (c = 47 ∨ o.alt ≠ none ∧ (c = o.sep ∨ some c = o.alt)) := by
      constructor
      · rintro ⟨q, d, e, hd⟩
        obtain ⟨_, e⟩ := List.append_inj' e rfl
        cases e; exact hd
      · exact fun hc => ⟨p, c, rfl, hc⟩
    rw [List.concat_eq_append, key]
    cases ha : o.alt with
    | none => simp
    | some a => by_cases h47 : c = 47 <;> simp [h47]
end PyLean.TextLibs.Zf
