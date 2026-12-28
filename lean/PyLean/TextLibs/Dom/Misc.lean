import PyLean.TextLibs.Dom.Easy
import PyLean.TextLibs.Dom.Ids

/-! The last small functions: names, lengths and texts, features, copies of a DocumentType, refusals of importNode -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-! ### `_parse_feature_string` (domreg.py:82-99), `_good_enough` (:32-37), `getDOMImplementation` (minidom.py:2020-2027) -/
def dig (t : T) : Bool := match t with | c :: _ => decide (48 ≤ c ∧ c ≤ 57) | [] => false
/-- The loop over the words of the text; `quote` is `repr` of a str. -/
def parseFeatures (quote : T → T) : List T → Except E (List (T × Option T))
  | [] => .ok []
  | f :: r =>
    if dig f = true then .error ⟨"ValueError", [.s (cs "bad feature name: " ++ quote f)]⟩ else
    match r with
    | [] => .ok [(f, none)]
    | v :: r' =>
      if dig v = true then (match parseFeatures quote r' with | .ok l => .ok ((f, some v) :: l) | .error e => .error e)
      else (match parseFeatures quote (v :: r') with | .ok l => .ok ((f, none) :: l) | .error e => .error e)
/-- The words of the pairs, in order -/
def words (l : List (T × Option T)) : List T := l.flatMap fun p => p.1 :: p.2.toList
/-- When it returns, the pairs give back the words, the first text of a pair does not begin with a digit and the second does; it returns unless the first word, or the word after a version, begins with a digit, and the error names the first such word. -/
def FeaturesLaw : Prop := ∀ (quote : T → T) (ws : List T),
  (∀ l, parseFeatures quote ws = .ok l ↔ words l = ws ∧ ∀ p ∈ l, dig p.1 = false ∧ ∀ v, p.2 = some v → dig v = true) ∧
  (∀ e, parseFeatures quote ws = .error e ↔ ∃ l f r, ws = words l ++ f :: r ∧ dig f = true ∧ (∀ p ∈ l, dig p.1 = false ∧ ∀ v, p.2 = some v → dig v = true) ∧ (∀ p, l.getLast? = some p → p.2 ≠ none) ∧ e = ⟨"ValueError", [.s (cs "bad feature name: " ++ quote f)]⟩)
def Fine (l : List (T × Option T)) : Prop := ∀ p ∈ l, dig p.1 = false ∧ ∀ v, p.2 = some v → dig v = true
theorem fine_cons {p : T × Option T} {l : List (T × Option T)} : Fine (p :: l) ↔ (dig p.1 = false ∧ ∀ v, p.2 = some v → dig v = true) ∧ Fine l := by unfold Fine; simp
theorem parse_ok (quote : T → T) : ∀ (l : List (T × Option T)), Fine l → parseFeatures quote (words l) = .ok l := by
  intro l
  induction l with
  | nil => intro _; unfold parseFeatures; rfl
  | cons p l ih =>
    intro hf
    obtain ⟨⟨h1, h2⟩, h3⟩ := fine_cons.1 hf
    obtain ⟨f, v⟩ := p
    have i := ih h3
    cases v with
    | some v =>
      show parseFeatures quote (f :: v :: words l) = _
      rw [parseFeatures]; simp only [show dig f = false from h1, h2 v rfl, if_true, Bool.false_eq_true, if_false, i]
    | none =>
      show parseFeatures quote (f :: words l) = _
      cases l with
      | nil => simp only [words, List.flatMap_nil, parseFeatures, show dig f = false from h1, Bool.false_eq_true, if_false]
      | cons q l =>
        have hq : dig q.1 = false := (fine_cons.1 h3).1.1
        have e1 : words (q :: l) = q.1 :: (q.2.toList ++ words l) := by simp [words]
        rw [e1] at i ⊢
        rw [parseFeatures]; simp only [show dig f = false from h1, hq, Bool.false_eq_true, if_false, i]
theorem parse_bad (quote : T → T) : ∀ (l : List (T × Option T)) (f : T) (r : List T), Fine l → (∀ p, l.getLast? = some p → p.2 ≠ none) → dig f = true →
    parseFeatures quote (words l ++ f :: r) = .error ⟨"ValueError", [.s (cs "bad feature name: " ++ quote f)]⟩ := by
  intro l f r
  induction l with
  | nil => intro _ _ hd; simp only [words, List.flatMap_nil, List.nil_append]; cases r <;> simp [parseFeatures, hd]
  | cons p l ih =>
    intro hf hl hd
    obtain ⟨⟨h1, h2⟩, h3⟩ := fine_cons.1 hf
    obtain ⟨g, v⟩ := p
    cases l with
    | nil =>
      cases v with
      | none => exact absurd rfl (hl _ rfl)
      | some v =>
        have i := ih h3 (by simp) hd
        show parseFeatures quote (g :: v :: (words [] ++ f :: r)) = _
        rw [parseFeatures]; simp only [show dig g = false from h1, h2 v rfl, if_true, Bool.false_eq_true, if_false, i]
    | cons q l =>
      have i := ih h3 (fun p hp => hl p (by rw [List.getLast?_cons_cons]; exact hp)) hd
      cases v with
      | some v =>
        show parseFeatures quote (g :: v :: (words (q :: l) ++ f :: r)) = _
        rw [parseFeatures]; simp only [show dig g = false from h1, h2 v rfl, if_true, Bool.false_eq_true, if_false, i]
      | none =>
        have hq : dig q.1 = false := (fine_cons.1 h3).1.1
        have e1 : words (q :: l) ++ f :: r = q.1 :: (q.2.toList ++ words l ++ f :: r) := by simp [words]
        show parseFeatures quote (g :: (words (q :: l) ++ f :: r)) = _
        rw [e1] at i ⊢
        rw [parseFeatures]; simp only [show dig g = false from h1, hq, Bool.false_eq_true, if_false, i]
theorem parse_cases (quote : T → T) : ∀ (n : Nat) (ws : List T), ws.length ≤ n → (∃ l, Fine l ∧ words l = ws) ∨ ∃ l f r, ws = words l ++ f :: r ∧ dig f = true ∧ Fine l ∧ ∀ p, l.getLast? = some p → p.2 ≠ none := by
  intro n
  induction n with
  | zero => intro ws h; have : ws = [] := List.length_eq_zero_iff.1 (by omega)
            subst this; exact .inl ⟨[], (fun _ h => by cases h), rfl⟩
  | succ n ih =>
    intro ws h
    cases ws with
    | nil => exact .inl ⟨[], (fun _ h => by cases h), rfl⟩
    | cons f r =>
      by_cases hd : dig f = true
      · exact .inr ⟨[], f, r, rfl, hd, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      have hd' : dig f = false := by simpa using hd
      cases r with
      | nil => exact .inl ⟨[(f, none)], fine_cons.2 ⟨⟨hd', fun _ h => by cases h⟩, fun _ h => by cases h⟩, rfl⟩
      | cons v r =>
        by_cases hv : dig v = true
        · rcases ih r (by simp at h; omega) with ⟨l, l1, l2⟩ | ⟨l, g, r', l1, l2, l3, l4⟩
          · exact .inl ⟨(f, some v) :: l, fine_cons.2 ⟨⟨hd', fun w h => by cases h; exact hv⟩, l1⟩, by rw [← l2]; rfl⟩
          · refine .inr ⟨(f, some v) :: l, g, r', by rw [l1]; rfl, l2, fine_cons.2 ⟨⟨hd', fun w h => by cases h; exact hv⟩, l3⟩, fun p hp => ?_⟩
            cases l with
            | nil => cases hp; simp
            | cons q l => rw [List.getLast?_cons_cons] at hp; exact l4 p hp
        · have hv' : dig v = false := by simpa using hv
          rcases ih (v :: r) (by simp at h ⊢; omega) with ⟨l, l1, l2⟩ | ⟨l, g, r', l1, l2, l3, l4⟩
          · exact .inl ⟨(f, none) :: l, fine_cons.2 ⟨⟨hd', fun w h => by cases h⟩, l1⟩, by rw [← l2]; rfl⟩
          · refine .inr ⟨(f, none) :: l, g, r', by rw [l1]; rfl, l2, fine_cons.2 ⟨⟨hd', fun w h => by cases h⟩, l3⟩, fun p hp => ?_⟩
            cases l with
            | nil => simp only [words, List.flatMap_nil, List.nil_append, List.cons.injEq] at l1; rw [l1.1, l2] at hv'; cases hv'
            | cons q l => rw [List.getLast?_cons_cons] at hp; exact l4 p hp
theorem featuresLaw_proven : FeaturesLaw := by
  intro quote ws
  refine ⟨fun l => ⟨fun h => ?_, fun ⟨h1, h2⟩ => h1 ▸ parse_ok quote l h2⟩, fun e => ⟨fun h => ?_, fun ⟨l, f, r, h1, h2, h3, h4, h5⟩ => by rw [h1, h5]; exact parse_bad quote l f r h3 h4 h2⟩⟩
  · rcases parse_cases quote _ ws (Nat.le_refl _) with ⟨l', l1, l2⟩ | ⟨l', f, r, l1, l2, l3, l4⟩
    · rw [← l2, parse_ok quote l' l1] at h; cases h; exact ⟨l2, l1⟩
    · rw [l1, parse_bad quote l' f r l3 l4 l2] at h; cases h
  · rcases parse_cases quote _ ws (Nat.le_refl _) with ⟨l', l1, l2⟩ | ⟨l', f, r, l1, l2, l3, l4⟩
    · rw [← l2, parse_ok quote l' l1] at h; cases h
    · rw [l1, parse_bad quote l' f r l3 l4 l2] at h; cases h; exact ⟨l', f, r, l1, l2, l3, l4, rfl⟩

/-- `_good_enough(dom, features)` for any method hasFeature, which may raise -/
def goodEnough (hasF : T → Option T → Except E Bool) : List (T × Option T) → Except E Nat
  | [] => .ok 1
  | (f, v) :: r => match hasF f v with | .error e => .error e | .ok false => .ok 0 | .ok true => goodEnough hasF r
/-- The argument of `getDOMImplementation`: None, a text (its words) or a sequence of pairs -/
inductive Feat | none | text (ws : List T) | pairs (l : List (T × Option T))
/-- `getDOMImplementation(features)`: is it the implementation or None? -/
def getImpl (quote lower : T → T) (a : Feat) : Except E Bool :=
  let go (l : List (T × Option T)) : Bool := l.all fun p => Easy.hasFeature lower p.1 p.2
  match a with
  | .none => .ok true
  | .text [] => .ok true
  | .text ws => match parseFeatures quote ws with | .error e => .error e | .ok l => .ok (go l)
  | .pairs l => .ok (go l)
/-- `_good_enough` is 1 if hasFeature is true for each pair, 0 at the first for which it is false, and what hasFeature raises comes out if all before were true. -/
def GoodLaw : Prop := ∀ (hasF : T → Option T → Except E Bool) (l : List (T × Option T)),
  (goodEnough hasF l = .ok 1 ↔ ∀ p ∈ l, hasF p.1 p.2 = .ok true) ∧
  (goodEnough hasF l = .ok 0 ↔ ∃ a p b, l = a ++ p :: b ∧ (∀ q ∈ a, hasF q.1 q.2 = .ok true) ∧ hasF p.1 p.2 = .ok false) ∧
  ∀ e, goodEnough hasF l = .error e ↔ ∃ a p b, l = a ++ p :: b ∧ (∀ q ∈ a, hasF q.1 q.2 = .ok true) ∧ hasF p.1 p.2 = .error e
theorem goodLaw_proven : GoodLaw := by
  intro hasF l
  induction l with
  | nil => refine ⟨by simp [goodEnough], by simp [goodEnough], fun e => by simp [goodEnough]⟩
  | cons p l ih =>
    have split1 : ∀ (P : Except E Bool), P ≠ .ok true → ((∃ a q b, p :: l = a ++ q :: b ∧ (∀ x ∈ a, hasF x.1 x.2 = .ok true) ∧ hasF q.1 q.2 = P) ↔
        hasF p.1 p.2 = P ∨ (hasF p.1 p.2 = .ok true ∧ ∃ a q b, l = a ++ q :: b ∧ (∀ x ∈ a, hasF x.1 x.2 = .ok true) ∧ hasF q.1 q.2 = P)) := by
      intro P hP
      constructor
      · rintro ⟨a, q, b, h1, h2, h3⟩
        cases a with
        | nil => cases h1; exact .inl h3
        | cons x a => cases h1; exact .inr ⟨h2 _ (.head _), a, q, b, rfl, fun y hy => h2 y (.tail _ hy), h3⟩
      · rintro (h | ⟨h, a, q, b, rfl, h2, h3⟩)
        · exact ⟨[], p, l, rfl, (fun _ h => by cases h), h⟩
        · refine ⟨p :: a, q, b, rfl, fun x hx => ?_, h3⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact h
          · exact h2 x hx
    obtain ⟨f, v⟩ := p
    rw [split1 (.ok false) (by simp)]
    refine ⟨?_, ?_, fun e => ?_⟩
    · unfold goodEnough; cases h : hasF f v with
      | error e => simp [h]
      | ok b => cases b <;> simp [h, ih.1]
    · unfold goodEnough; cases h : hasF f v with
      | error e => simp [h]
      | ok b => cases b
                · simp [h]
                · simp only [h]; rw [ih.2.1]; simp
    · rw [split1 (.error e) (by simp)]
      unfold goodEnough; cases h : hasF f v with
      | error e' => simp [h]
      | ok b => cases b
                · simp [h]
                · simp only [h]; rw [ih.2.2 e]; simp
/-- `getDOMImplementation()` of minidom gives the one implementation without features (None, an empty text or sequence), and else if each pair is Core or XML (1.0, 2.0 or no version) or LS-Load (3.0 or no version), in any case; else None. A text is read by `_parse_feature_string`, whose error comes out. -/
def ImplLaw : Prop := ∀ (quote lower : T → T),
  getImpl quote lower .none = .ok true ∧ getImpl quote lower (.text []) = .ok true ∧ getImpl quote lower (.pairs []) = .ok true ∧
  (∀ l, getImpl quote lower (.pairs l) = .ok true ↔ ∀ p ∈ l, (lower p.1 = cs "core" ∨ lower p.1 = cs "xml") ∧ (p.2 = none ∨ p.2 = some [] ∨ p.2 = some (cs "1.0") ∨ p.2 = some (cs "2.0")) ∨ lower p.1 = cs "ls-load" ∧ (p.2 = none ∨ p.2 = some [] ∨ p.2 = some (cs "3.0"))) ∧
  (∀ l, ∃ b, getImpl quote lower (.pairs l) = .ok b) ∧ (∀ ws l, parseFeatures quote ws = .ok l → getImpl quote lower (.text ws) = getImpl quote lower (.pairs l)) ∧ (∀ ws e, parseFeatures quote ws = .error e → getImpl quote lower (.text ws) = .error e)
theorem implLaw_proven : ImplLaw := by
  intro quote lower
  refine ⟨rfl, rfl, rfl, fun l => ?_, fun l => ⟨_, rfl⟩, fun ws l h => ?_, fun ws e h => ?_⟩
  · unfold getImpl
    simp only [Except.ok.injEq, List.all_eq_true, Easy.hasFeature_iff]
  · cases ws with
    | nil => unfold parseFeatures at h; cases h; rfl
    | cons w ws => unfold getImpl; simp only [h]
  · cases ws with
    | nil => unfold parseFeatures at h; cases h
    | cons w ws => unfold getImpl; simp only [h]

/-! ### Names, lengths and texts -/
def cdLength (h : H) (n : Nat) : Nat := (h.nd n).data.length
def mapContains (e : Nat) (k : T ⊕ Key) (h : H) : Bool := match k with | .inl n => (dget n (attrsOf h e)).isSome | .inr k => (dget k (attrsNSOf h e)).isSome
def mapGetD (e : Nat) (n : T) (dflt : Option Nat) (h : H) : Option Nat := match dget n (attrsOf h e) with | some a => some a | none => dflt
def typeInfoRepr (quote : T → T) (ns : Option T) (name : T) : T := match ns with
  | some (c :: r) => cs "<TypeInfo " ++ quote name ++ cs " (from " ++ quote (c :: r) ++ cs ")>"
  | _ => cs "<TypeInfo " ++ quote name ++ cs ">"
/-- `localName` is the stored one if there is one, also None, and else the name after its first colon, all of it without a colon; `len` is the number of characters; `in` and `get` of the attributes of e look for a name, or for a pair in the second dict. -/
def NamesLaw : Prop := ∀ (h : H) (n : Nat),
  ((h.nd n).ty = 1 ∨ (h.nd n).ty = 2 → (∀ v, (h.nd n).loc = some v → localName h n = v) ∧
    ((h.nd n).loc = none → (58 ∉ (h.nd n).name → localName h n = some (h.nd n).name) ∧ ∀ a b, (h.nd n).name = a ++ 58 :: b → 58 ∉ a → localName h n = some b)) ∧
  cdLength h n = (h.nd n).data.length ∧
  (∀ l, Has h n l → ∀ q d, (mapContains n (.inl q) h = true ↔ ∃ a ∈ l, (h.nd a).name = q) ∧ (∀ a ∈ l, (h.nd a).name = q → mapGetD n q d h = some a) ∧ ((∀ a ∈ l, (h.nd a).name ≠ q) → mapGetD n q d h = d)) ∧
  (∀ l, Has h n l → ∀ k, mapContains n (.inr k) h = true ↔ ∃ a ∈ l, keyOf h a = k)
theorem dget_mem_iff {κ : Type} [DecidableEq κ] {f : Nat → κ} (l : List Nat) (k : κ) : (dget k (table f l)).isSome = true ↔ ∃ a ∈ l, f a = k := by
  have := dget_isNone (f := f) (l := l) (k := k)
  rw [Option.isSome_iff_ne_none, ne_eq, this, List.mem_map]
  exact ⟨fun h => Classical.byContradiction fun g => h g, fun h g => g h⟩
theorem has_tables {h : H} {n : Nat} {l : List Nat} (w : Has h n l) : attrsOf h n = table (fun a => (h.nd a).name) l ∧ attrsNSOf h n = table (keyOf h) l := by
  unfold attrsOf attrsNSOf
  rcases w.dicts with ⟨d1, d2⟩ | ⟨d1, d2, rfl⟩
  · rw [d1, d2]; exact ⟨rfl, rfl⟩
  · rw [d1, d2]; exact ⟨rfl, rfl⟩
theorem namesLaw_proven : NamesLaw := by
  intro h n
  refine ⟨fun t => ⟨fun v hv => ?_, fun hv => ⟨fun hn => ?_, fun a b hn ha => ?_⟩⟩, rfl, fun l w q d => ⟨?_, fun a ha hn => ?_, fun hn => ?_⟩, fun l w k => ?_⟩
  · unfold localName; simp only [t, if_true, hv]
  · unfold localName afterColon; simp only [t, if_true, hv, (Easy.splitLaw_proven _).1 hn]
  · unfold localName afterColon; simp only [t, if_true, hv, hn, (Easy.splitLaw_proven []).2 a b ha]
  · unfold mapContains; rw [(has_tables w).1]; exact dget_mem_iff l q
  · unfold mapGetD; rw [(has_tables w).1, ← hn, dget_mem (fun a => (h.nd a).name) w.names ha]
  · unfold mapGetD; rw [(has_tables w).1, dget_none (f := fun a => (h.nd a).name) (l := l) (k := q) (by simpa using hn)]
  · unfold mapContains; rw [(has_tables w).2]; exact dget_mem_iff l k

/-! ### `importNode` of what cannot be imported; `cloneNode` of a DocumentType -/
def CopyLaw : Prop := ∀ (h : H) (n d x : Nat) (deep : Bool),
  ((h.nd x).ty = 9 → importNode n d x deep h = (.error (err "NotSupportedErr" "cannot import document nodes"), h) ∧ cloneNode n x false h = (.ok none, h)) ∧
  ((h.nd x).ty = 10 → importNode n d x deep h = (.error (err "NotSupportedErr" "cannot import document type nodes"), h) ∧
    ((h.nd x).doc ≠ none → cloneNode n x deep h = (.ok none, h)) ∧ ((h.nd x).doc = none → cloneNode n x deep h = (.ok (some h.top), (alloc { ty := 10, name := (h.nd x).name, noName := (h.nd x).noName } h).2)))
theorem copyLaw_proven : CopyLaw := by
  intro h n d x deep
  refine ⟨fun t => ⟨by unfold importNode; rw [if_pos t], by unfold cloneNode; rw [if_pos t, if_pos rfl]⟩, fun t => ?_⟩
  have t9 : (h.nd x).ty ≠ 9 := by rw [t]; decide
  refine ⟨by unfold importNode; rw [if_neg t9, if_pos t], fun hd => by unfold cloneNode; rw [if_neg t9, if_pos t, if_pos hd], fun hd => by unfold cloneNode; rw [if_neg t9, if_pos t, if_neg (by rw [hd]; simp)]; rfl⟩
end PyLean.TextLibs.Dom
