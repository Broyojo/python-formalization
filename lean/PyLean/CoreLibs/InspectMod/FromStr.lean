import PyLean.CoreLibs.InspectMod.Whole
import PyLean.CoreLibs.InspectMod.Comments

/-! Lib/inspect.py, CPython 3.15.2: signatures from the text of Argument Clinic: `_signature_strip_non_python_syntax`, :2110-2156, and `_signature_fromstr`, :2159-2304. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

variable {ω U β : Type}

/-! ### `_signature_strip_non_python_syntax` -/

/-- The type of a token, as far as it is looked at. -/
inductive TTy where
  | encoding | op | other
  deriving DecidableEq, Repr
/-- What `tokenize.tokenize` gives for a list of lines: tokens, and the exception that ends them, if one does. -/
abbrev Toks (U : Type) := List (TTy × PStr) × Option (Exc U)
def isDollar (t : TTy × PStr) : Bool := t.1 = .op ∧ t.2 = [36]
def isComma (t : TTy × PStr) : Bool := t.1 = .op ∧ t.2 = [44]
/-- The loop, :2137-2154: the text so far, `current_parameter` and `self_parameter`. -/
def stripGo (e : Option (Exc U)) : List (TTy × PStr) → PStr → Nat → Option Nat → Except (Exc U) (PStr × Option Nat)
  | [], text, _, self => match e with | some e => .error e | none => .ok (text, self)
  | t :: l, text, cur, self =>
    let cur := if isComma t then cur + 1 else cur
    if isDollar t then (if self.isSome then .error (.py "AssertionError" []) else stripGo e l text cur (some cur))
    else stripGo e l (text ++ t.2 ++ if t.2 = [44] then [32] else []) cur self
/-- `space` is `str.isspace` of a character. -/
def stripSyntax (space : Nat → Bool) (tok : List PStr → Toks U) (sig : PStr) : Except (Exc U) (PStr × Option Nat) :=
  if sig = [] then .ok (sig, none) else
  let ls := (lines sig).filter (· ≠ [])
  if ls.any (fun l => l.any fun c => decide (c ≥ 128)) then .error (.py "UnicodeEncodeError" (cs "~")) else
  match tok ls with
  | ([], none) => .error (.py "StopIteration" [])
  | ([], some e) => .error e
  | (t :: l, e) => if t.1 ≠ .encoding then .error (.py "AssertionError" []) else (stripGo e l [] 0 none).map fun r => ((strip_ space r.1).filter (· ≠ 10), r.2)
/-- The text of a token: nothing for `$`, a space more for a comma. -/
def tokText (t : TTy × PStr) : PStr := if isDollar t then [] else if t.2 = [44] then [44, 32] else t.2
/-- What the tokens `l` after the first, and the exception `e` at their end, give: a second `$` is an AssertionError, before the exception. Else the texts one after the other, without the white space around them and without line feeds, and the number of commas before the `$`. -/
def TokensIs (space : Nat → Bool) (e : Option (Exc U)) (l : List (TTy × PStr)) (r : Except (Exc U) (PStr × Option Nat)) : Prop :=
  (2 ≤ l.countP isDollar → r = .error (.py "AssertionError" [])) ∧ (l.countP isDollar < 2 → (∀ x, e = some x → r = .error x) ∧ (e = none → ∃ self, r = .ok ((strip_ space (l.flatMap tokText)).filter (· ≠ 10), self) ∧
    ((∀ t ∈ l, isDollar t = false) → self = none) ∧ ∀ a d b, l = a ++ d :: b → isDollar d = true → self = some (a.countP isComma)))
/-- An empty text is given back. Else its lines that are not empty, which must be ASCII, go to the tokenizer; the first token must be the encoding. -/
def StripIs (space : Nat → Bool) (tok : List PStr → Toks U) (sig : PStr) (r : Except (Exc U) (PStr × Option Nat)) : Prop := (sig = [] → r = .ok ([], none)) ∧ (sig ≠ [] → ∀ parts, parts ≠ [] → (∀ p ∈ parts, 10 ∉ p) → join [10] parts = sig →
  ((∃ p ∈ parts, ∃ c ∈ p, 128 ≤ c) → r = .error (.py "UnicodeEncodeError" (cs "~"))) ∧ ((∀ p ∈ parts, ∀ c ∈ p, c < 128) → match tok (parts.filter (· ≠ [])) with
    | ([], none) => r = .error (.py "StopIteration" [])
    | ([], some e) => r = .error e
    | ((.encoding, _) :: l, e) => TokensIs space e l r
    | _ => r = .error (.py "AssertionError" [])))
theorem dollar_not_comma (t : TTy × PStr) (h : isDollar t = true) : isComma t = false := by
  simp only [isDollar, decide_eq_true_eq] at h; simp [isComma, h.2]
theorem stripGo_some (e : Option (Exc U)) : ∀ (l : List (TTy × PStr)) (text : PStr) (cur n : Nat), stripGo e l text cur (some n) = if l.any isDollar then .error (.py "AssertionError" []) else match e with | some e => .error e | none => .ok (text ++ l.flatMap tokText, some n)
  | [], text, cur, n => by cases e <;> simp [stripGo]
  | t :: l, text, cur, n => by
    unfold stripGo
    cases h : isDollar t with
    | true => simp [h]
    | false =>
      simp only [Bool.false_eq_true, if_false, stripGo_some e l, List.any_cons, h, Bool.false_or, List.flatMap_cons]
      have : tokText t = t.2 ++ if t.2 = [44] then [32] else [] := by unfold tokText; rw [h]; by_cases hc : t.2 = [44] <;> simp [hc]
      rw [this]; simp only [List.append_assoc]
theorem stripGo_none (e : Option (Exc U)) : ∀ (l : List (TTy × PStr)) (text : PStr) (cur : Nat), (l.any isDollar = false → stripGo e l text cur none = match e with | some e => .error e | none => .ok (text ++ l.flatMap tokText, none)) ∧
    ∀ a d b, l = a ++ d :: b → isDollar d = true → a.any isDollar = false → stripGo e l text cur none = if b.any isDollar then .error (.py "AssertionError" []) else match e with | some e => .error e | none => .ok (text ++ l.flatMap tokText, some (cur + a.countP isComma))
  | [], text, cur => ⟨fun _ => by cases e <;> simp [stripGo], fun a d b h => by simp at h⟩
  | t :: l, text, cur => by
    have ih := stripGo_none e l
    unfold stripGo
    cases h : isDollar t with
    | true =>
      refine ⟨fun h' => by simp [h] at h', fun a d b hl hd ha => ?_⟩
      cases a with
      | nil =>
        rw [List.nil_append, List.cons.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
        simp only [if_true, dollar_not_comma t h, Bool.false_eq_true, if_false, Option.isSome_none, stripGo_some, List.flatMap_cons, List.countP_nil, Nat.add_zero]
        have : tokText t = [] := by unfold tokText; simp [h]
        rw [this]; rfl
      | cons x a => rw [List.cons_append, List.cons.injEq] at hl; obtain ⟨rfl, -⟩ := hl; simp [h] at ha
    | false =>
      have ht : tokText t = t.2 ++ if t.2 = [44] then [32] else [] := by unfold tokText; rw [h]; by_cases hc : t.2 = [44] <;> simp [hc]
      simp only [Bool.false_eq_true, if_false]
      refine ⟨fun h' => ?_, fun a d b hl hd ha => ?_⟩
      · rw [List.any_cons, h, Bool.false_or] at h'
        rw [(ih _ _).1 h', List.flatMap_cons, ht]; simp only [List.append_assoc]
      · cases a with
        | nil => rw [List.nil_append, List.cons.injEq] at hl; obtain ⟨rfl, -⟩ := hl; rw [h] at hd; cases hd
        | cons x a =>
          rw [List.cons_append, List.cons.injEq] at hl; obtain ⟨rfl, hl⟩ := hl
          rw [List.any_cons, h, Bool.false_or] at ha
          rw [(ih _ _).2 a d b hl hd ha, List.flatMap_cons, ht, List.countP_cons]
          simp only [List.append_assoc]
          rw [show (if isComma t = true then cur + 1 else cur) + a.countP isComma = cur + (a.countP isComma + if isComma t = true then 1 else 0) by split <;> omega]
theorem split_dollar : ∀ l : List (TTy × PStr), l.any isDollar = false ∨ ∃ a d b, l = a ++ d :: b ∧ isDollar d = true ∧ a.any isDollar = false
  | [] => .inl rfl
  | t :: l => by
    cases h : isDollar t with
    | true => exact .inr ⟨[], t, l, rfl, h, rfl⟩
    | false => rcases split_dollar l with h' | ⟨a, d, b, h1, h2, h3⟩
               · left; simp [h, h']
               · right; exact ⟨t :: a, d, b, by rw [h1]; rfl, h2, by simp [h, h3]⟩
theorem any_countP (l : List (TTy × PStr)) : l.any isDollar = false ↔ l.countP isDollar = 0 := by rw [List.countP_eq_zero]; simp
theorem tokensE (space : Nat → Bool) (e : Option (Exc U)) : OnlyP (TokensIs space e) fun l => (stripGo e l [] 0 none).map fun r => ((strip_ space r.1).filter (· ≠ 10), r.2) := by
  intro l r; unfold TokensIs; dsimp only
  rcases split_dollar l with h | ⟨a, d, b, rfl, h2, h3⟩
  · have hc := (any_countP l).1 h
    have hn : ∀ t ∈ l, isDollar t = false := by simpa using h
    rw [(stripGo_none e l [] 0).1 h, hc]
    cases e with
    | some x => simp [Except.map]
    | none =>
      simp only [Nat.not_le.2 (by decide : 0 < 2), false_implies, true_and, (by decide : 0 < 2), true_implies, reduceCtorEq, implies_true, Except.map, List.nil_append]
      constructor
      · rintro ⟨s, h1, h2, -⟩; rw [h1, h2 hn]
      · rintro rfl; exact ⟨none, rfl, fun _ => rfl, fun a d b hl hd => by rw [hn d (by rw [hl]; simp)] at hd; cases hd⟩
  · have hc := (any_countP a).1 h3
    rw [(stripGo_none e _ [] 0).2 a d b rfl h2 h3]
    have hn : (a ++ d :: b).countP isDollar = b.countP isDollar + 1 := by rw [List.countP_append, List.countP_cons, hc]; simp [h2]
    rw [hn]
    cases hb : b.any isDollar with
    | true =>
      have : b.countP isDollar ≠ 0 := fun h => by rw [(any_countP b).2 h] at hb; cases hb
      simp only [show 2 ≤ b.countP isDollar + 1 by omega, true_implies, show ¬ b.countP isDollar + 1 < 2 by omega, false_implies, and_true, if_true, Except.map]
    | false =>
      have hb' := (any_countP b).1 hb
      rw [hb']
      cases e with
      | some x => simp [Except.map]
      | none =>
        simp only [show ¬ 2 ≤ 0 + 1 by decide, false_implies, true_and, (by decide : 0 + 1 < 2), true_implies, reduceCtorEq, implies_true, Except.map, List.nil_append, Bool.false_eq_true, if_false, Nat.zero_add]
        constructor
        · rintro ⟨s, h1, -, h4⟩; rw [h1, h4 a d b rfl h2]
        · rintro rfl
          refine ⟨_, rfl, fun h => (by rw [h d (by simp)] at h2; cases h2), fun a' d' b' hl hd => ?_⟩
          have key : ∀ (a a' : List (TTy × PStr)), a.countP isDollar = 0 → a ++ d :: b = a' ++ d' :: b' → a = a' := by
            intro a
            induction a with
            | nil => intro a' _ h; cases a' with
              | nil => rfl
              | cons x a' =>
                rw [List.nil_append, List.cons_append, List.cons.injEq] at h
                have := congrArg (List.countP isDollar) h.2; rw [hb', List.countP_append, List.countP_cons, hd] at this; simp at this
            | cons x a ih => intro a' h0 h; cases a' with
              | nil => rw [List.nil_append, List.cons_append, List.cons.injEq] at h; rw [h.1, List.countP_cons, hd] at h0; simp at h0
              | cons y a' => rw [List.cons_append, List.cons_append, List.cons.injEq] at h; rw [h.1, ih a' (by rw [List.countP_cons] at h0; omega) h.2]
          rw [key a a' hc hl]
theorem lines_back : ∀ s : PStr, join [10] (lines s) = s
  | [] => rfl
  | c :: s => by
    have ih := lines_back s
    obtain ⟨f, t, h⟩ := lines_ne s
    unfold lines; rw [h] at ih ⊢; dsimp only
    by_cases hc : c = 10
    · rw [if_pos hc, hc]; show [] ++ [10] ++ join [10] (f :: t) = _; rw [ih]; rfl
    · rw [if_neg hc]
      cases t with
      | nil => rw [show join [10] [c :: f] = c :: join [10] [f] from rfl, ih]
      | cons x t => rw [show join [10] ((c :: f) :: x :: t) = c :: join [10] (f :: x :: t) from rfl, ih]
theorem stripE (space : Nat → Bool) (tok : List PStr → Toks U) : OnlyP (StripIs space tok) (stripSyntax space tok) := by
  intro s r; unfold StripIs stripSyntax
  by_cases h : s = []
  · subst h; simp
  · have hj : ∀ parts, (parts ≠ [] ∧ (∀ p ∈ parts, 10 ∉ p) ∧ join [10] parts = s) ↔ parts = lines s := by
      intro parts; constructor
      · rintro ⟨h1, h2, rfl⟩; exact (lines_join parts h1 h2).symm
      · rintro rfl; obtain ⟨f, t, h1⟩ := lines_ne s
        exact ⟨by rw [h1]; simp, fun p hp => (lines_mem s p hp).1, lines_back s⟩
    have hj' : ∀ P : List PStr → Prop, (∀ parts, parts ≠ [] → (∀ p ∈ parts, 10 ∉ p) → join [10] parts = s → P parts) ↔ P (lines s) := fun P =>
      ⟨fun H => by obtain ⟨a, b, c⟩ := (hj _).2 rfl; exact H _ a b c, fun H p a b c => by rw [(hj p).1 ⟨a, b, c⟩]; exact H⟩
    simp only [h, false_implies, true_and, ne_eq, not_false_eq_true, true_implies, if_false]
    rw [hj' fun parts => _]
    have ha : ((lines s).filter (· ≠ [])).any (fun l => l.any fun c => decide (c ≥ 128)) = true ↔ ∃ p ∈ lines s, ∃ c ∈ p, 128 ≤ c := by
      simp only [List.any_eq_true, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨p, ⟨h1, -⟩, c, h2, h3⟩; exact ⟨p, h1, c, h2, h3⟩
      · rintro ⟨p, h1, c, h2, h3⟩; exact ⟨p, ⟨h1, by rintro rfl; cases h2⟩, c, h2, h3⟩
    by_cases hb : ∃ p ∈ lines s, ∃ c ∈ p, 128 ≤ c
    · have : ¬ ∀ p ∈ lines s, ∀ c ∈ p, c < 128 := by obtain ⟨p, h1, c, h2, h3⟩ := hb; exact fun H => absurd (H p h1 c h2) (by omega)
      rw [if_pos (ha.2 hb)]; simp only [hb, this, true_implies, false_implies, and_true]
    · have : ∀ p ∈ lines s, ∀ c ∈ p, c < 128 := fun p h1 c h2 => Nat.lt_of_not_le fun h3 => hb ⟨p, h1, c, h2, h3⟩
      rw [if_neg (fun H => hb (ha.1 H))]
      simp only [hb, false_implies, true_and]
      rw [forall_prop_of_true this]
      rcases tok ((lines s).filter (· ≠ [])) with ⟨_ | ⟨⟨t, x⟩, l⟩, e⟩
      · cases e <;> rfl
      · cases t with
        | encoding => exact tokensE space e l r
        | op => exact Iff.rfl
        | other => exact Iff.rfl
end PyLean.CoreLibs.InspectMod
