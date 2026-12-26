import PyLean.JsonMod.AnyProg
import PyLean.JsonMod.Tool

/-!
Lib/json/tool.py (CPython 3.15.2) over arbitrary objects: `_colorize_json` with any theme, and `main` with any streams.

The theme is any object: `theme[color]`, `theme.reset` and the two `f"{...}"` conversions can raise and can answer
differently each time. The files, the terminal and the output stream are operations of a world too: each can raise any
exception and change anything (AnyProg.lean).

`main` starts after `parser.parse_args()`: `options` is its result, and argparse itself is out of scope. The decoder and the
encoder are the models of Api.lean, which run no code of a user here: the documents are texts, and `json.loads`, `json.load`
and `json.dump` get no hook. Limits: `read` and `readlines` give `str`s, as text files do; `sys.stdin` and `sys.stdout` are not
replaced during the call; the recursion limit.
-/

namespace PyLean.JsonMod.Any

open PyLean PyLean.JsonMod
open PyLean.JsonMod.DecObj (JM Exn Out Then raise bind_run pure_run raise_run ite_run)

section
variable {σ O α β : Type}

/-! ### `_colorize_json` -/

/-- `f"{theme[color]}{m}{theme.reset}"`, Lib/json/tool.py:38. -/
def paintP (W : OWorld σ O) (theme : O) (g : CGroup) (m : PStr) : JM σ O PStr := do
  let c ← W.op .item [theme, W.str (cs (groupColor g))]
  let c ← W.format c
  let r ← W.getattr theme "reset"
  let r ← W.format r
  return c ++ m ++ r

/-- `re.sub(_color_pattern, _replace_match_callback, s)` from a position on, with fuel. -/
def colorLoopP (W : OWorld σ O) (theme : O) : Nat → PStr → JM σ O PStr
  | 0, _ => raise .fuel
  | _ + 1, [] => pure []
  | n + 1, c :: t =>
    match colorMatch (c :: t) with
    | some (g, k) => do
      let p ← paintP W theme g ((c :: t).take k)
      let r ← colorLoopP W theme n ((c :: t).drop k)
      return p ++ r
    | none => do
      let r ← colorLoopP W theme n t
      return c :: r

/-- `_colorize_json(json_str, theme)`, Lib/json/tool.py:34-41. -/
def colorizeP (W : OWorld σ O) (theme : O) (s : PStr) : JM σ O PStr := colorLoopP W theme (s.length + 1) s

/-- `n` is where a string ends whose opening quote is just before `t`: after the first `"` that no backslash escapes. A
backslash takes the next character with it, which is not a newline. -/
inductive StrEnd : PStr → Nat → Prop
  | close (t : PStr) : StrEnd (34 :: t) 1
  | esc (c : Nat) (t : PStr) (n : Nat) (hc : c ≠ 10) (h : StrEnd t n) : StrEnd (92 :: c :: t) (n + 2)
  | char (c : Nat) (t : PStr) (n : Nat) (h34 : c ≠ 34) (h92 : c ≠ 92) (h : StrEnd t n) : StrEnd (c :: t) (n + 1)

/-- `s` starts with the word `w`. -/
def Starts (s : PStr) (w : String) : Prop := cs w <+: s

/-- The characters `0-9`, `-`, `+`, `.`, `E` and `e`. -/
def NumChar (c : Nat) : Prop := (48 ≤ c ∧ c ≤ 57) ∨ c = 45 ∨ c = 43 ∨ c = 46 ∨ c = 69 ∨ c = 101

/-- A coloured span at the start of `s`, `n` characters long, and its kind. A string is a key when a `:` follows it at once.
`NaN`, `Infinity` and `-Infinity` are numbers, and so is the longest run of the characters of a number. -/
inductive Span : PStr → CGroup → Nat → Prop
  | key (t : PStr) (n : Nat) (h : StrEnd t n) (hc : t[n]? = some 58) : Span (34 :: t) .key (n + 1)
  | string (t : PStr) (n : Nat) (h : StrEnd t n) (hc : t[n]? ≠ some 58) : Span (34 :: t) .string (n + 1)
  | nan (s : PStr) (h : Starts s "NaN") : Span s .number 3
  | inf (s : PStr) (h : Starts s "Infinity") : Span s .number 8
  | ninf (s : PStr) (h : Starts s "-Infinity") : Span s .number 9
  | number (s : PStr) (n : Nat) (h0 : n ≠ 0) (hi : ¬Starts s "-Infinity") (hn : ∀ i, i < n → ∃ c, s[i]? = some c ∧ NumChar c)
      (he : ∀ c, s[n]? = some c → ¬NumChar c) : Span s .number n
  | true_ (s : PStr) (h : Starts s "true") : Span s .boolean 4
  | false_ (s : PStr) (h : Starts s "false") : Span s .boolean 5
  | null (s : PStr) (h : Starts s "null") : Span s .null 4

/-- The colour of a kind of span. -/
def colorOf : CGroup → String
  | .key => "definition"
  | .string => "string"
  | .number => "number"
  | .boolean | .null => "keyword"

/-- `f` is `_colorize_json`: from left to right, a span becomes `theme[color]`, its text and `theme.reset`, both parts looked up
and formatted again for each span, and a character where no span starts is copied. An exception of the theme goes out. -/
def ColorizeIs (f : {σ O : Type} → OWorld σ O → O → PStr → JM σ O PStr) : Prop :=
  ∀ (σ O : Type) (W : OWorld σ O) (theme : O) (st : σ),
    f W theme [] st = (.ok [], st) ∧
    ∀ (c : Nat) (t : PStr), let R := f W theme (c :: t) st
      (∀ g n, Span (c :: t) g n →
        Then (W.op .item [theme, W.str (cs (colorOf g))] st) R fun a st => Then (W.format a st) R fun a st =>
        Then (W.getattr theme "reset" st) R fun b st => Then (W.format b st) R fun b st =>
        Then (f W theme ((c :: t).drop n) st) R fun r st => R = (.ok (a ++ (c :: t).take n ++ b ++ r), st)) ∧
      ((∀ g n, ¬Span (c :: t) g n) → Then (f W theme t st) R fun r st => R = (.ok (c :: r), st))

theorem reStrBody_iff : ∀ (t : PStr) (n : Nat), reStrBody t = some n ↔ StrEnd t n
  | [], n => by simp only [reStrBody]; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | c :: t, n => by
    by_cases h34 : c = 34
    · subst h34
      simp only [reStrBody]
      constructor
      · intro h; cases h; exact .close _
      · intro h; cases h with
        | close => rfl
        | char _ _ _ h1 => exact absurd rfl h1
    by_cases h92 : c = 92
    · subst h92
      cases t with
      | nil =>
        simp only [reStrBody]
        constructor
        · intro h; cases h
        · intro h; cases h with
          | char _ _ _ _ h2 => exact absurd rfl h2
      | cons d t =>
        simp only [reStrBody]
        by_cases hd : d = 10
        · simp only [hd, ite_true]
          constructor
          · intro h; cases h
          · intro h; cases h with
            | esc _ _ _ h => exact absurd rfl h
            | char _ _ _ _ h2 => exact absurd rfl h2
        · simp only [hd, ite_false, Option.map_eq_some_iff]
          constructor
          · rintro ⟨m, hm, rfl⟩; exact .esc _ _ _ hd ((reStrBody_iff t m).1 hm)
          · intro h; cases h with
            | esc _ _ m _ h => exact ⟨m, (reStrBody_iff t m).2 h, rfl⟩
            | char _ _ _ _ h2 => exact absurd rfl h2
    · have h0 : reStrBody (c :: t) = (reStrBody t).map (· + 1) := by
        rw [reStrBody]
        · exact h34
        · exact fun h _ => h92 h
        · exact fun _ _ h _ => h92 h
      rw [h0, Option.map_eq_some_iff]
      constructor
      · rintro ⟨m, hm, rfl⟩; exact .char _ _ _ h34 h92 ((reStrBody_iff t m).1 hm)
      · intro h; cases h with
        | close => exact absurd rfl h34
        | esc => exact absurd rfl h92
        | char _ _ m _ _ h => exact ⟨m, (reStrBody_iff t m).2 h, rfl⟩

theorem starts_iff (s : PStr) (w : String) : hasPrefix s w = true ↔ Starts s w := by
  unfold hasPrefix Starts
  rw [beq_iff_eq, List.prefix_iff_eq_take]
  exact eq_comm

theorem numChar_iff (c : Nat) : isNumChar c = true ↔ NumChar c := by
  simp only [isNumChar, NumChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, or_assoc]

theorem numCharsLen_spec : ∀ s : PStr, (∀ i, i < numCharsLen s → ∃ c, s[i]? = some c ∧ NumChar c) ∧
    ∀ c, s[numCharsLen s]? = some c → ¬NumChar c
  | [] => ⟨fun i h => by simp [numCharsLen] at h, fun c h => by simp at h⟩
  | c :: t => by
    have ih := numCharsLen_spec t
    unfold numCharsLen
    split
    · rename_i hc
      refine ⟨fun i hi => ?_, fun d hd => ih.2 d (by simpa using hd)⟩
      cases i with
      | zero => exact ⟨c, rfl, (numChar_iff c).1 hc⟩
      | succ i => simpa using ih.1 i (by omega)
    · rename_i hc
      refine ⟨fun i hi => by omega, fun d hd => ?_⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
      subst hd; rwa [← numChar_iff]

theorem numCharsLen_unique {s : PStr} {n : Nat} (hn : ∀ i, i < n → ∃ c, s[i]? = some c ∧ NumChar c)
    (he : ∀ c, s[n]? = some c → ¬NumChar c) : numCharsLen s = n := by
  obtain ⟨h1, h2⟩ := numCharsLen_spec s
  rcases Nat.lt_trichotomy (numCharsLen s) n with h | h | h
  · obtain ⟨c, hc, hn⟩ := hn _ h; exact absurd hn (h2 c hc)
  · exact h
  · obtain ⟨c, hc, hn⟩ := h1 _ h; exact absurd hn (he c hc)

theorem starts_head {s : PStr} {w : String} {c : Nat} {l : PStr} (h : Starts s w) (hw : cs w = c :: l) : ∃ t, s = c :: t := by
  obtain ⟨t, ht⟩ := h
  rw [hw] at ht
  exact ⟨l ++ t, ht.symm⟩

/-- `colorMatch` finds the span, if there is one, and there is at most one. -/
theorem colorMatch_iff (s : PStr) (g : CGroup) (n : Nat) : colorMatch s = some (g, n) ↔ Span s g n := by
  have no {w : String} {c d : Nat} {l t : PStr} (hw : cs w = c :: l) (hd : d ≠ c) : ¬Starts (d :: t) w := by
    intro h; obtain ⟨t', h'⟩ := starts_head h hw; cases h'; exact hd rfl
  unfold colorMatch
  split
  · rename_i t
    have h45 : ¬NumChar 34 := by unfold NumChar; omega
    have nn : ∀ m, m ≠ 0 → ¬(∀ i, i < m → ∃ c, (34 :: t : PStr)[i]? = some c ∧ NumChar c) := by
      intro m hm h
      obtain ⟨c, hc, hn⟩ := h 0 (by omega)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc; exact h45 hn
    constructor
    · intro h
      split at h
      · rename_i m hm
        have hm := (reStrBody_iff t m).1 hm
        rw [List.head?_drop] at h
        split at h
        · rename_i hc; cases h; exact .key t m hm hc
        · rename_i hc; cases h; exact .string t m hm hc
      · cases h
    · intro h
      cases h with
      | key _ m hm hc => simp only [(reStrBody_iff t m).2 hm, List.head?_drop, hc, ite_true]
      | string _ m hm hc => simp only [(reStrBody_iff t m).2 hm, List.head?_drop, hc, ite_false]
      | nan _ h => exact absurd h (no rfl (by decide))
      | inf _ h => exact absurd h (no rfl (by decide))
      | ninf _ h => exact absurd h (no rfl (by decide))
      | number _ _ h0 _ hn => exact absurd hn (nn _ h0)
      | true_ _ h => exact absurd h (no rfl (by decide))
      | false_ _ h => exact absurd h (no rfl (by decide))
      | null _ h => exact absurd h (no rfl (by decide))
  · rename_i hq
    -- a word whose first character is no character of a number
    have word {w : String} {c : Nat} {l : PStr} (hw : cs w = c :: l) (hc : ¬NumChar c) (h : Starts s w) : numCharsLen s = 0 := by
      obtain ⟨t, rfl⟩ := starts_head h hw
      unfold numCharsLen
      split
      · rename_i h; exact absurd ((numChar_iff c).1 h) hc
      · rfl
    have excl {w v : String} {c d : Nat} {l m : PStr} (h : Starts s w) (hw : cs w = c :: l) (hv : cs v = d :: m) (hd : c ≠ d) :
        hasPrefix s v = false := by
      obtain ⟨t, rfl⟩ := starts_head h hw
      cases hp : hasPrefix (c :: t) v
      · rfl
      · exact absurd ((starts_iff _ _).1 hp) (no hv hd)
    have hN : ¬NumChar 78 := by unfold NumChar; omega
    have hI : ¬NumChar 73 := by unfold NumChar; omega
    have hT : ¬NumChar 116 := by unfold NumChar; omega
    have hF : ¬NumChar 102 := by unfold NumChar; omega
    have hU : ¬NumChar 110 := by unfold NumChar; omega
    constructor
    · intro h
      split at h
      · rename_i h1; cases h; exact .nan s ((starts_iff _ _).1 h1)
      split at h
      · rename_i h1; cases h; exact .inf s ((starts_iff _ _).1 h1)
      split at h
      · rename_i h1; cases h; exact .ninf s ((starts_iff _ _).1 h1)
      rename_i h3
      split at h
      · rename_i h1; cases h
        exact .number s _ h1 (fun h => h3 ((starts_iff _ _).2 h)) (numCharsLen_spec s).1 (numCharsLen_spec s).2
      split at h
      · rename_i h1; cases h; exact .true_ s ((starts_iff _ _).1 h1)
      split at h
      · rename_i h1; cases h; exact .false_ s ((starts_iff _ _).1 h1)
      split at h
      · rename_i h1; cases h; exact .null s ((starts_iff _ _).1 h1)
      · cases h
    · intro h
      cases h with
      | key t => exact absurd rfl (hq t)
      | string t => exact absurd rfl (hq t)
      | nan _ h => simp only [(starts_iff _ _).2 h, ite_true]
      | inf _ h => simp only [excl (v := "NaN") h rfl rfl (by decide), (starts_iff _ _).2 h, ite_true, Bool.false_eq_true, ite_false]
      | ninf _ h => simp only [excl (v := "NaN") h rfl rfl (by decide), excl (v := "Infinity") h rfl rfl (by decide),
          (starts_iff _ _).2 h, ite_true, Bool.false_eq_true, ite_false]
      | number _ _ h0 hi hn he =>
        have hl := numCharsLen_unique hn he
        have h1 : ¬hasPrefix s "NaN" = true := fun h => h0 (by rw [← hl]; exact word rfl hN ((starts_iff _ _).1 h))
        have h2 : ¬hasPrefix s "Infinity" = true := fun h => h0 (by rw [← hl]; exact word rfl hI ((starts_iff _ _).1 h))
        have h3 : ¬hasPrefix s "-Infinity" = true := fun h => hi ((starts_iff _ _).1 h)
        rw [if_neg h1, if_neg h2, if_neg h3, hl, if_pos h0]
      | true_ _ h => simp only [excl (v := "NaN") h rfl rfl (by decide), excl (v := "Infinity") h rfl rfl (by decide),
          excl (v := "-Infinity") h rfl rfl (by decide), word rfl hT h, (starts_iff _ _).2 h, ite_true, Bool.false_eq_true, ite_false,
          ne_eq, not_true]
      | false_ _ h => simp only [excl (v := "NaN") h rfl rfl (by decide), excl (v := "Infinity") h rfl rfl (by decide),
          excl (v := "-Infinity") h rfl rfl (by decide), excl (v := "true") h rfl rfl (by decide), word rfl hF h, (starts_iff _ _).2 h,
          ite_true, Bool.false_eq_true, ite_false, ne_eq, not_true]
      | null _ h => simp only [excl (v := "NaN") h rfl rfl (by decide), excl (v := "Infinity") h rfl rfl (by decide),
          excl (v := "-Infinity") h rfl rfl (by decide), excl (v := "true") h rfl rfl (by decide), excl (v := "false") h rfl rfl (by decide),
          word rfl hU h, (starts_iff _ _).2 h, ite_true, Bool.false_eq_true, ite_false, ne_eq, not_true]

theorem span_pos {s : PStr} {g : CGroup} {n : Nat} (h : Span s g n) : 1 ≤ n := by
  cases h <;> omega

theorem colorLoop_fuel (W : OWorld σ O) (theme : O) : ∀ (n m : Nat) (s : PStr), s.length < n → s.length < m →
    colorLoopP W theme n s = colorLoopP W theme m s
  | 0, _, _, h, _ | _ + 1, 0, _, _, h => by omega
  | n + 1, m + 1, [], _, _ => rfl
  | n + 1, m + 1, c :: t, hn, hm => by
    simp only [List.length_cons] at hn hm
    simp only [colorLoopP]
    cases hc : colorMatch (c :: t) with
    | none => dsimp only; rw [colorLoop_fuel W theme n m t (by omega) (by omega)]
    | some p =>
      obtain ⟨g, k⟩ := p
      have := span_pos ((colorMatch_iff _ _ _).1 hc)
      dsimp only
      rw [colorLoop_fuel W theme n m _ (by simp only [List.length_drop, List.length_cons]; omega)
        (by simp only [List.length_drop, List.length_cons]; omega)]

theorem colorize_step (W : OWorld σ O) (theme : O) (c : Nat) (t : PStr) (st : σ) (R : Out σ O PStr) :
    ((∀ g n, Span (c :: t) g n →
        Then (W.op .item [theme, W.str (cs (colorOf g))] st) R fun a st => Then (W.format a st) R fun a st =>
        Then (W.getattr theme "reset" st) R fun b st => Then (W.format b st) R fun b st =>
        Then (colorizeP W theme ((c :: t).drop n) st) R fun r st' => R = (.ok (a ++ (c :: t).take n ++ b ++ r), st')) ∧
      ((∀ g n, ¬Span (c :: t) g n) → Then (colorizeP W theme t st) R fun r st' => R = (.ok (c :: r), st'))) ↔
    R = colorizeP W theme (c :: t) st := by
  rw [← then_last (colorizeP W theme (c :: t) st) R]
  have hc : ∀ g, colorOf g = groupColor g := by intro g; cases g <;> rfl
  rw [show colorizeP W theme (c :: t) = colorLoopP W theme (t.length + 1 + 1) (c :: t) from rfl]
  simp only [colorLoopP]
  cases hm : colorMatch (c :: t) with
  | none =>
    have hno : ∀ g n, ¬Span (c :: t) g n := fun g n h => by rw [(colorMatch_iff _ _ _).2 h] at hm; cases hm
    dsimp only
    simp only [then_bind, then_pure]
    constructor
    · intro h; exact h.2 hno
    · intro h; exact ⟨fun g n hs => absurd hs (hno g n), fun _ => h⟩
  | some p =>
    obtain ⟨g, k⟩ := p
    have hs := (colorMatch_iff _ _ _).1 hm
    have hk := span_pos hs
    dsimp only
    simp only [paintP, then_bind, then_pure, ← hc]
    rw [show colorLoopP W theme (t.length + 1) ((c :: t).drop k) = colorizeP W theme ((c :: t).drop k) from
      colorLoop_fuel W theme _ _ _ (by simp only [List.length_drop, List.length_cons]; omega) (by omega)]
    constructor
    · intro h; exact h.1 g k hs
    · intro h
      refine ⟨fun g' n' hs' => ?_, fun hno => absurd hs (hno g k)⟩
      have := (colorMatch_iff _ _ _).2 hs'
      rw [hm] at this; cases this; exact h

theorem colorize_is : ColorizeIs colorizeP := fun _ _ W theme st =>
  ⟨rfl, fun c t => (colorize_step W theme c t st _).2 rfl⟩

theorem colorize_unique {f : {σ O : Type} → OWorld σ O → O → PStr → JM σ O PStr} (h : ColorizeIs f) (W : OWorld σ O) (theme : O) :
    ∀ (n : Nat) (s : PStr), s.length < n → f W theme s = colorizeP W theme s
  | 0, _, hn => by omega
  | _ + 1, [], _ => by funext st; exact (h σ O W theme st).1
  | n + 1, c :: t, hn => by
    simp only [List.length_cons] at hn
    funext st
    refine (colorize_step W theme c t st _).1 ?_
    have hc := (h σ O W theme st).2 c t
    refine ⟨fun g k hs => ?_, fun hno => ?_⟩
    · have hk := span_pos hs
      have := hc.1 g k hs
      rw [← colorize_unique @h W theme n ((c :: t).drop k) (by simp only [List.length_drop, List.length_cons]; omega)]
      exact this
    · have := hc.2 hno
      rw [← colorize_unique @h W theme n t (by omega)]
      exact this

end
end PyLean.JsonMod.Any
