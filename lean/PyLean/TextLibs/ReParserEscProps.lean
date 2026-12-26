import PyLean.TextLibs.ReParserTokProps
import PyLean.TextLibs.ReParserEsc

/-!
What the escapes, `_uniq`, `_parse_flags` and `fix_flags` of `Lib/re/_parser.py` give, for every text and
position. Each specification reads the text by index and names the position of every error; none of
them calls the tokenizer.
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re
open PyLean.UnicodeObj (unicodeRepr isAlpha)

set_option linter.unusedSimpArgs false

theorem obs_bind {σ α β : Type} (m : M σ α) (f : α → M σ β) (s : σ) :
    obs ((m >>= f) s) = match obs (m s) with
      | .ok (a, s') => obs (f a s')
      | .error e => .error e := by
  rw [M.bind_app]
  cases m s with
  | mk r s' => cases r <;> rfl

theorem obs_pure {σ α : Type} (a : α) (s : σ) : obs ((Pure.pure a : M σ α) s) = .ok (a, s) := rfl
theorem obs_get {σ : Type} (s : σ) : obs ((M.get : M σ σ) s) = .ok (s, s) := rfl
theorem obs_raise {σ α : Type} (e : Exc) (s : σ) : obs ((M.raise e : M σ α) s) = .error e := rfl

theorem obs_err {α : Type} {t : Tk} {i : Nat} (h : At t i) (msg : Str) (off : Int) :
    obs ((err msg off : M Tk α) t) = .error (perr t msg (i - off)) := by rw [err_at h]; rfl

theorem obs_getwhile (set : Nat → Bool) (n : Nat) {t : Tk} {i : Nat} (h : At t i) :
    obs (getwhile set n [] t) =
      if lone t.dec (i + (whileText set n (t.dec.drop i)).length) then .error (badEnd t)
      else .ok (whileText set n (t.dec.drop i), stand t (i + (whileText set n (t.dec.drop i)).length)) := by
  rw [getwhile_at set n [] t i h]
  split <;> simp [obs]

theorem obs_get_ {t : Tk} {i : Nat} (h : At t i) :
    obs (get_ t) = if lone t.dec (tokEnd t.dec i) then .error (badEnd t)
      else .ok (tokAt t.dec i, stand t (tokEnd t.dec i)) := by
  rw [get_at h]; split <;> rfl

theorem obs_match {t : Tk} {i : Nat} (h : At t i) (c : Nat) :
    obs (match_ c t) = if tokAt t.dec i = some [c] then
        if lone t.dec (i + 1) then .error (badEnd t) else .ok (true, stand t (i + 1))
      else .ok (false, t) := by
  rw [match_at h c]
  split
  · split <;> rfl
  · rfl

/-- What a second method gives after a first. -/
def andThen {σ α β : Type} (r : Except Exc (α × σ)) (f : α → σ → Except Exc (β × σ)) : Except Exc (β × σ) :=
  match r with
  | .ok (a, s') => f a s'
  | .error e => .error e

theorem obs_then {σ α β : Type} (m : M σ α) (f : α → M σ β) (s : σ) :
    obs ((m >>= f) s) = andThen (obs (m s)) fun a s' => obs (f a s') := by
  rw [obs_bind]; cases obs (m s) <;> rfl

/-! ### Escapes -/

/-- The escapes that stand for one character, and their code points. -/
def charEsc : List (Nat × Nat) :=
  [(97, 7), (98, 8), (102, 12), (110, 10), (114, 13), (116, 9), (118, 11), (92, 92)]

/-- The escapes that stand for a class. -/
def classEsc : List (Nat × Cat) :=
  [(100, .digit), (68, .notDigit), (115, .space), (83, .notSpace), (119, .word), (87, .notWord)]

/-- The escapes that stand for a place. -/
def atEsc : List (Nat × AtCode) :=
  [(65, .beginningString), (98, .boundary), (66, .nonBoundary), (122, .endString), (90, .endString)]

/-- `\x`, `\u`, `\U` (letter `c`, `n` digits), the escape starting at `i - 2`: the hexadecimal digits from
`i` on, at most `n`. -/
def hexSpec (t : Tk) (i c n : Nat) : Except Exc (Node × Nat) :=
  let h := whileText isHex n (t.dec.drop i)
  if lone t.dec (i + h.length) then .error (badEnd t)
  else if h.length ≠ n then .error (perr t (lit "incomplete escape " ++ [92, c] ++ h) ((i : Int) - 2))
  else if n = 8 ∧ intOf 16 h > 0x10FFFF then .error (perr t (lit "bad escape " ++ [92, c] ++ h) ((i : Int) - 2))
  else .ok (.literal (intOf 16 h), i + n)

/-- `\N{name}`, the escape starting at `i - 2`. -/
def nameSpec (E : Env) (t : Tk) (i : Nat) : Except Exc (Node × Nat) :=
  if tokAt t.dec i ≠ some [123] then .error (perr t (lit "missing {") i)
  else if lone t.dec (i + 1) then .error (badEnd t)
  else match untilSpec 125 (lit "character name") t (i + 1) with
    | .error e => .error e
    | .ok (name, _) =>
      match E.lookup name with
      | .ok [c] => .ok (.literal c, i + 1 + name.length + 1)
      | .ok _ | .error (.key _) | .error (.type_ _) =>
        .error (perr t (lit "undefined character name " ++ unicodeRepr name) ((i : Int) - 2))
      | .error (.value _) => .error (perr t (lit "bad escape " ++ [92, 78]) ((i : Int) + name.length))
      | .error e => .error e

/-- `_class_escape(source, '\c')` with the escape at `i - 2`: the code, and where reading goes on. -/
def classSpec (E : Env) (t : Tk) (i c : Nat) : Except Exc (Node × Nat) :=
  let bad := .error (perr t (lit "bad escape " ++ [92, c]) ((i : Int) - 2))
  match charEsc.lookup c, classEsc.lookup c with
  | some v, _ => .ok (.literal v, i)
  | none, some k => .ok (.in_ [.category k], i)
  | none, none =>
    if c = 120 then hexSpec t i c 2
    else if c = 117 ∧ t.istext then hexSpec t i c 4
    else if c = 85 ∧ t.istext then hexSpec t i c 8
    else if c = 78 ∧ t.istext then nameSpec E t i
    else if isOct c then
      let d := whileText isOct 2 (t.dec.drop i)
      if lone t.dec (i + d.length) then .error (badEnd t)
      else if intOf 8 (c :: d) > 255 then
        .error (perr t (lit "octal escape value " ++ [92, c] ++ d ++ lit " outside of range 0-0o377") ((i : Int) - 2))
      else .ok (.literal (intOf 8 (c :: d)), i + d.length)
    else if isDigit c ∨ isLetter c then bad
    else .ok (.literal c, i)

/-- Moving the tokenizer to where a specification ends. -/
def onto (t : Tk) (r : Except Exc (Node × Nat)) : Except Exc (Node × Tk) :=
  r.map fun x => (x.1, stand t x.2)

theorem onto_ite (t : Tk) (c : Prop) [Decidable c] (a b : Except Exc (Node × Nat)) :
    onto t (if c then a else b) = if c then onto t a else onto t b := by split <;> rfl

theorem whileText_length (set : Nat → Bool) (n : Nat) (s : Str) : (whileText set n s).length ≤ n := by
  have h1 := (List.takeWhile_prefix (l := s.take n) (fun c => set c && c != 92)).length_le
  have h2 : (s.take n).length ≤ n := by rw [List.length_take]; omega
  exact Nat.le_trans h1 h2

theorem hexBranch_law (n : Nat) (c : Nat) {t : Tk} {i : Nat} (h : At t i) :
    andThen (obs (hexBranch n [92, c] t)) (fun r s' => obs (finishEsc r s')) = onto t (hexSpec t i c n) := by
  unfold andThen
  rw [hexBranch, obs_bind, obs_getwhile isHex n h]
  simp only [hexSpec]
  generalize hw : whileText isHex n (t.dec.drop i) = w
  by_cases hl : lone t.dec (i + w.length)
  · simp only [hl, if_true]; rfl
  · have hs := at_stand t _ hl
    simp only [hl, if_false, M.ite_app]
    have hlen : ([92, c] ++ w).length = w.length + 2 := by simp
    by_cases hn : w.length = n
    · have h2 : ¬([92, c] ++ w).length ≠ n + 2 := by rw [hlen, hn]; simp
      have h3 : (([92, c] ++ w).drop 2) = w := rfl
      simp only [h2, if_false, h3, hn, ne_eq, not_true_eq_false]
      by_cases hv : n = 8 ∧ intOf 16 w > 0x10FFFF
      · rw [if_pos hv, if_pos hv]
        simp only [obs_pure, finishEsc]
        rw [obs_err (by rw [← hn]; exact hs), hlen]
        simp only [onto, Except.map, perr_stand, perr, List.append_assoc]
        congr 3
        omega
      · simp only [hv, if_false, obs_pure, finishEsc]
        simp [onto, Except.map, hn]
    · have h2 : ([92, c] ++ w).length ≠ n + 2 := by rw [hlen]; omega
      simp only [h2, if_true, hn, ne_eq, not_false_eq_true]
      rw [obs_err hs, hlen]
      simp only [onto, Except.map, perr_stand, perr, List.append_assoc]
      congr 3
      omega

theorem nameBranch_law (E : Env) {t : Tk} {i : Nat} (h : At t i) :
    andThen (obs (nameBranch E [92, 78] t)) (fun r s' => obs (finishEsc r s')) = onto t (nameSpec E t i) := by
  unfold andThen
  rw [nameBranch, obs_bind, obs_match h]
  simp only [nameSpec]
  by_cases h1 : tokAt t.dec i = some [123]
  · simp only [h1, if_true, ne_eq, not_true_eq_false, if_false]
    by_cases hl : lone t.dec (i + 1)
    · simp only [hl, if_true]; rfl
    · have hs := at_stand t _ hl
      simp only [hl, if_false, Bool.not_true, Bool.false_eq_true]
      rw [obs_bind, getuntil_at 125 _ (by decide) hs]
      have hu : untilSpec 125 (lit "character name") (stand t (i + 1)) (i + 1) =
          untilSpec 125 (lit "character name") t (i + 1) := rfl
      rw [hu]
      cases hq : untilSpec 125 (lit "character name") t (i + 1) with
      | error e => rfl
      | ok p =>
        obtain ⟨name, t'⟩ := p
        have ht : t' = stand t (i + 1 + name.length + 1) ∧ ¬lone t.dec (i + 1 + name.length + 1) := by
          have hsp := (untilSplit_spec 125 (t.dec.drop (i + 1))).1
          simp only [untilSpec] at hq
          obtain ⟨⟨r, rest⟩, hr⟩ : ∃ q, untilSplit 125 (t.dec.drop (i + 1)) = q := ⟨_, rfl⟩
          rw [hr] at hsp
          simp only [hr] at hq
          cases rest with
          | nil => simp only at hq; split at hq <;> cases hq
          | cons c rest =>
            simp only at hq
            split at hq
            · cases hq
            · rename_i hc
              split at hq
              · cases hq
              · simp only [Except.ok.injEq, Prod.mk.injEq] at hq
                obtain ⟨rfl, rfl⟩ := hq
                refine ⟨rfl, fun hx => hc (.inr ?_)⟩
                have : t.dec.drop (i + 1 + (r.length + 1)) = rest := by
                  rw [← List.drop_drop, ← hsp]; simp
                rw [← this]; exact hx
        obtain ⟨rfl, hl2⟩ := ht
        have hs2 := at_stand t _ hl2
        have undef : obs ((err (lit "undefined character name " ++ unicodeRepr name) (name.length + 4) : M Tk EscR)
            (stand t (i + 1 + name.length + 1))) =
            .error (perr t (lit "undefined character name " ++ unicodeRepr name) ((i : Int) - 2)) := by
          rw [obs_err hs2, perr_stand]
          congr 2
          omega
        simp only
        cases E.lookup name with
        | ok s =>
          match s with
          | [] => simp only [undef]; rfl
          | [c] => rfl
          | _ :: _ :: _ => simp only [undef]; rfl
        | error e =>
          cases e with
          | key m => simp only [undef]; rfl
          | type_ m => simp only [undef]; rfl
          | value m =>
            simp only [obs_pure, finishEsc]
            rw [obs_err hs2, perr_stand]
            simp only [onto, Except.map]
            congr 2
            simp; omega
          | _ => rfl
  · simp only [h1, if_false, Bool.not_false, if_true, ne_eq, not_false_eq_true]
    rw [obs_err h]
    simp [onto, Except.map]

theorem escapesGet_eq (c : Nat) : escapesGet [92, c] = charEsc.lookup c := by
  unfold escapesGet
  split <;> rename_i h <;> simp only [List.cons.injEq, and_true, true_and] at h
  all_goals first
    | subst h; rfl
    | skip
  simp only [charEsc, List.lookup]
  repeat' split
  all_goals first | rfl | (rename_i hh; simp only [beq_iff_eq] at hh; subst hh; simp_all)

theorem categoriesGet_eq (c : Nat) : categoriesGet [92, c] =
    match classEsc.lookup c, atEsc.lookup c with
    | some k, _ => some (.in_ [.category k])
    | none, some a => some (.at_ a)
    | none, none => none := by
  unfold categoriesGet
  split <;> rename_i h <;> simp only [List.cons.injEq, and_true, true_and] at h
  all_goals first
    | subst h; rfl
    | skip
  have h1 : classEsc.lookup c = none := by
    simp only [classEsc, List.lookup]
    repeat' split
    all_goals first | rfl | (rename_i hh; simp only [beq_iff_eq] at hh; subst hh; simp_all)
  have h2 : atEsc.lookup c = none := by
    simp only [atEsc, List.lookup]
    repeat' split
    all_goals first | rfl | (rename_i hh; simp only [beq_iff_eq] at hh; subst hh; simp_all)
  rw [h1, h2]

theorem plain_law (c : Nat) {t : Tk} {i : Nat} (h : At t i) :
    andThen (obs (plainBranch [92, c] c t)) (fun r s' => obs (finishEsc r s')) =
    if isLetter c then .error (perr t (lit "bad escape " ++ [92, c]) ((i : Int) - 2)) else .ok (.literal c, t) := by
  unfold andThen
  simp only [plainBranch, List.length_cons, List.length_nil, if_true, M.ite_app]
  by_cases hc : isLetter c = true
  · simp only [hc, if_true]; rw [obs_err h]; rfl
  · simp only [hc, if_false]; rfl

theorem octalError_law {α : Type} (c : Nat) (d : Str) {t : Tk} {i j : Nat} (h : At t j) (hj : j = i + d.length) :
    obs ((octalError ([92, c] ++ d) : M Tk α) t) =
      .error (perr t (lit "octal escape value " ++ [92, c] ++ d ++ lit " outside of range 0-0o377") ((i : Int) - 2)) := by
  rw [octalError, obs_err h]
  simp only [perr, List.append_assoc, List.length_append, List.length_cons, List.length_nil]
  congr 3
  omega

/-- `_class_escape(source, escape)`, `Lib/re/_parser.py:312-370`, for every escape `\c`, every text (`str`
or bytes) and every position after it: the code, where reading goes on, and every exception with its text
and position (`classSpec`). `\a \b \f \n \r \t \v \\` are characters and `\d \D \s \S \w \W` classes; `\x`
takes two hexadecimal digits, and in a `str` `\u` four, `\U` eight (at most 10FFFF) and `\N{name}` the
character `unicodedata.lookup` gives; an octal digit takes up to two more, at most 0o377; `\8`, `\9` and any
other ASCII letter are 'bad escape'; anything else is the character. An error is at the backslash, except
'missing {' and the errors of the name, which are after `\N`. -/
def ClassEscapeLaw : Prop :=
  ∀ (E : Env) (t : Tk) (i c : Nat), At t i →
    obs (classEscape E [92, c] t) = onto t (classSpec E t i c)

theorem classEscapeLaw_proven : ClassEscapeLaw := by
  intro E t i c h
  have hself : ∀ n : Node, (.ok (n, t) : Except Exc (Node × Tk)) = onto t (.ok (n, i)) := by
    intro n; simp only [onto, Except.map]; rw [← h.2]
  unfold classEscape classSpec
  rw [escapesGet_eq, categoriesGet_eq]
  cases h1 : charEsc.lookup c with
  | some v => exact hself _
  | none =>
    cases h2 : classEsc.lookup c with
    | some k => exact hself _
    | none =>
      simp only
      cases atEsc.lookup c
      all_goals
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [obs_bind, obs_get]
        simp only
        rw [obs_then]
        simp only [M.ite_app, onto_ite]
        by_cases c1 : c = 120
        · simp only [c1, if_true]; exact hexBranch_law 2 120 h
        simp only [c1, if_false]
        by_cases c2 : c = 117 ∧ t.istext = true
        · simp only [c2, and_self, if_true]; exact hexBranch_law 4 117 h
        simp only [c2, if_false]
        by_cases c3 : c = 85 ∧ t.istext = true
        · simp only [c3, and_self, if_true]; exact hexBranch_law 8 85 h
        simp only [c3, if_false]
        by_cases c4 : c = 78 ∧ t.istext = true
        · simp only [c4, and_self, if_true]; exact nameBranch_law E h
        simp only [c4, if_false]
        by_cases c5 : isOct c = true
        · simp only [c5, if_true]
          rw [obs_bind, obs_getwhile isOct 2 h]
          by_cases hl : lone t.dec (i + (whileText isOct 2 (t.dec.drop i)).length)
          · simp only [hl, if_true]; rfl
          · have hs := at_stand t _ hl
            simp only [hl, if_false, M.ite_app, List.drop_succ_cons, List.drop_zero, List.cons_append,
              List.nil_append]
            by_cases hv : intOf 8 (c :: whileText isOct 2 (t.dec.drop i)) > 255
            · simp only [hv, if_true]
              have := octalError_law (α := EscR) c (whileText isOct 2 (t.dec.drop i)) hs rfl
              simp only [List.cons_append, List.nil_append] at this
              rw [this]
              simp [onto, Except.map, perr_stand, andThen]
            · simp only [hv, if_false]; rfl
        simp only [c5, Bool.false_eq_true, if_false]
        by_cases c6 : isDigit c = true
        · simp only [c6, if_true, true_or, obs_pure, finishEsc, andThen]
          rw [obs_err h]; rfl
        simp only [c6, Bool.false_eq_true, if_false, false_or]
        rw [plain_law c h]
        split
        · rfl
        · exact hself _

/-- A group reference `\g` read up to `j`, the escape starting at `i - 2`. -/
def refSpec (s : GS) (t : Tk) (i j g : Nat) : Except Exc (Node × Nat) :=
  if s.groupwidths.length ≤ g then .error (perr t (lit "invalid group reference " ++ dec g) ((i : Int) - 1))
  else if checkgroup s g = false then .error (perr t (lit "cannot refer to an open group") ((i : Int) - 2))
  else if s.lookbehindgroups.any (· ≤ g) then
    .error (perr t (lit "cannot refer to group defined in the same lookbehind subpattern") j)
  else .ok (.groupref g, j)

/-- `\1` to `\9` and what follows. -/
def digitSpec (s : GS) (t : Tk) (i c : Nat) : Except Exc (Node × Nat) :=
  match whileText isDigit 1 (t.dec.drop i) with
  | [] => refSpec s t i i (c - 48)
  | d :: _ =>
    if lone t.dec (i + 1) then .error (badEnd t)
    else match (if isOct c ∧ isOct d then whileText isOct 1 (t.dec.drop (i + 1)) else []) with
      | [] => refSpec s t i (i + 1) ((c - 48) * 10 + (d - 48))
      | e :: _ =>
        if lone t.dec (i + 2) then .error (badEnd t)
        else
          let v := ((c - 48) * 8 + (d - 48)) * 8 + (e - 48)
          if v > 255 then
            .error (perr t (lit "octal escape value " ++ [92, c, d, e] ++ lit " outside of range 0-0o377") ((i : Int) - 2))
          else .ok (.literal v, i + 2)

/-- `_escape(source, '\c', state)` with the escape at `i - 2`. -/
def escapeSpec (E : Env) (s : GS) (t : Tk) (i c : Nat) : Except Exc (Node × Nat) :=
  match classEsc.lookup c, atEsc.lookup c, charEsc.lookup c with
  | some k, _, _ => .ok (.in_ [.category k], i)
  | none, some a, _ => .ok (.at_ a, i)
  | none, none, some v => .ok (.literal v, i)
  | none, none, none =>
    if c = 120 then hexSpec t i c 2
    else if c = 117 ∧ t.istext then hexSpec t i c 4
    else if c = 85 ∧ t.istext then hexSpec t i c 8
    else if c = 78 ∧ t.istext then nameSpec E t i
    else if c = 48 then
      let d := whileText isOct 2 (t.dec.drop i)
      if lone t.dec (i + d.length) then .error (badEnd t)
      else .ok (.literal (intOf 8 d), i + d.length)
    else if isDigit c then digitSpec s t i c
    else if isLetter c then .error (perr t (lit "bad escape " ++ [92, c]) ((i : Int) - 2))
    else .ok (.literal c, i)

theorem ref_law (s : GS) {t : Tk} {i j : Nat} (h : At t j) (esc : Str) (hlen : j + 2 = i + esc.length) :
    andThen (obs ((
        if intOf 10 (esc.drop 1) < s.groups then
          if !checkgroup s (intOf 10 (esc.drop 1)) then err (lit "cannot refer to an open group") esc.length
          else do
            checklookbehindgroup s (intOf 10 (esc.drop 1))
            pure (EscR.ret (.groupref (intOf 10 (esc.drop 1))))
        else err (lit "invalid group reference " ++ dec (intOf 10 (esc.drop 1))) ((esc.length : Int) - 1) : M Tk EscR) t)) (fun r s' => obs (finishEsc r s')) = onto t (refSpec s t i j (intOf 10 (esc.drop 1))) := by
  generalize intOf 10 (esc.drop 1) = g
  unfold refSpec andThen
  by_cases h1 : g < s.groups
  · have h1' : ¬s.groupwidths.length ≤ g := Nat.not_le.2 h1
    rw [if_pos h1, if_neg h1']
    by_cases h2 : checkgroup s g = true
    · have h2' : ¬(!checkgroup s g) = true := by simp [h2]
      have h2'' : ¬checkgroup s g = false := by simp [h2]
      rw [if_neg h2', if_neg h2'', obs_bind]
      have hlb := lookbehindLaw_proven s g t j h
      cases h3 : s.lookbehindgroups with
      | none =>
        rw [hlb.1 h3]
        simp only [Option.any_none, Bool.false_eq_true, if_false]
        simp only [obs, M.pure_app, finishEsc, onto, Except.map]
        rw [← h.2]
      | some lb =>
        by_cases h4 : lb ≤ g
        · rw [(hlb.2 lb h3).2.1 h2 h4]
          simp [obs, onto, Except.map, h4]
        · rw [(hlb.2 lb h3).2.2 h2 (Nat.not_le.1 h4)]
          simp only [Option.any_some, h4, decide_false, Bool.false_eq_true, if_false]
          simp only [obs, M.pure_app, finishEsc, onto, Except.map]
          rw [← h.2]
    · have h2' : (!checkgroup s g) = true := by simpa using h2
      have h2'' : checkgroup s g = false := by simpa using h2
      rw [if_pos h2', if_pos h2'', obs_err h]
      simp only [onto, Except.map]
      congr 2
      omega
  · have h1' : s.groupwidths.length ≤ g := Nat.not_lt.1 h1
    rw [if_neg h1, if_pos h1', obs_err h]
    simp only [onto, Except.map]
    congr 2
    omega

/-- The one-character token in a set at `i`, as `whileText` reads it. -/
theorem inSet_while (set : Nat → Bool) {s : Str} {i : Nat} (hl : ¬lone s i) :
    (inSet set (tokAt s i) = true ∧ ∃ d r, s.drop i = d :: r ∧ d ≠ 92 ∧ set d = true ∧
      tokAt s i = some [d] ∧ whileText set 1 (s.drop i) = [d]) ∨
    (inSet set (tokAt s i) = false ∧ whileText set 1 (s.drop i) = []) := by
  rw [inSet_tokAt set hl]
  match hd : s.drop i with
  | [] => right; simp [whileText]
  | c :: r =>
    by_cases hc : (set c && c != 92) = true
    · left
      have : set c = true ∧ c ≠ 92 := by simpa using hc
      exact ⟨hc, c, r, rfl, this.2, this.1, tokAt_cons hd this.2, by simp [whileText, List.takeWhile_cons, hc]⟩
    · right
      exact ⟨by simpa using hc, by simp [whileText, List.takeWhile_cons, hc]⟩

theorem digitVal_dec {c : Nat} (h : isDigit c = true) : digitVal c = c - 48 := by simp [digitVal, h]
theorem isDigit_of_oct {c : Nat} (h : isOct c = true) : isDigit c = true := by
  simp only [isOct, isDigit, Bool.and_eq_true, decide_eq_true_eq] at *; omega

theorem digit_law (s : GS) (c : Nat) (hc : isDigit c = true) {t : Tk} {i : Nat} (h : At t i) :
    andThen (obs (digitBranch s [92, c] t)) (fun r s' => obs (finishEsc r s')) = onto t (digitSpec s t i c) := by
  unfold digitBranch digitSpec andThen
  simp only
  rw [obs_bind, obs_get]
  simp only [at_next h]
  have e1 : intOf 10 (([92, c] : Str).drop 1) = c - 48 := by simp [intOf, digitVal_dec hc]
  rcases inSet_while isDigit h.1 with ⟨h1, d, r, hd, h9, hdig, htok, hw⟩ | ⟨h1, hw⟩
  · simp only [h1, if_true, hw]
    rw [obs_bind, obs_get_ h]
    have he : tokEnd t.dec i = i + 1 := by simp [tokEnd, htok]
    rw [he]
    by_cases hl : lone t.dec (i + 1)
    · simp only [hl, if_true]; rfl
    · have hs := at_stand t _ hl
      simp only [hl, if_false, htok, Option.getD_some]
      rw [obs_bind, obs_get]
      simp only [at_next hs, dec_stand, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      have e2 : intOf 10 (([92, c, d] : Str).drop 1) = (c - 48) * 10 + (d - 48) := by
        simp [intOf, digitVal_dec hc, digitVal_dec hdig]
      by_cases h2 : isOct c = true ∧ isOct d = true
      · simp only [h2.1, h2.2, Bool.and_self, Bool.true_and, and_self, if_true]
        rcases inSet_while isOct hl with ⟨h3, e, r', hd', h9', hoct, htok', hw'⟩ | ⟨h3, hw'⟩
        · simp only [h3, if_true, hw']
          rw [obs_bind, obs_get_ hs]
          have he' : tokEnd t.dec (i + 1) = i + 2 := by simp [tokEnd, htok']
          rw [dec_stand, he']
          by_cases hl2 : lone t.dec (i + 2)
          · simp only [hl2, if_true]; rfl
          · have hs2 := at_stand t _ hl2
            simp only [hl2, if_false, htok', Option.getD_some, stand_stand, List.cons_append, List.nil_append,
              List.drop_succ_cons, List.drop_zero, M.ite_app]
            have e3 : intOf 8 [c, d, e] = ((c - 48) * 8 + (d - 48)) * 8 + (e - 48) := by
              simp [intOf, digitVal_dec hc, digitVal_dec hdig, digitVal_dec (isDigit_of_oct hoct)]
            rw [e3]
            by_cases hv : ((c - 48) * 8 + (d - 48)) * 8 + (e - 48) > 255
            · have := octalError_law (α := EscR) (i := i) c [d, e] hs2 rfl
              simp only [List.cons_append, List.nil_append] at this
              rw [if_pos hv, if_pos hv, this]
              rfl
            · rw [if_neg hv, if_neg hv]
              rfl
        · simp only [h3, Bool.false_eq_true, if_false, hw']
          rw [← e2]
          exact ref_law s hs (i := i) [92, c, d] (by simp)
      · have h3 : ∀ x, (isOct c && isOct d && x) = false := by
          intro x
          cases h4 : isOct c <;> cases h5 : isOct d <;> simp_all
        simp only [h3, h2, if_false, Bool.false_eq_true]
        rw [← e2]
        exact ref_law s hs (i := i) [92, c, d] (by simp)
  · simp only [h1, Bool.false_eq_true, if_false, hw]
    rw [← e1]
    exact ref_law s h (i := i) [92, c] (by simp)

/-- `_escape(source, escape, state)`, `Lib/re/_parser.py:372-447`, for every escape `\c`, every text (`str` or
bytes), every position after it and every state: the code, where reading goes on, and every exception with
its text and position (`escapeSpec`). It differs from `_class_escape` in the places `\A \b \B \z \Z`, in
`\0`, which takes up to two octal digits, and in `\1` to `\9`: with two more digits, all three octal, it is a
character (at most 0o377); otherwise the group of one or two digits, which must exist ('invalid group
reference N', after the backslash), be closed ('cannot refer to an open group', at the backslash) and, in a
lookbehind, be opened before it (after the reference). The state is read and not changed. -/
def EscapeLaw : Prop :=
  ∀ (E : Env) (s : GS) (t : Tk) (i c : Nat), At t i →
    obs (escape_ E [92, c] s t) = onto t (escapeSpec E s t i c)

theorem escapeLaw_proven : EscapeLaw := by
  intro E s t i c h
  have hself : ∀ n : Node, (.ok (n, t) : Except Exc (Node × Tk)) = onto t (.ok (n, i)) := by
    intro n; simp only [onto, Except.map]; rw [← h.2]
  unfold escape_ escapeSpec
  rw [escapesGet_eq, categoriesGet_eq]
  cases h1 : classEsc.lookup c with
  | some k => exact hself _
  | none =>
    cases h2 : atEsc.lookup c with
    | some a => exact hself _
    | none =>
      cases h3 : charEsc.lookup c with
      | some v => exact hself _
      | none =>
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [obs_bind, obs_get]
        simp only
        rw [obs_then]
        simp only [M.ite_app, onto_ite]
        by_cases c1 : c = 120
        · simp only [c1, if_true]; exact hexBranch_law 2 120 h
        simp only [c1, if_false]
        by_cases c2 : c = 117 ∧ t.istext = true
        · simp only [c2, and_self, if_true]; exact hexBranch_law 4 117 h
        simp only [c2, if_false]
        by_cases c3 : c = 85 ∧ t.istext = true
        · simp only [c3, and_self, if_true]; exact hexBranch_law 8 85 h
        simp only [c3, if_false]
        by_cases c4 : c = 78 ∧ t.istext = true
        · simp only [c4, and_self, if_true]; exact nameBranch_law E h
        simp only [c4, if_false]
        by_cases c5 : c = 48
        · subst c5
          simp only [if_true]
          rw [obs_bind, obs_getwhile isOct 2 h]
          have e0 : ∀ x : Str, intOf 8 (([92, 48] ++ x).drop 1) = intOf 8 x := by
            intro x; simp [intOf, digitVal, isDigit]
          by_cases hl : lone t.dec (i + (whileText isOct 2 (t.dec.drop i)).length)
          · simp only [hl, if_true]; rfl
          · simp only [hl, if_false, obs_pure, e0]; rfl
        simp only [c5, if_false]
        by_cases c6 : isDigit c = true
        · simp only [c6, if_true]; exact digit_law s c c6 h
        simp only [c6, Bool.false_eq_true, if_false]
        rw [plain_law c h]
        split
        · rfl
        · exact hself _

/-! ### `_uniq` -/

theorem uniq_snoc {α : Type} [BEq α] (l : List α) (x : α) :
    uniq (l ++ [x]) = if (uniq l).contains x then uniq l else uniq l ++ [x] := by
  unfold uniq
  rw [List.foldl_append]
  rfl

theorem snoc_ind {α : Type} {P : List α → Prop} (nil : P []) (snoc : ∀ l y, P l → P (l ++ [y])) (l : List α) :
    P l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons x r ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-- `_uniq(items)`, `Lib/re/_parser.py:449-450`: exactly the items that no equal item comes before, in their
order; so the same items, none twice, and a list without repeats is unchanged. For items whose `==` is
equality, as the tuples of a set's codes are. -/
def UniqLaw : Prop :=
  ∀ (α : Type) [BEq α] [LawfulBEq α] (l : List α),
    uniq l = (l.zipIdx.filter fun p => !(l.take p.2).contains p.1).map (·.1) ∧
    (uniq l).Nodup ∧ (∀ x, x ∈ uniq l ↔ x ∈ l) ∧ (l.Nodup → uniq l = l)

theorem uniq_mem {α : Type} [BEq α] [LawfulBEq α] (l : List α) : ∀ x, x ∈ uniq l ↔ x ∈ l := by
  induction l using snoc_ind with
  | nil => intro x; rfl
  | snoc l y ih =>
    intro x
    rw [uniq_snoc]
    by_cases h : (uniq l).contains y = true
    · have hy : y ∈ l := (ih y).1 (by simpa using h)
      rw [if_pos h, ih x]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · exact .inl
      · rintro (h | rfl)
        · exact h
        · exact hy
    · rw [if_neg h]
      simp [ih x]

theorem uniqLaw_proven : UniqLaw := by
  intro α _ _ l
  have h1 : uniq l = (l.zipIdx.filter fun p => !(l.take p.2).contains p.1).map (·.1) := by
    induction l using snoc_ind with
    | nil => rfl
    | snoc l y ih =>
      have hc : (uniq l).contains y = l.contains y := by
        rw [Bool.eq_iff_iff]; simp [uniq_mem]
      have hf : (l.zipIdx.filter fun p => !((l ++ [y]).take p.2).contains p.1) =
          l.zipIdx.filter fun p => !(l.take p.2).contains p.1 := by
        apply List.filter_congr
        intro p hp
        have : p.2 < l.length := by
          have := List.mem_zipIdx hp
          omega
        rw [List.take_append_of_le_length (Nat.le_of_lt this)]
      rw [uniq_snoc, hc, List.zipIdx_append, List.filter_append, List.map_append, hf, ← ih]
      have ht : (l ++ [y]).take l.length = l := by simp
      by_cases h : l.contains y = true
      · have h' : y ∈ l := by simpa using h
        simp [h, h', ht]
      · have h' : y ∉ l := by simpa using h
        simp [h, h', ht]
  refine ⟨h1, ?_, uniq_mem l, ?_⟩
  · clear h1
    induction l using snoc_ind with
    | nil => exact List.nodup_nil
    | snoc l y ih =>
      rw [uniq_snoc]
      by_cases h : (uniq l).contains y = true
      · rw [if_pos h]; exact ih
      · rw [if_neg h]
        have h' : y ∉ uniq l := by simpa using h
        rw [List.nodup_append]
        exact ⟨ih, by simp, by intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact h' ha⟩
  · clear h1
    induction l using snoc_ind with
    | nil => intro _; rfl
    | snoc l y ih =>
      intro hn
      rw [List.nodup_append] at hn
      have hy : y ∉ l := fun h => hn.2.2 y h y (by simp) rfl
      have h' : ¬(uniq l).contains y = true := by simpa [uniq_mem] using hy
      rw [uniq_snoc, if_neg h', ih hn.1]

/-! ### `fix_flags` -/

/-- `fix_flags(src, flags)`, `Lib/re/_parser.py:946-960`, every outcome. For a `str`: LOCALE is refused,
before anything else; without ASCII, UNICODE is added; ASCII with UNICODE is refused; ASCII alone is left as
it is. For bytes: UNICODE is refused; LOCALE with ASCII is refused; anything else is left as it is. -/
def FixFlagsLaw : Prop :=
  ∀ f : Nat,
    let l := f &&& FLAG_LOCALE ≠ 0
    let a := f &&& FLAG_ASCII ≠ 0
    let u := f &&& FLAG_UNICODE ≠ 0
    (l → fixFlags true f = .error (.value (lit "cannot use LOCALE flag with a str pattern"))) ∧
    (¬l → ¬a → fixFlags true f = .ok (f ||| FLAG_UNICODE)) ∧
    (¬l → a → u → fixFlags true f = .error (.value (lit "ASCII and UNICODE flags are incompatible"))) ∧
    (¬l → a → ¬u → fixFlags true f = .ok f) ∧
    (u → fixFlags false f = .error (.value (lit "cannot use UNICODE flag with a bytes pattern"))) ∧
    (¬u → l → a → fixFlags false f = .error (.value (lit "ASCII and LOCALE flags are incompatible"))) ∧
    (¬u → ¬(l ∧ a) → fixFlags false f = .ok f)

theorem fixFlagsLaw_proven : FixFlagsLaw := by
  intro f l a u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [fixFlags, l, a, u]

/-! ### `_parse_flags` -/

/-- The flag letters and their bits. -/
def flagBits : List (Nat × Nat) :=
  [(105, FLAG_IGNORECASE), (76, FLAG_LOCALE), (109, FLAG_MULTILINE), (115, FLAG_DOTALL), (120, FLAG_VERBOSE),
   (97, FLAG_ASCII), (117, FLAG_UNICODE)]

/-- The flags of `(?...`, letter `c` read and the text `rest` from `i` on: the bits and the character that
ends them, and the position after it. `add` holds the bits so far. -/
def onSpec (t : Tk) (add c : Nat) : Str → Nat → Except Exc (Nat × Nat × Nat)
  | rest, i =>
    let f := (flagBits.lookup c).getD 0
    if t.istext ∧ c = 76 then
      .error (perr t (lit "bad inline flags: cannot use 'L' flag with a str pattern") i)
    else if ¬t.istext ∧ c = 117 then
      .error (perr t (lit "bad inline flags: cannot use 'u' flag with a bytes pattern") i)
    else if (c = 97 ∨ c = 76 ∨ c = 117) ∧ (add ||| f) &&& TYPE_FLAGS ≠ f then
      .error (perr t (lit "bad inline flags: flags 'a', 'u' and 'L' are incompatible") i)
    else match rest with
      | [] => .error (perr t (lit "missing -, : or )") i)
      | x :: r =>
        if x = 92 then
          if r.drop 1 = [92] then .error (badEnd t) else .error (perr t (lit "missing -, : or )") i)
        else if r = [92] then .error (badEnd t)
        else if x = 41 ∨ x = 45 ∨ x = 58 then .ok (add ||| f, x, i + 1)
        else if (flagBits.lookup x).isSome then onSpec t (add ||| f) x r (i + 1)
        else if isAlpha x then .error (perr t (lit "unknown flag") i)
        else .error (perr t (lit "missing -, : or )") i)

/-- The flags after the `-`. -/
def offSpec (t : Tk) (del c : Nat) : Str → Nat → Except Exc (Nat × Nat)
  | rest, i =>
    if c = 97 ∨ c = 76 ∨ c = 117 then
      .error (perr t (lit "bad inline flags: cannot turn off flags 'a', 'u' and 'L'") i)
    else
      let del := del ||| (flagBits.lookup c).getD 0
      match rest with
      | [] => .error (perr t (lit "missing :") i)
      | x :: r =>
        if x = 92 then
          if r.drop 1 = [92] then .error (badEnd t) else .error (perr t (lit "missing :") i)
        else if r = [92] then .error (badEnd t)
        else if x = 58 then .ok (del, i + 1)
        else if (flagBits.lookup x).isSome then offSpec t del x r (i + 1)
        else if isAlpha x then .error (perr t (lit "unknown flag") i)
        else .error (perr t (lit "missing :") i)

/-- What the group's flags are: global ones, or those on and off for the group; and the position after
the `)` or `:`. -/
inductive FlagR where
  | glob (add j : Nat)
  | inner (add del j : Nat)
  deriving Repr, DecidableEq

/-- `_parse_flags(source, state, c)` with the tokenizer at `i`, after `c`. -/
def flagsSpec (t : Tk) (i c : Nat) : Except Exc FlagR :=
  let off (add i : Nat) : Except Exc FlagR :=
    let first : Except Exc (Nat × Nat) :=
      match t.dec.drop i with
      | [] => .error (perr t (lit "missing flag") i)
      | x :: r =>
        if x = 92 then
          if r.drop 1 = [92] then .error (badEnd t) else .error (perr t (lit "missing flag") i)
        else if r = [92] then .error (badEnd t)
        else if (flagBits.lookup x).isSome then offSpec t 0 x r (i + 1)
        else if isAlpha x then .error (perr t (lit "unknown flag") i)
        else .error (perr t (lit "missing flag") i)
    match first with
    | .error e => .error e
    | .ok (del, j) =>
      if add &&& del ≠ 0 then .error (perr t (lit "bad inline flags: flag turned on and off") ((j : Int) - 1))
      else .ok (.inner add del j)
  if c = 45 then off 0 i
  else match onSpec t 0 c (t.dec.drop i) i with
    | .error e => .error e
    | .ok (add, x, j) =>
      if x = 41 then .ok (.glob add j)
      else if x = 45 then off add j
      else .ok (.inner add 0 j)

theorem onSpec_stand (t : Tk) (j : Nat) : ∀ (r : Str) (a x k : Nat), onSpec (stand t j) a x r k = onSpec t a x r k := by
  intro r
  induction r with
  | nil => intro a x k; rw [onSpec, onSpec]; rfl
  | cons y r ih => intro a x k; rw [onSpec, onSpec]; simp only [ih, perr_stand, badEnd_stand, istext_stand]

theorem offSpec_stand (t : Tk) (j : Nat) : ∀ (r : Str) (a x k : Nat), offSpec (stand t j) a x r k = offSpec t a x r k := by
  intro r
  induction r with
  | nil => intro a x k; rw [offSpec, offSpec]; rfl
  | cons y r ih => intro a x k; rw [offSpec, offSpec]; simp only [ih, perr_stand, badEnd_stand]

theorem flagOf_eq (c : Nat) : flagOf [c] = flagBits.lookup c := by
  unfold flagOf
  split <;> rename_i h <;> simp only [List.cons.injEq, and_true] at h
  all_goals first
    | subst h; rfl
    | skip
  simp only [flagBits, List.lookup]
  repeat' split
  all_goals first | rfl | (rename_i hh; simp only [beq_iff_eq] at hh; subst hh; simp_all)

theorem flag_cases {c f : Nat} (h : flagBits.lookup c = some f) :
    (c = 105 ∧ f = 2) ∨ (c = 76 ∧ f = 4) ∨ (c = 109 ∧ f = 8) ∨ (c = 115 ∧ f = 16) ∨ (c = 120 ∧ f = 64) ∨
      (c = 97 ∧ f = 256) ∨ (c = 117 ∧ f = 32) := by
  simp only [flagBits, List.lookup] at h
  repeat' split at h
  all_goals first
    | (rename_i hh; simp only [beq_iff_eq] at hh; subst hh; cases h; simp [FLAG_IGNORECASE, FLAG_LOCALE,
        FLAG_MULTILINE, FLAG_DOTALL, FLAG_VERBOSE, FLAG_ASCII, FLAG_UNICODE])
    | cases h

theorem flag_type {c f : Nat} (h : flagBits.lookup c = some f) :
    (f &&& TYPE_FLAGS ≠ 0 ↔ c = 97 ∨ c = 76 ∨ c = 117) ∧ f &&& GLOBAL_FLAGS = 0 := by
  rcases flag_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

theorem alpha_one (x : Nat) : strIsAlpha [x] = isAlpha x := by simp [strIsAlpha]
theorem alpha_esc (d : Nat) : strIsAlpha [92, d] = false := by
  have : isAlpha 92 = false := by decide +kernel
  simp [strIsAlpha, this]
theorem flagOf_esc (d : Nat) : flagOf [92, d] = none := rfl

/-- The token at `i`, given the text from there on. -/
theorem tok_cons {s : Str} {i x : Nat} {r : Str} (hl : ¬lone s i) (h : s.drop i = x :: r) :
    (x ≠ 92 ∧ tokAt s i = some [x] ∧ tokEnd s i = i + 1 ∧ (lone s (i + 1) ↔ r = [92])) ∨
    (x = 92 ∧ ∃ d, tokAt s i = some [92, d] ∧ tokEnd s i = i + 2 ∧ (lone s (i + 2) ↔ r.drop 1 = [92])) := by
  by_cases hx : x = 92
  · right
    subst hx
    cases r with
    | nil => exact absurd h hl
    | cons d r =>
      have ht : tokAt s i = some [92, d] := by simp [tokAt, h]
      refine ⟨rfl, d, ht, by simp [tokEnd, ht], ?_⟩
      rw [lone, ← List.drop_drop, h]; simp
  · left
    have ht := tokAt_cons h hx
    refine ⟨hx, ht, by simp [tokEnd, ht], ?_⟩
    rw [lone, ← List.drop_drop, h]; simp

theorem flagsOn_law : ∀ (fuel : Nat) (t : Tk) (i c add f : Nat), At t i → flagBits.lookup c = some f →
    (t.dec.drop i).length < fuel →
    obs (flagsOn fuel [c] add t) =
      (onSpec t add c (t.dec.drop i) i).map fun r => ((r.1, [r.2.1]), stand t r.2.2) := by
  intro fuel
  induction fuel with
  | zero => intro t i c add f _ _ hf; omega
  | succ fuel ih =>
    intro t i c add f h hc hf
    unfold flagsOn onSpec
    rw [flagOf_eq, hc]
    simp only [List.cons.injEq, and_true, Option.getD_some]
    rw [obs_bind, obs_get]
    simp only [M.ite_app]
    by_cases h1 : t.istext = true ∧ c = 76
    · rw [if_pos h1, if_pos h1, obs_err h]; simp [Except.map]
    simp only [h1, if_false]
    rw [obs_bind, obs_get]
    simp only [M.ite_app]
    by_cases h2 : ¬t.istext = true ∧ c = 117
    · rw [if_pos h2, if_pos h2, obs_err h]; simp [Except.map]
    simp only [h2, if_false, (flag_type hc).1]
    by_cases h3 : (c = 97 ∨ c = 76 ∨ c = 117) ∧ (add ||| f) &&& TYPE_FLAGS ≠ f
    · rw [if_pos h3, if_pos h3, obs_err h]; simp [Except.map]
    simp only [h3, if_false]
    rw [obs_bind, obs_get_ h]
    obtain ⟨rest, hr⟩ : ∃ rest, t.dec.drop i = rest := ⟨_, rfl⟩
    rw [hr] at hf ⊢
    cases rest with
    | nil =>
      have ht : tokAt t.dec i = none := by simp [tokAt, hr]
      rw [ht, tokEnd_none ht, if_neg h.1]
      simp only
      rw [obs_err (at_stand t i h.1)]; simp [Except.map, perr_stand]
    | cons x r =>
      rcases tok_cons h.1 hr with ⟨hx, ht, he, hlone⟩ | ⟨hx, d, ht, he, hlone⟩
      · rw [he, ht]
        simp only [hx, if_false]
        by_cases hl : lone t.dec (i + 1)
        · simp only [hl, if_true, hlone.1 hl]; rfl
        have hrne : ¬r = [92] := fun e => hl (hlone.2 e)
        have hs := at_stand t _ hl
        simp only [hl, hrne, if_false, List.cons.injEq, and_true, M.ite_app]
        by_cases h4 : x = 41 ∨ x = 45 ∨ x = 58
        · simp only [h4, if_true]; rfl
        simp only [h4, if_false, flagOf_eq]
        cases h5 : flagBits.lookup x with
        | none =>
          simp only [Option.isNone_none, Option.isSome_none, if_true, Bool.false_eq_true, if_false, alpha_one]
          rw [obs_err hs]
          have e : (((i + 1 : Nat) : Int) - ([x] : Str).length) = i := by simp
          rw [e, perr_stand]
          split <;> rfl
        | some f' =>
          simp only [Option.isNone_some, Option.isSome_some, Bool.false_eq_true, if_false, if_true]
          have hd : t.dec.drop (i + 1) = r := drop_succ hr
          rw [ih (stand t (i + 1)) (i + 1) x (add ||| f) f' hs h5 (by rw [dec_stand, hd]; simp at hf; omega)]
          rw [dec_stand, hd, onSpec_stand]
          rfl
      · subst hx
        rw [he, ht]
        simp only [if_true]
        by_cases hl : lone t.dec (i + 2)
        · simp only [hl, if_true, hlone.1 hl]; rfl
        have hrne : ¬r.drop 1 = [92] := fun e => hl (hlone.2 e)
        have hs := at_stand t _ hl
        simp only [hl, hrne, if_false, M.ite_app, flagOf_esc, alpha_esc, Option.isNone_none, if_true,
          List.cons.injEq, reduceCtorEq, and_false, or_self, Bool.false_eq_true]
        rw [obs_err hs]
        have e : (((i + 2 : Nat) : Int) - ([92, d] : Str).length) = i := by simp
        rw [e, perr_stand]
        rfl

theorem flagsOff_law : ∀ (fuel : Nat) (t : Tk) (i c del f : Nat), At t i → flagBits.lookup c = some f →
    (t.dec.drop i).length < fuel →
    obs (flagsOff fuel [c] del t) = (offSpec t del c (t.dec.drop i) i).map fun r => (r.1, stand t r.2) := by
  intro fuel
  induction fuel with
  | zero => intro t i c add f _ _ hf; omega
  | succ fuel ih =>
    intro t i c del f h hc hf
    unfold flagsOff offSpec
    rw [flagOf_eq, hc]
    simp only [Option.getD_some, M.ite_app, (flag_type hc).1]
    by_cases h3 : c = 97 ∨ c = 76 ∨ c = 117
    · simp only [h3, if_true]
      rw [obs_err h]; simp [Except.map]
    simp only [h3, if_false]
    rw [obs_bind, obs_get_ h]
    obtain ⟨rest, hr⟩ : ∃ rest, t.dec.drop i = rest := ⟨_, rfl⟩
    rw [hr] at hf ⊢
    cases rest with
    | nil =>
      have ht : tokAt t.dec i = none := by simp [tokAt, hr]
      rw [ht, tokEnd_none ht, if_neg h.1]
      simp only
      rw [obs_err (at_stand t i h.1)]; simp [Except.map, perr_stand]
    | cons x r =>
      rcases tok_cons h.1 hr with ⟨hx, ht, he, hlone⟩ | ⟨hx, d, ht, he, hlone⟩
      · rw [he, ht]
        simp only [hx, if_false]
        by_cases hl : lone t.dec (i + 1)
        · simp only [hl, if_true, hlone.1 hl]; rfl
        have hrne : ¬r = [92] := fun e => hl (hlone.2 e)
        have hs := at_stand t _ hl
        simp only [hl, hrne, if_false, List.cons.injEq, and_true, M.ite_app]
        by_cases h4 : x = 58
        · simp only [h4, if_true]; rfl
        simp only [h4, if_false, flagOf_eq]
        cases h5 : flagBits.lookup x with
        | none =>
          simp only [Option.isNone_none, Option.isSome_none, if_true, Bool.false_eq_true, if_false, alpha_one]
          rw [obs_err hs]
          have e : (((i + 1 : Nat) : Int) - ([x] : Str).length) = i := by simp
          rw [e, perr_stand]
          split <;> rfl
        | some f' =>
          simp only [Option.isNone_some, Option.isSome_some, Bool.false_eq_true, if_false, if_true]
          have hd : t.dec.drop (i + 1) = r := drop_succ hr
          rw [ih (stand t (i + 1)) (i + 1) x (del ||| f) f' hs h5 (by rw [dec_stand, hd]; simp at hf; omega)]
          rw [dec_stand, hd, offSpec_stand]
          rfl
      · subst hx
        rw [he, ht]
        simp only [if_true]
        by_cases hl : lone t.dec (i + 2)
        · simp only [hl, if_true, hlone.1 hl]; rfl
        have hrne : ¬r.drop 1 = [92] := fun e => hl (hlone.2 e)
        have hs := at_stand t _ hl
        simp only [hl, hrne, if_false, M.ite_app, flagOf_esc, alpha_esc, Option.isNone_none, if_true,
          List.cons.injEq, reduceCtorEq, and_false, or_self, Bool.false_eq_true]
        rw [obs_err hs]
        have e : (((i + 2 : Nat) : Int) - ([92, d] : Str).length) = i := by simp
        rw [e, perr_stand]
        rfl

theorem onSpec_noGlobal (t : Tk) : ∀ (rest : Str) (add c i a x j f : Nat), flagBits.lookup c = some f →
    add &&& GLOBAL_FLAGS = 0 → onSpec t add c rest i = .ok (a, x, j) → a &&& GLOBAL_FLAGS = 0 := by
  intro rest
  induction rest with
  | nil =>
    intro add c i a x j f _ _ h
    unfold onSpec at h
    simp only at h
    repeat' split at h
    all_goals cases h
  | cons y r ih =>
    intro add c i a x j f hc ha h
    have hz : (add ||| f) &&& GLOBAL_FLAGS = 0 := by
      rw [Nat.and_or_distrib_right, ha, (flag_type hc).2]; rfl
    unfold onSpec at h
    simp only [hc, Option.getD_some] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact hz)
      | (rename_i h5
         obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.1 h5
         exact ih _ _ _ _ _ _ _ hf' hz h)

theorem offSpec_noGlobal (t : Tk) : ∀ (rest : Str) (del c i a j f : Nat), flagBits.lookup c = some f →
    del &&& GLOBAL_FLAGS = 0 → offSpec t del c rest i = .ok (a, j) → a &&& GLOBAL_FLAGS = 0 := by
  intro rest
  induction rest with
  | nil =>
    intro add c i a j f _ _ h
    unfold offSpec at h
    simp only at h
    repeat' split at h
    all_goals cases h
  | cons y r ih =>
    intro add c i a j f hc ha h
    have hz : (add ||| f) &&& GLOBAL_FLAGS = 0 := by
      rw [Nat.and_or_distrib_right, ha, (flag_type hc).2]; rfl
    unfold offSpec at h
    simp only [hc, Option.getD_some] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact hz)
      | (rename_i h5
         obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.1 h5
         exact ih _ _ _ _ _ _ hf' hz h)

/-- No lone backslash where a flag loop stopped. -/
theorem onSpec_stop (t : Tk) : ∀ (rest : Str) (add c i a x j : Nat), t.dec.drop i = rest →
    onSpec t add c rest i = .ok (a, x, j) → ¬lone t.dec j ∧ (x = 41 ∨ x = 45 ∨ x = 58) := by
  intro rest
  induction rest with
  | nil =>
    intro add c i a x j _ h
    unfold onSpec at h
    simp only at h
    repeat' split at h
    all_goals cases h
  | cons y r ih =>
    intro add c i a x j hd h
    have hd' := drop_succ hd
    unfold onSpec at h
    simp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rename_i h1 h2; exact ⟨by rw [lone, hd']; exact h1, h2⟩)
      | exact ih _ _ _ _ _ _ hd' h

theorem offSpec_stop (t : Tk) : ∀ (rest : Str) (del c i a j : Nat), t.dec.drop i = rest →
    offSpec t del c rest i = .ok (a, j) → ¬lone t.dec j := by
  intro rest
  induction rest with
  | nil =>
    intro add c i a j _ h
    unfold offSpec at h
    simp only at h
    repeat' split at h
    all_goals cases h
  | cons y r ih =>
    intro add c i a j hd h
    have hd' := drop_succ hd
    unfold offSpec at h
    simp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rename_i h1 _; rw [lone, hd']; exact h1)
      | exact ih _ _ _ _ _ hd' h

/-- The part of `_parse_flags` after the flags to add, when `-` ended them (:918-944). -/
def offSpecTop (t : Tk) (add i : Nat) : Except Exc FlagR :=
  let first : Except Exc (Nat × Nat) :=
    match t.dec.drop i with
    | [] => .error (perr t (lit "missing flag") i)
    | x :: r =>
      if x = 92 then
        if r.drop 1 = [92] then .error (badEnd t) else .error (perr t (lit "missing flag") i)
      else if r = [92] then .error (badEnd t)
      else if (flagBits.lookup x).isSome then offSpec t 0 x r (i + 1)
      else if isAlpha x then .error (perr t (lit "unknown flag") i)
      else .error (perr t (lit "missing flag") i)
  match first with
  | .error e => .error e
  | .ok (del, j) =>
    if add &&& del ≠ 0 then .error (perr t (lit "bad inline flags: flag turned on and off") ((j : Int) - 1))
    else .ok (.inner add del j)

/-- The result of the tokenizer part of `_parse_flags`. -/
def flagRes : FlagR → Option (Nat × Nat) × Nat
  | .glob add _ => (none, add)
  | .inner add del _ => (some (add, del), 0)

def FlagR.pos : FlagR → Nat
  | .glob _ j | .inner _ _ j => j

theorem offTop_law (add : Nat) {t : Tk} {i fuel : Nat} (h : At t i) (hf : t.dec.length < fuel) :
    obs ((do
      let del ← (do
        match ← get_ with
        | none => err (lit "missing flag")
        | some char =>
          if (flagOf char).isNone then
            err (if strIsAlpha char then lit "unknown flag" else lit "missing flag") char.length
          else flagsOff fuel char 0)
      if (del &&& GLOBAL_FLAGS) ≠ 0 then
        err (lit "bad inline flags: cannot turn off global flag") 1
      else if (add &&& del) ≠ 0 then
        err (lit "bad inline flags: flag turned on and off") 1
      else pure (some (add, del), 0) : M Tk (Option (Nat × Nat) × Nat)) t) =
      (offSpecTop t add i).map fun r => (flagRes r, stand t r.pos) := by
  rw [obs_then, obs_then, obs_get_ h]
  unfold offSpecTop
  obtain ⟨rest, hr⟩ : ∃ rest, t.dec.drop i = rest := ⟨_, rfl⟩
  have hlen : (t.dec.drop i).length ≤ t.dec.length := by rw [List.length_drop]; omega
  rw [hr] at hlen ⊢
  cases rest with
  | nil =>
    have ht : tokAt t.dec i = none := by simp [tokAt, hr]
    rw [ht, tokEnd_none ht, if_neg h.1]
    simp only [andThen]
    rw [obs_err (at_stand t i h.1)]; simp [Except.map, perr_stand]
  | cons x r =>
    rcases tok_cons h.1 hr with ⟨hx, ht, he, hlone⟩ | ⟨hx, d, ht, he, hlone⟩
    · rw [he, ht]
      simp only [hx, if_false]
      by_cases hl : lone t.dec (i + 1)
      · simp only [hl, if_true, hlone.1 hl]; rfl
      have hrne : ¬r = [92] := fun e => hl (hlone.2 e)
      have hs := at_stand t _ hl
      simp only [hl, hrne, if_false, M.ite_app, flagOf_eq, andThen]
      cases h5 : flagBits.lookup x with
      | none =>
        simp only [Option.isNone_none, Option.isSome_none, if_true, Bool.false_eq_true, if_false, alpha_one]
        rw [obs_err hs]
        have e : (((i + 1 : Nat) : Int) - ([x] : Str).length) = i := by simp
        rw [e, perr_stand]
        by_cases ha : isAlpha x = true
        · simp only [ha, if_true]; rfl
        · simp only [ha, if_false]; rfl
      | some f' =>
        simp only [Option.isNone_some, Option.isSome_some, Bool.false_eq_true, if_false, if_true]
        have hd : t.dec.drop (i + 1) = r := drop_succ hr
        rw [flagsOff_law fuel (stand t (i + 1)) (i + 1) x 0 f' hs h5
          (by rw [dec_stand, hd]; simp at hlen; omega), dec_stand, hd]
        have hsw := offSpec_stand t (i + 1) r 0 x (i + 1)
        rw [hsw]
        cases hq : offSpec t 0 x r (i + 1) with
        | error e => rfl
        | ok p =>
          obtain ⟨del, j⟩ := p
          have g0 := offSpec_noGlobal t r 0 x (i + 1) del j f' h5 (by simp) hq
          have hl2 := offSpec_stop t r 0 x (i + 1) del j hd hq
          have hs2 := at_stand t _ hl2
          simp only [Except.map, g0, ne_eq, not_true_eq_false, if_false, stand_stand]
          by_cases ho : add &&& del = 0
          · simp only [ho, not_true_eq_false, if_false]; rfl
          · simp only [ho, not_false_eq_true, if_true]
            rw [obs_err hs2]; rfl
    · subst hx
      rw [he, ht]
      simp only [if_true]
      by_cases hl : lone t.dec (i + 2)
      · simp only [hl, if_true, hlone.1 hl]; rfl
      have hrne : ¬r.drop 1 = [92] := fun e => hl (hlone.2 e)
      have hs := at_stand t _ hl
      simp only [hl, hrne, if_false, alpha_esc, Bool.false_eq_true, andThen]
      rw [if_pos (show (flagOf [92, d]).isNone = true from rfl), obs_err hs]
      have e : (((i + 2 : Nat) : Int) - ([92, d] : Str).length) = i := by simp
      rw [e, perr_stand]
      rfl

theorem flagsBody_law {t : Tk} {i c : Nat} (h : At t i) (hc : (flagBits.lookup c).isSome ∨ c = 45) :
    obs (flagsBody [c] t) = (flagsSpec t i c).map fun r => (flagRes r, stand t r.pos) := by
  have hoff : ∀ add i, offSpecTop t add i = offSpecTop t add i := fun _ _ => rfl
  unfold flagsBody
  rw [obs_then, obs_get]
  simp only [andThen]
  rw [obs_then]
  by_cases h1 : c = 45
  · subst h1
    simp only [ne_eq, not_true_eq_false, if_false, obs_pure, andThen]
    have e1 : ¬(([45] : Str) = [41]) := by decide
    simp only [e1, if_false, if_true]
    have := offTop_law 0 (fuel := t.dec.length + 2) h (by omega)
    simp only [Nat.zero_and, ne_eq, not_true_eq_false, if_false] at this ⊢
    exact this
  · have h1' : ¬([c] : Str) = [45] := by simpa using h1
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (hc.resolve_right h1)
    simp only [ne_eq, h1', not_false_eq_true, if_true]
    rw [flagsOn_law _ t i c 0 f h hf (by rw [List.length_drop]; omega)]
    unfold flagsSpec
    simp only [h1, if_false]
    cases hq : onSpec t 0 c (t.dec.drop i) i with
    | error e => rfl
    | ok p =>
      obtain ⟨add, x, j⟩ := p
      obtain ⟨hl, hx⟩ := onSpec_stop t _ 0 c i add x j rfl hq
      have hs := at_stand t j hl
      have g0 := onSpec_noGlobal t _ 0 c i add x j f hf (by simp) hq
      simp only [Except.map, andThen]
      rcases hx with rfl | rfl | rfl
      · rfl
      · have e1 : ¬(([45] : Str) = [41]) := by decide
        have e2 : ¬((45 : Nat) = 41) := by decide
        simp only [e1, e2, if_false, if_true, g0, ne_eq, not_true_eq_false]
        have := offTop_law add (fuel := t.dec.length + 2) hs (by rw [dec_stand]; omega)
        simp only [ne_eq] at this
        refine this.trans ?_
        have hsw : offSpecTop (stand t j) add j = offSpecTop t add j := by
          unfold offSpecTop
          simp only [offSpec_stand, perr_stand, badEnd_stand, dec_stand]
        rw [hsw]
        rfl
      · have e1 : ¬(([58] : Str) = [41]) := by decide
        have e2 : ¬(([58] : Str) = [45]) := by decide
        have e3 : ¬((58 : Nat) = 41) := by decide
        have e4 : ¬((58 : Nat) = 45) := by decide
        simp only [e1, e2, e3, e4, if_false, g0, ne_eq, not_true_eq_false]
        rw [obs_then, obs_pure]
        simp [andThen, obs_pure, flagRes, FlagR.pos]

/-- `_parse_flags(source, state, char)`, `Lib/re/_parser.py:886-944`, for every text (`str` or bytes) and
position, `char` being a flag or the `-` that `_parse` calls it for (:830). The letters are read one at a time
(`onSpec`, `offSpec`), each error at the position of the character it is about, or at the end of the text;
`)` gives the global flags, which are added to `state.flags`, and the result is `None`; `:` gives the
flags on and off for the group, and `state` does not change; a flag both on and off is refused at the `:`.
The branches for a global flag (:916-917, :940-941) never run: `re.DEBUG` has no letter. -/
def ParseFlagsLaw : Prop :=
  ∀ (st : St) (i c : Nat), At st.tk i → (flagBits.lookup c).isSome ∨ c = 45 →
    obs (parseFlags [c] st) =
      match flagsSpec st.tk i c with
      | .error e => .error e
      | .ok (.glob add j) =>
        .ok (none, { st with tk := stand st.tk j, gs := { st.gs with flags := st.gs.flags ||| add } })
      | .ok (.inner add del j) => .ok (some (add, del), { st with tk := stand st.tk j })

theorem parseFlagsLaw_proven : ParseFlagsLaw := by
  intro st i c h hc
  have hb := flagsBody_law h hc
  unfold parseFlags
  rw [obs_then]
  have ht : obs (tkM (flagsBody [c]) st) =
      (obs (flagsBody [c] st.tk)).map fun r => (r.1, { st with tk := r.2 }) := by
    unfold tkM
    cases flagsBody [c] st.tk with
    | mk r t => cases r <;> rfl
  rw [ht, hb]
  cases flagsSpec st.tk i c with
  | error e => rfl
  | ok r =>
    cases r with
    | glob add j => rfl
    | inner add del j =>
      simp only [Except.map, andThen, flagRes, FlagR.pos]
      rw [obs_then]
      simp only [M.modify_app, obs, andThen, M.pure_app, Nat.or_zero]

end PyLean.TextLibs.Re.Psr
