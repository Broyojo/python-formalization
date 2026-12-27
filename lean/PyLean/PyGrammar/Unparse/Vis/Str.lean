import PyLean.PyGrammar.Unparse.Vis.World

/-! The string helpers of `Unparser`, Lib/_ast_unparse.py:532-627, on the characters of a `str`. -/

namespace PyLean.PyGrammar.Unparse.Vis

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise)

/-! ### The bodies -/

/-- `escape_char(c)` of `_str_literal_helper`, :538-546. -/
def escapeChar (escapeSpecial : Bool) (c : Nat) : PStr :=
  if !escapeSpecial && (c == 10 || c == 9) then [c]
  else if c == 92 || !printable c then unicodeEscape c
  else [c]

/-- `q in t`. -/
def isIn (q : PStr) : PStr → Bool
  | [] => q.isEmpty
  | c :: t => q.isPrefixOf (c :: t) || isIn q t

/-- `list.sort(key=key)` for a key that is a `bool`: stable. -/
def sortBool (key : PStr → Bool) : List PStr → List PStr
  | [] => []
  | q :: qs => ins q (sortBool key qs)
where
  ins (q : PStr) : List PStr → List PStr
    | [] => [q]
    | r :: rs => if key q && !key r then r :: ins q rs else q :: r :: rs

/-- `_str_literal_helper(string, quote_types=..., escape_special_whitespace=...)`, :532-568. -/
def strHelper (string : PStr) (quoteTypes : List PStr) (escapeSpecial : Bool) : Py (PStr × List PStr) := do
  let escaped := (string.map (escapeChar escapeSpecial)).flatten
  let possible := if isIn [10] escaped then quoteTypes.filter (multiQuotes.contains ·) else quoteTypes
  let possible := possible.filter (!isIn · escaped)
  if possible.isEmpty then
    let r := strRepr string
    let quote := (quoteTypes.find? (isIn [r.headD 0] ·)).getD [r.headD 0]
    return ((r.drop 1).dropLast, [quote])
  if !escaped.isEmpty then
    let possible := sortBool (·.headD 0 == escaped.getLastD 0) possible
    if (possible.headD []).headD 0 == escaped.getLastD 0 then
      if (possible.headD []).length != 3 then throw (.assertionError "")
      return (escaped.dropLast ++ [92] ++ [escaped.getLastD 0], possible)
    return (escaped, possible)
  return (escaped, possible)

/-- The loop of `_ftstring_helper`, :580-599; `none` is `fallback_to_repr`. -/
def ftLoop : List (PStr × Bool) → List PStr → List PStr → Py (Option (List PStr × List PStr))
  | [], quoteTypes, newParts => return some (newParts, quoteTypes)
  | (value, isConstant) :: parts, quoteTypes, newParts =>
    if isConstant then do
      let (value, new) ← strHelper value quoteTypes true
      if new.all (!quoteTypes.contains ·) then return none
      ftLoop parts new (newParts ++ [value])
    else do
      let quoteTypes := if isIn [10] value then quoteTypes.filter (multiQuotes.contains ·) else quoteTypes
      if isIn [10] value && quoteTypes.isEmpty then throw (.assertionError "")
      let new := quoteTypes.filter (!isIn · value)
      ftLoop parts (if !new.isEmpty then new else quoteTypes) (newParts ++ [value])

/-- The loop after `fallback_to_repr`, :606-612. -/
def ftRepr : List (PStr × Bool) → Py (List PStr)
  | [] => return []
  | (value, isConstant) :: parts => do
    let value ← if isConstant then do
        let r := strRepr (34 :: value)
        if !([39, 34] : PStr).isPrefixOf r then throw (.assertionError (String.ofList ((strRepr r).map Char.ofNat)))
        pure ((r.drop 2).dropLast)
      else pure value
    return value :: (← ftRepr parts)

/-- The text that `_ftstring_helper(parts)` writes, :576-616. -/
def ftText (parts : List (PStr × Bool)) : Py PStr := do
  match ← ftLoop parts allQuotes [] with
  | some (newParts, quoteTypes) => return quoteTypes.headD [] ++ newParts.flatten ++ quoteTypes.headD []
  | none => return qS3 ++ (← ftRepr parts).flatten ++ qS3

section
variable {σ O : Type} (W : World σ O)

def liftPy {α : Type} : Py α → M σ O α
  | .ok a => pure a
  | .error e => raise (.py e)

/-- `_write_str_avoiding_backslashes(string, quote_types=...)`, :570-574. -/
def writeStr (string : PStr) (quoteTypes : List PStr) : M σ O Unit := do
  let (t, quotes) ← liftPy (strHelper string quoteTypes false)
  wrP W (quotes.headD [] ++ t ++ quotes.headD [])

/-- `_ftstring_helper(parts)`, :576-616. -/
def ftstringHelper (parts : List (PStr × Bool)) : M σ O Unit := do
  let t ← liftPy (ftText parts)
  wrP W t

end

/-! ### What they give -/

/-- A list of quotes as the methods hand it on: some of `'`, `"`, `"""` and `'''`. -/
def Quotes (qs : List PStr) : Prop := ∀ q ∈ qs, q ∈ allQuotes

/-- The quotes of `qs` that can go around the text `e`: only the triple ones if there is a newline in it, and none that is in it. -/
def fits (e : PStr) (q : PStr) : Bool := (!e.contains 10 || q.length == 3) && !isIn q e

/-- The literal for `t` and the quotes that can go around it, in the order of preference.

`e` is `t` with an escape for each backslash and each character that is not printable (a newline and a tab only with
`escapeSpecial`). If no quote of `qs` fits it, the literal is `repr(t)` without its quotes, and the quote is the first one of `qs`
made of the quote character of that `repr`, or else that character. If some fit, those that do not begin with the last character
of `e` come first; if there are none of these, that last character gets a backslash. -/
def litOf (t : PStr) (qs : List PStr) (escapeSpecial : Bool) : PStr × List PStr :=
  let e := t.flatMap (escapeChar escapeSpecial)
  let possible := qs.filter (fits e)
  if possible = [] then
    let c := reprQuote t
    (t.flatMap (reprEsc c), [(qs.find? (·.contains c)).getD [c]])
  else if e = [] then (e, possible)
  else
    let last := e.getLastD 0
    let first := possible.filter (·.headD 0 != last)
    (if first = [] then e.dropLast ++ [92, last] else e, first ++ possible.filter (·.headD 0 == last))

theorem isIn_one (c : Nat) : ∀ t : PStr, isIn [c] t = t.contains c
  | [] => rfl
  | d :: t => by simp only [isIn, isIn_one c t, List.isPrefixOf, List.contains_cons, Bool.and_true]

theorem ins_eq (key : PStr → Bool) (q : PStr) : ∀ a b : List PStr, (∀ x ∈ a, key x = false) → (∀ x ∈ b, key x = true) →
    sortBool.ins key q (a ++ b) = if key q then a ++ q :: b else q :: (a ++ b)
  | [], [], _, _ => by simp [sortBool.ins]
  | [], r :: b, _, hb => by simp [sortBool.ins, hb r (by simp)]
  | r :: a, b, ha, hb => by
    have ih := ins_eq key q a b (fun x h => ha x (by simp [h])) hb
    simp only [List.cons_append, sortBool.ins, ha r (by simp), ih]
    cases key q <;> simp

theorem sort_eq (key : PStr → Bool) : ∀ qs, sortBool key qs = qs.filter (!key ·) ++ qs.filter key
  | [] => rfl
  | q :: qs => by
    rw [sortBool, sort_eq key qs, ins_eq key q _ _ (by simp) (by simp)]
    cases h : key q <;> simp [h]

theorem multi_len {q : PStr} (h : q ∈ allQuotes) : multiQuotes.contains q = (q.length == 3) := by
  simp only [allQuotes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem repr_body (t : PStr) : ((strRepr t).drop 1).dropLast = t.flatMap (reprEsc (reprQuote t)) := by
  simp [strRepr]

/-- A quote of one character that fits a text does not end it. -/
theorem fits_len {q e : PStr} (h : q ∈ allQuotes) (hf : isIn q e = false) (he : e ≠ []) (hl : q.headD 0 = e.getLastD 0) :
    q.length = 3 := by
  simp only [allQuotes, List.mem_cons, List.not_mem_nil, or_false] at h
  have key (c : Nat) (hc : c = e.getLastD 0) (hf : isIn [c] e = false) : False := by
    rw [isIn_one] at hf
    have : c ∈ e := by
      rw [hc, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast he]; exact List.getLast_mem he
    simp [this] at hf
  rcases h with rfl | rfl | rfl | rfl
  · exact (key 39 hl hf).elim
  · exact (key 34 hl hf).elim
  · rfl
  · rfl

theorem literal_eq (t : PStr) (qs : List PStr) (b : Bool) (hq : Quotes qs) : strHelper t qs b = .ok (litOf t qs b) := by
  have h1 : (t.map (escapeChar b)).flatten = t.flatMap (escapeChar b) := by rw [List.flatMap_def]
  unfold strHelper litOf
  simp only [h1]
  generalize t.flatMap (escapeChar b) = e
  have h2 : (if isIn [10] e = true then qs.filter (multiQuotes.contains ·) else qs).filter (!isIn · e) = qs.filter (fits e) := by
    rw [isIn_one]
    split
    · rename_i h
      rw [List.filter_filter]
      refine List.filter_congr fun q m => ?_
      simp only [fits, h, multi_len (hq q m), Bool.not_true, Bool.false_or, Bool.and_comm]
    · rename_i h
      have h : e.contains 10 = false := by simpa using h
      refine List.filter_congr fun q _ => ?_
      simp only [fits, h, Bool.not_false, Bool.true_or, Bool.true_and]
  rw [h2]
  have hsub : ∀ q ∈ qs.filter (fits e), q ∈ allQuotes ∧ isIn q e = false := by
    intro q m
    have := List.mem_filter.1 m
    refine ⟨hq q this.1, ?_⟩
    have := this.2
    simp only [fits, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.2
  generalize qs.filter (fits e) = P at hsub ⊢
  by_cases hP : P = []
  · subst hP
    have hc : (strRepr t).headD 0 = reprQuote t := rfl
    simp only [List.isEmpty_nil, ite_true, hc, repr_body, isIn_one]
    rfl
  · have hP' : P.isEmpty = false := by simpa using hP
    simp only [hP', hP, Bool.false_eq_true, ite_false]
    by_cases he : e = []
    · subst he; simp; rfl
    · have he' : e.isEmpty = false := by simpa using he
      simp only [he', he, Bool.not_false, ite_true, ite_false]
      rw [sort_eq]
      cases hf : P.filter (fun q => !(q.headD 0 == e.getLastD 0)) with
      | cons q0 rest =>
        have m : q0 ∈ P.filter (fun q => !(q.headD 0 == e.getLastD 0)) := by rw [hf]; simp
        have hne := (List.mem_filter.1 m).2
        have hf' : P.filter (fun q => q.headD 0 != e.getLastD 0) = q0 :: rest := hf
        simp only [List.cons_append, List.headD_cons]
        rw [hf']
        simp only [Bool.not_eq_true'] at hne
        simp only [hne, Bool.false_eq_true, ite_false, reduceCtorEq]
        rfl
      | nil =>
        have hf' : P.filter (fun q => q.headD 0 != e.getLastD 0) = [] := hf
        rw [hf']
        have hall : P.filter (fun q => q.headD 0 == e.getLastD 0) = P := by
          rw [List.filter_eq_self]
          intro q m
          have := List.filter_eq_nil_iff.1 hf q m
          simpa using this
        simp only [List.nil_append, hall, ite_true]
        obtain ⟨q0, rest, rfl⟩ := List.exists_cons_of_ne_nil hP
        have hk : (q0.headD 0 == e.getLastD 0) = true := by
          have : q0 ∈ (q0 :: rest).filter (fun q => q.headD 0 == e.getLastD 0) := by rw [hall]; simp
          exact (List.mem_filter.1 this).2
        have h3 := fits_len (hsub q0 (by simp)).1 (hsub q0 (by simp)).2 he (by simpa using hk)
        simp only [List.headD_cons, hk, ite_true, h3, bne_self_eq_false, Bool.false_eq_true, ite_false]
        simp
        rfl

theorem reprQuote_cases (t : PStr) : reprQuote t = 39 ∨ reprQuote t = 34 := by unfold reprQuote; split <;> simp

theorem lit_quotes (t : PStr) (qs : List PStr) (b : Bool) (hq : Quotes qs) : Quotes (litOf t qs b).2 ∧ (litOf t qs b).2 ≠ [] := by
  unfold litOf
  simp only
  split
  · refine ⟨fun q m => ?_, by simp⟩
    simp only [List.mem_singleton] at m
    cases h : qs.find? (·.contains (reprQuote t)) with
    | some r => rw [h] at m; exact m ▸ hq r (List.mem_of_find?_eq_some h)
    | none =>
      rw [h] at m; subst m
      rcases reprQuote_cases t with h | h <;> simp [h, allQuotes, qS1, qD1]
  · rename_i hP
    have sub : ∀ q ∈ qs.filter (fits (t.flatMap (escapeChar b))), q ∈ allQuotes := fun q m => hq q (List.mem_filter.1 m).1
    split
    · exact ⟨sub, hP⟩
    · refine ⟨fun q m => ?_, fun h => hP ?_⟩
      · rcases List.mem_append.1 m with m | m <;> exact sub q (List.mem_filter.1 m).1
      · simp only [List.append_eq_nil_iff] at h
        refine List.eq_nil_iff_forall_not_mem.2 fun q m => ?_
        have h1 := List.filter_eq_nil_iff.1 h.1 q m
        have h2 := List.filter_eq_nil_iff.1 h.2 q m
        simp only [bne, Bool.not_eq_true', Bool.not_eq_false, Bool.not_eq_true] at h1 h2
        rw [h2] at h1; simp at h1

/-- `_str_literal_helper` gives `litOf` for every text and every choice of quotes; its `assert` never fails, and there is always a
quote. -/
def LiteralExact : Prop :=
  ∀ (t : PStr) (qs : List PStr) (escapeSpecial : Bool), Quotes qs →
    strHelper t qs escapeSpecial = .ok (litOf t qs escapeSpecial) ∧ (litOf t qs escapeSpecial).2 ≠ []

theorem literal_exact : LiteralExact := fun t qs b h => ⟨literal_eq t qs b h, (lit_quotes t qs b h).2⟩

/-- The text of the parts of an f-string or t-string between its quotes, and the quotes that can go around it, from the quotes `qs`
that are left; `none` if there are none.

A constant part is written as `litOf` says, with an escape for a newline and a tab too, and leaves the quotes that this gives; if
none of them is one of `qs`, no quote is left. Another part is written as it is: if there is a newline in it only triple quotes
stay, and an `AssertionError` says that there was none; of these the ones that are not in the part stay, or all if each one is. -/
def partsOf : List (PStr × Bool) → List PStr → Py (Option (PStr × List PStr))
  | [], qs => .ok (some ([], qs))
  | (v, true) :: ps, qs =>
    if ∀ q ∈ (litOf v qs true).2, q ∉ qs then .ok none
    else (partsOf ps (litOf v qs true).2).map (·.map fun r => ((litOf v qs true).1 ++ r.1, r.2))
  | (v, false) :: ps, qs =>
    let left := if 10 ∈ v then qs.filter (·.length == 3) else qs
    if 10 ∈ v ∧ left = [] then .error (.assertionError "")
    else
      let free := left.filter (!isIn · v)
      (partsOf ps (if free = [] then left else free)).map (·.map fun r => (v ++ r.1, r.2))

/-- The whole literal: the parts between the first quote that is left; if there is none, between `'''`, with each constant part as
the `repr` with `'` has it. -/
def ftOf (parts : List (PStr × Bool)) : Py PStr :=
  (partsOf parts allQuotes).map fun
    | some (t, qs) => qs.headD [] ++ t ++ qs.headD []
    | none => qS3 ++ parts.flatMap (fun p => if p.2 then p.1.flatMap (reprEsc 39) else p.1) ++ qS3

theorem ftLoop_eq : ∀ (ps : List (PStr × Bool)) (qs acc : List PStr), Quotes qs → ∃ r, ftLoop ps qs acc = r ∧
    r.map (·.map fun x => (x.1.flatten, x.2)) = (partsOf ps qs).map (·.map fun x => (acc.flatten ++ x.1, x.2))
  | [], qs, acc, _ => ⟨_, rfl, by simp [Except.map, partsOf]; rfl⟩
  | (v, true) :: ps, qs, acc, h => by
    refine ⟨_, rfl, ?_⟩
    simp only [ftLoop, literal_eq v qs true h, partsOf, ite_true]
    have e : ((litOf v qs true).2.all fun q => !qs.contains q) = true ↔ ∀ q ∈ (litOf v qs true).2, q ∉ qs := by simp
    by_cases hc : ∀ q ∈ (litOf v qs true).2, q ∉ qs
    · have := e.2 hc
      rw [ite_eq_left hc]
      simp only [bind, Except.bind, this, ite_true]
      rfl
    · have : ((litOf v qs true).2.all fun q => !qs.contains q) = false :=
        Bool.eq_false_iff.2 fun x => hc (e.1 x)
      rw [ite_eq_right hc]
      simp only [bind, Except.bind, this, ite_false, Bool.false_eq_true]
      obtain ⟨r, hr, ih⟩ := ftLoop_eq ps _ (acc ++ [(litOf v qs true).1]) (lit_quotes v qs true h).1
      rw [hr, ih]
      cases partsOf ps (litOf v qs true).2 with
      | error e => rfl
      | ok x => cases x <;> simp [Except.map]
  | (v, false) :: ps, qs, acc, h => by
    refine ⟨_, rfl, ?_⟩
    have hl : (if isIn [10] v = true then qs.filter (multiQuotes.contains ·) else qs) =
        if 10 ∈ v then qs.filter (·.length == 3) else qs := by
      rw [isIn_one]
      by_cases h10 : 10 ∈ v
      · simp only [List.contains_iff_mem, h10, ite_true]
        exact List.filter_congr fun q m => multi_len (h q m)
      · simp only [List.contains_iff_mem, h10, ite_false]
    simp only [ftLoop, partsOf, Bool.false_eq_true, ite_false, hl]
    generalize hL : (if 10 ∈ v then qs.filter (·.length == 3) else qs) = L
    have hLq : Quotes L := by
      intro q m; rw [← hL] at m
      split at m
      · exact h q (List.mem_filter.1 m).1
      · exact h q m
    by_cases hc : 10 ∈ v ∧ L = []
    · have : (isIn [10] v && L.isEmpty) = true := by simp [isIn_one, hc.1, hc.2]
      rw [ite_eq_left hc, ite_eq_left this]
      rfl
    · have : (isIn [10] v && L.isEmpty) = false := by
        rw [Bool.eq_false_iff]; intro x; apply hc; simpa [isIn_one] using x
      have hn : (if (!(L.filter (!isIn · v)).isEmpty) = true then L.filter (!isIn · v) else L) =
          if L.filter (!isIn · v) = [] then L else L.filter (!isIn · v) := by
        by_cases hx : L.filter (!isIn · v) = [] <;> simp [hx]
      rw [ite_eq_right hc, ite_eq_right (by simp [this]), hn]
      have hq' : Quotes (if L.filter (!isIn · v) = [] then L else L.filter (!isIn · v)) := by
        intro q m; split at m
        · exact hLq q m
        · exact hLq q (List.mem_filter.1 m).1
      obtain ⟨r, hr, ih⟩ := ftLoop_eq ps _ (acc ++ [v]) hq'
      rw [hr, ih]
      cases partsOf ps (if L.filter (!isIn · v) = [] then L else L.filter (!isIn · v)) with
      | error e => rfl
      | ok x => cases x <;> simp [Except.map]

theorem ftRepr_eq : ∀ ps : List (PStr × Bool),
    ftRepr ps = .ok (ps.map fun p => if p.2 then p.1.flatMap (reprEsc 39) else p.1)
  | [] => rfl
  | (v, c) :: ps => by
    have hq : reprQuote (34 :: v) = 39 := by simp [reprQuote]
    have hr : strRepr (34 :: v) = 39 :: 34 :: (v.flatMap (reprEsc 39) ++ [39]) := by
      simp [strRepr, hq, show reprEsc 39 34 = [34] from by decide]
    cases c <;> simp [ftRepr, ftRepr_eq ps, hr, bind, Except.bind, pure, Except.pure, List.isPrefixOf]

theorem parts_quote : ∀ (ps : List (PStr × Bool)) (qs : List PStr), Quotes qs → qs ≠ [] → ∀ x, partsOf ps qs = .ok (some x) → x.2 ≠ []
  | [], qs, _, h, x, e => by simp only [partsOf, Except.ok.injEq, Option.some.injEq] at e; exact e ▸ h
  | (v, true) :: ps, qs, hq, h, x, e => by
    simp only [partsOf] at e
    split at e
    · simp at e
    · have ih := parts_quote ps _ (lit_quotes v qs true hq).1 (lit_quotes v qs true hq).2
      cases hp : partsOf ps (litOf v qs true).2 with
      | error e' => rw [hp] at e; simp [Except.map] at e
      | ok y => cases y with
        | none => rw [hp] at e; simp [Except.map] at e
        | some y => rw [hp] at e; simp only [Except.map, Option.map, Except.ok.injEq, Option.some.injEq] at e; exact e ▸ ih y hp
  | (v, false) :: ps, qs, hq, h, x, e => by
    simp only [partsOf] at e
    generalize hL : (if 10 ∈ v then qs.filter (·.length == 3) else qs) = L at e
    split at e
    · simp at e
    · rename_i hc
      have hL0 : L ≠ [] := by
        intro h0; apply hc; refine ⟨?_, h0⟩
        apply Classical.byContradiction; intro h10; rw [ite_eq_right h10] at hL; exact h (hL.trans h0)
      have hLq : Quotes L := by
        intro q m; rw [← hL] at m
        split at m
        · exact hq q (List.mem_filter.1 m).1
        · exact hq q m
      have ih := parts_quote ps (if L.filter (!isIn · v) = [] then L else L.filter (!isIn · v))
        (by intro q m; split at m
            · exact hLq q m
            · exact hLq q (List.mem_filter.1 m).1) (by split <;> assumption)
      cases hp : partsOf ps (if L.filter (!isIn · v) = [] then L else L.filter (!isIn · v)) with
      | error e' => rw [hp] at e; simp [Except.map] at e
      | ok y => cases y with
        | none => rw [hp] at e; simp [Except.map] at e
        | some y => rw [hp] at e; simp only [Except.map, Option.map, Except.ok.injEq, Option.some.injEq] at e; exact e ▸ ih y hp

theorem all_quotes : Quotes allQuotes := fun _ m => m

theorem ftText_eq (parts : List (PStr × Bool)) : ftText parts = ftOf parts := by
  obtain ⟨r, hr, h⟩ := ftLoop_eq parts allQuotes [] all_quotes
  unfold ftText ftOf
  rw [hr]
  cases r with
  | error e =>
    cases hp : partsOf parts allQuotes with
    | error e' => rw [hp] at h; simp only [Except.map, Except.error.injEq] at h; subst h; rfl
    | ok y => rw [hp] at h; simp [Except.map] at h
  | ok x =>
    cases hp : partsOf parts allQuotes with
    | error e' => rw [hp] at h; simp [Except.map] at h
    | ok y =>
      rw [hp] at h
      cases x with
      | none => cases y with
        | none => simp only [bind, Except.bind, ftRepr_eq, Except.map, pure, Except.pure, List.flatMap_def]
        | some y => simp [Except.map] at h
      | some x => cases y with
        | none => simp [Except.map] at h
        | some y =>
          simp only [Except.map, Option.map, Except.ok.injEq, Option.some.injEq, List.flatten_nil, List.nil_append, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          simp only [bind, Except.bind, Except.map, pure, Except.pure, h1, h2]

section
variable {σ O : Type}

/-- `_write_str_avoiding_backslashes` writes one part: the literal of `litOf` between its first quote. -/
def WriteStrExact : Prop :=
  ∀ (σ O : Type) (W : World σ O) (t : PStr) (qs : List PStr) (s : US σ O), Quotes qs →
    ∃ q, (litOf t qs false).2.head? = some q ∧ writeStr W t qs s = (.ok (), s.put [W.str (q ++ (litOf t qs false).1 ++ q)])

theorem writeStr_run (W : World σ O) (t : PStr) (qs : List PStr) (h : Quotes qs) (s : US σ O) :
    writeStr W t qs s = (.ok (), s.put [W.str ((litOf t qs false).2.headD [] ++ (litOf t qs false).1 ++ (litOf t qs false).2.headD [])]) := by
  simp only [writeStr, literal_eq t qs false h, liftPy]; rfl

theorem writeStr_exact : WriteStrExact := by
  intro σ O W t qs s h
  rw [writeStr_run W t qs h s]
  cases hl : (litOf t qs false).2 with
  | nil => exact absurd hl (lit_quotes t qs false h).2
  | cons q r => exact ⟨q, rfl, rfl⟩

/-- `_ftstring_helper(parts)` writes one part, `ftOf parts`, or raises the `AssertionError` of it with nothing written; there is
always a quote. -/
def FtExact : Prop :=
  (∀ (σ O : Type) (W : World σ O) (parts : List (PStr × Bool)) (s : US σ O), ftstringHelper W parts s =
    match ftOf parts with
    | .ok t => (.ok (), s.put [W.str t])
    | .error e => (.error (.py e), s)) ∧
  ∀ (parts : List (PStr × Bool)) (t : PStr) (qs : List PStr), partsOf parts allQuotes = .ok (some (t, qs)) → qs ≠ []

theorem ftstringHelper_run (W : World σ O) (parts : List (PStr × Bool)) (s : US σ O) : ftstringHelper W parts s =
    match ftOf parts with
    | .ok t => (.ok (), s.put [W.str t])
    | .error e => (.error (.py e), s) := by
  simp only [ftstringHelper, ftText_eq]
  cases ftOf parts <;> rfl

theorem ft_exact : FtExact :=
  ⟨fun _ _ W parts s => ftstringHelper_run W parts s,
   fun parts t qs h => parts_quote parts allQuotes all_quotes (by decide) (t, qs) h⟩

end
end PyLean.PyGrammar.Unparse.Vis
