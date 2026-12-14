import PyLean.CoreLibs.EnumDC.DcMakeProps

/-!
The loop of `make_dataclass` (Lib/dataclasses.py:1687-1707, `fieldLoop`) over an iterator of exact `str`s: the hash
containers, the keyword set and the checks together accept the names exactly when each is an identifier, not a
keyword and not seen before, in order, and then `annotations` maps each name, in order, to `_ANY_MARKER` and
`defaults` stays empty; otherwise the first refused name gives its `TypeError` with `repr(name)`. This is the
docstring's "If type is omitted, use the string 'typing.Any'" and the comment of :1682-1683 ("validate that they are
identifiers, are not keywords, and not duplicates"), for every iterator of exact `str`s and every `str.isidentifier`.

Hypotheses (`StrLaw`, `StrIter`): what CPython does for exact `str`s, stated as type invariants: `isinstance(s, str)`
is true, `hash(s)` is the cached hash of its text, `s.isidentifier()` is a function of the text, `==` on two exact
`str`s compares the texts, two identical objects have the same text, and `repr(s)` is `unicode_repr`; none of them
runs code or changes the state. The iterator hands out exact `str`s from a list held in the state, one per `next`.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O : Type}

/-- Exact `str`s, as CPython treats them. -/
structure StrLaw (E : DcEnv σ O) (M : MkEnv σ O) (idP : List Char → Bool) : Prop where
  isStr : ∀ t s, E.isStrInst (E.ofStr t) s = .ok true s
  hash : ∀ t s, E.hash (E.ofStr t) s = .ok (M.strHash t) s
  ident : ∀ t s, thenR (E.getattr (E.ofStr t) "isidentifier".toList s)
    (fun m s1 => thenR (E.call m [] s1) fun r s2 => truthOf E r s2) = .ok (idP t) s
  eq : ∀ t t' s, M.eqB (E.ofStr t) (E.ofStr t') s = .ok (decide (t = t')) s
  same : ∀ t t', E.same (E.ofStr t) (E.ofStr t') = true → t = t'
  repr : ∀ t s, E.repr (E.ofStr t) s = .ok (strRepr t) s

/-- An iterator over the exact `str`s `cur s`: `next` hands out the first and advances. -/
structure StrIter (E : DcEnv σ O) (it : O) (cur : σ → List (List Char)) (adv : σ → σ) : Prop where
  next : ∀ s, E.next it s = match cur s with
    | [] => .ok none s
    | t :: _ => .ok (some (E.ofStr t)) (adv s)
  adv : ∀ s t r, cur s = t :: r → cur (adv s) = r

/-- What the loop decides for the texts `l`, after the texts `seen`. -/
def strFieldsSpec (idP : List Char → Bool) : List (List Char) → List (List Char) → Except PyExc (List (List Char))
  | [], seen => .ok seen
  | t :: r, seen =>
    if !idP t then .error (.typeError (String.ofList ("Field names must be valid identifiers: ".toList ++ strRepr t)))
    else if (kwList.map String.toList).contains t then
      .error (.typeError (String.ofList ("Field names must not be keywords: ".toList ++ strRepr t)))
    else if seen.contains t then .error (.typeError (String.ofList ("Field name duplicated: ".toList ++ strRepr t)))
    else strFieldsSpec idP r (seen ++ [t])

/-- The loop over exact `str`s, every outcome: accepted exactly as `strFieldsSpec` decides, `annotations` then mapping
every name in order to `_ANY_MARKER` and `defaults` empty; refused with `strFieldsSpec`'s exception. -/
def MakeStrFields : Prop :=
  ∀ (E : DcEnv σ O) (M : MkEnv σ O) (idP : List Char → Bool), StrLaw E M idP →
  ∀ (it : O) (cur : σ → List (List Char)) (adv : σ → σ), StrIter E it cur adv →
  ∀ (s : σ) (fuel : Nat), (cur s).length < fuel →
    match strFieldsSpec idP (cur s) [] with
    | .ok names => names = cur s ∧ ∃ acc s', fieldLoop E M it fuel {} s = .ok acc s' ∧
        acc.anns.map (fun e => (e.1, e.2.2)) = names.map (fun t => (E.ofStr t, M.anyMarker)) ∧ acc.dflts = []
    | .error e => ∃ s', fieldLoop E M it fuel {} s = .error e s'

section
variable {E : DcEnv σ O} {M : MkEnv σ O} {idP : List Char → Bool}

theorem hFind_str (hL : StrLaw E M idP) (t : List Char) :
    ∀ (ts : List (List Char)) (i : Nat) (s : σ), ∃ r,
      hFind E M (E.ofStr t) (M.strHash t) (ts.map fun t' => (E.ofStr t', M.strHash t')) i s = .ok r s ∧
      r.isSome = ts.contains t := by
  intro ts
  induction ts with
  | nil => intro i s; exact ⟨none, rfl, rfl⟩
  | cons t' rest ih =>
    intro i s
    simp only [List.map_cons, hFind]
    by_cases hs : E.same (E.ofStr t') (E.ofStr t) = true
    · have := hL.same _ _ hs
      subst this
      refine ⟨some i, by simp [hs, pure_apply], by simp⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      by_cases hh : (M.strHash t' == M.strHash t) = true
      · simp only [hh, ↓reduceIte, bindR, hL.eq, thenR]
        by_cases he : t' = t
        · subst he; exact ⟨some i, by simp [pure_apply], by simp⟩
        · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨r, h1, h2⟩ := ih (i + 1) s
          exact ⟨r, h1, by simp [h2, List.contains_cons, Ne.symm he]⟩
      · have he : t' ≠ t := by intro h; subst h; simp at hh
        simp only [hh, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨r, h1, h2⟩ := ih (i + 1) s
        exact ⟨r, h1, by simp [h2, List.contains_cons, Ne.symm he]⟩

theorem hashIn_str (hL : StrLaw E M idP) (what : String) (t : List Char) (s : σ) :
    hashIn E M what (E.ofStr t) s = .ok (M.strHash t) s := by
  rw [hashIn, catchR_tryCatch, hL.hash]; rfl

theorem hHas_str (hL : StrLaw E M idP) (ts : List (List Char)) (t : List Char) (s : σ) :
    hHas E M (ts.map fun t' => (E.ofStr t', M.strHash t')) (E.ofStr t) s = .ok (ts.contains t) s := by
  obtain ⟨r, h1, h2⟩ := hFind_str hL t ts 0 s
  simp only [hHas, bindR, hashIn_str hL, thenR, h1, pure_apply, h2]

theorem hAdd_str (hL : StrLaw E M idP) (ts : List (List Char)) (t : List Char) (s : σ) (hn : ts.contains t = false) :
    hAdd E M (ts.map fun t' => (E.ofStr t', M.strHash t')) (E.ofStr t) s =
      .ok ((ts ++ [t]).map fun t' => (E.ofStr t', M.strHash t')) s := by
  obtain ⟨r, h1, h2⟩ := hFind_str hL t ts 0 s
  rw [hn] at h2
  cases r with
  | some _ => simp at h2
  | none => simp only [hAdd, bindR, hashIn_str hL, thenR, h1, pure_apply, List.map_append, List.map_cons, List.map_nil]

theorem hPut_str (hL : StrLaw E M idP) (ts : List (List Char)) (t : List Char) (v : O) (s : σ)
    (hn : ts.contains t = false) :
    hPut E M (ts.map fun t' => (E.ofStr t', M.strHash t', v)) (E.ofStr t) v s =
      .ok ((ts ++ [t]).map fun t' => (E.ofStr t', M.strHash t', v)) s := by
  obtain ⟨r, h1, h2⟩ := hFind_str hL t ts 0 s
  rw [hn] at h2
  have hm : ((ts.map fun t' => (E.ofStr t', M.strHash t', v)).map fun e => (e.1, e.2.1)) =
      ts.map fun t' => (E.ofStr t', M.strHash t') := by simp [List.map_map, Function.comp_def]
  cases r with
  | some _ => simp at h2
  | none =>
    simp only [hPut, bindR, hashIn_str hL, thenR, hm, h1, pure_apply, List.map_append, List.map_cons, List.map_nil]

theorem isKeyword_str (hL : StrLaw E M idP) (t : List Char) (s : σ) :
    isKeywordS E M (E.ofStr t) s = .ok ((kwList.map String.toList).contains t) s := by
  have : kwEntries E M = (kwList.map String.toList).map fun t' => (E.ofStr t', M.strHash t') := by
    simp [kwEntries, List.map_map, Function.comp_def]
  rw [isKeywordS, this, hHas_str hL]

/-- The loop's invariant: `seen` and `annotations` hold the texts accepted so far, `defaults` is empty. -/
def StrInv (E : DcEnv σ O) (M : MkEnv σ O) (seen : List (List Char)) (acc : MkAcc O) : Prop :=
  acc.seen = seen.map (fun t => (E.ofStr t, M.strHash t)) ∧
  acc.anns = seen.map (fun t => (E.ofStr t, M.strHash t, M.anyMarker)) ∧ acc.dflts = []

theorem strFieldsSpec_ok (idP : List Char → Bool) :
    ∀ (l seen names : List (List Char)), strFieldsSpec idP l seen = .ok names → names = seen ++ l := by
  intro l
  induction l with
  | nil => intro seen names h; simp [strFieldsSpec] at h; simp [h]
  | cons t r ih =>
    intro seen names h
    simp only [strFieldsSpec] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rw [ih _ _ h]; simp

theorem checkName_str (hL : StrLaw E M idP) (seen : List (List Char)) (acc : MkAcc O) (tp : O) (t : List Char)
    (s : σ) (hs : acc.seen = seen.map (fun t => (E.ofStr t, M.strHash t)))
    (ha : acc.anns = seen.map (fun t => (E.ofStr t, M.strHash t, tp))) :
    checkName E M acc (E.ofStr t) tp s =
      if !idP t then
        .error (.typeError (String.ofList ("Field names must be valid identifiers: ".toList ++ strRepr t))) s
      else if (kwList.map String.toList).contains t then
        .error (.typeError (String.ofList ("Field names must not be keywords: ".toList ++ strRepr t))) s
      else if seen.contains t then .error (.typeError (String.ofList ("Field name duplicated: ".toList ++ strRepr t))) s
      else .ok { acc with seen := (seen ++ [t]).map (fun t => (E.ofStr t, M.strHash t)),
                          anns := (seen ++ [t]).map (fun t => (E.ofStr t, M.strHash t, tp)) } s := by
  rw [(makeDataclassLoop_proven E M).2.2.2.2.2.1 acc (E.ofStr t) tp s]
  simp only [hL.isStr, thenR_ok, ↓reduceIte]
  rw [hL.ident t s, thenR_ok]
  cases hid : idP t
  · simp only [Bool.not_false, ↓reduceIte, hL.repr, thenR_ok, throw_apply]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, isKeyword_str hL, thenR_ok]
    cases hk : (kwList.map String.toList).contains t
    · simp only [Bool.false_eq_true, ↓reduceIte, hs, hHas_str hL, thenR_ok]
      cases hd : seen.contains t
      · simp only [Bool.false_eq_true, ↓reduceIte, hAdd_str hL seen t s hd, thenR_ok, ha,
          hPut_str hL seen t tp s hd, pure_apply]
      · simp only [↓reduceIte, hL.repr, thenR_ok, throw_apply]
    · simp only [↓reduceIte, hL.repr, thenR_ok, throw_apply]

theorem fieldLoop_str (hL : StrLaw E M idP) {it : O} {cur : σ → List (List Char)} {adv : σ → σ}
    (hI : StrIter E it cur adv) :
    ∀ (l seen : List (List Char)) (acc : MkAcc O) (s : σ) (fuel : Nat), cur s = l → StrInv E M seen acc →
      l.length < fuel →
      match strFieldsSpec idP l seen with
      | .ok names => ∃ acc' s', fieldLoop E M it fuel acc s = .ok acc' s' ∧ StrInv E M names acc'
      | .error e => ∃ s', fieldLoop E M it fuel acc s = .error e s' := by
  intro l
  induction l with
  | nil =>
    intro seen acc s fuel hc hinv hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [strFieldsSpec]
    refine ⟨acc, s, ?_, hinv⟩
    simp only [fieldLoop, bindR, hI.next, hc, thenR, pure_apply]
  | cons t r ih =>
    intro seen acc s fuel hc hinv hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hr : r.length < n := by simp at hf; omega
    obtain ⟨hs, ha, hd⟩ := hinv
    have hstep : fieldLoop E M it (n + 1) acc s =
        thenR (checkName E M acc (E.ofStr t) M.anyMarker (adv s)) fun acc' s2 => fieldLoop E M it n acc' s2 := by
      simp only [fieldLoop, bindR, hI.next, hc, thenR, fieldItem, splitItem, hL.isStr, pure_apply, ↓reduceIte]
    have hc' : cur (adv s) = r := hI.adv s t r hc
    rw [hstep, checkName_str hL seen acc M.anyMarker t (adv s) hs ha]
    simp only [strFieldsSpec]
    cases hid : idP t
    · simp only [Bool.not_false, ↓reduceIte, thenR_error]; exact ⟨adv s, rfl⟩
    · cases hk : (kwList.map String.toList).contains t
      · cases hdup : seen.contains t
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, thenR_ok]
          exact ih (seen ++ [t]) _ (adv s) n hc' ⟨rfl, rfl, hd⟩ hr
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, thenR_error]; exact ⟨adv s, rfl⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, thenR_error]; exact ⟨adv s, rfl⟩

theorem makeStrFields_proven : @MakeStrFields σ O := by
  intro E M idP hL it cur adv hI s fuel hf
  have h := fieldLoop_str hL hI (cur s) [] {} s fuel rfl ⟨rfl, rfl, rfl⟩ hf
  cases hsp : strFieldsSpec idP (cur s) [] with
  | error e => rw [hsp] at h; exact h
  | ok names =>
    rw [hsp] at h
    obtain ⟨acc, s', h1, h2, h3, h4⟩ := h
    have hn := strFieldsSpec_ok idP (cur s) [] names hsp
    refine ⟨by simpa using hn, acc, s', h1, ?_, h4⟩
    rw [h3]; simp [List.map_map, Function.comp_def]

def MakeStrFieldsAll : Prop := ∀ (σ O : Type), @MakeStrFields σ O
theorem makeStrFieldsAll_proven : MakeStrFieldsAll := fun σ O => @makeStrFields_proven σ O

end

end PyLean.CoreLibs.EnumDC
