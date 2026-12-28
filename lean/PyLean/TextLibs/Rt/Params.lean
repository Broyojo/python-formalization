import PyLean.TextLibs.Em.PairLaw
import PyLean.TextLibs.Em.UtilLaw
import PyLean.TextLibs.Rt.Mail

/-! `email.utils.decode_params` (Lib/email/utils.py:398-450) on every list of parameters: the sections of RFC 2231 are put together. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Rt.Par

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise lift bind_run pure_run)

/-! ### What the result is made of -/

/-- `unquote(t)`: see `Unquoted`. -/
def uq (T : PStr) : PStr := if 1 < T.length then
    (if (cs "\"").isPrefixOf T && (cs "\"").isSuffixOf T then
        replT (cs "\\\"") (cs "\"") (replT (cs "\\\\") (cs "\\") (pySlice T 1 (-1)).length (pySlice T 1 (-1))).length (replT (cs "\\\\") (cs "\\") (pySlice T 1 (-1)).length (pySlice T 1 (-1)))
      else if (cs "<").isPrefixOf T && (cs ">").isSuffixOf T then pySlice T 1 (-1) else T) else T
/-- In quotes, with a backslash before each quote and backslash of `t`: `t`. Between angle brackets: what is between. A text that begins with neither: itself. -/
def Unquoted : Prop := ∀ t : PStr, 2 * (t.length : Int) + 2 ≤ ssizeMax → uq (34 :: (escT2 t ++ [34])) = t ∧ uq (60 :: (t ++ [62])) = t ∧ (t.head? ≠ some 34 → t.head? ≠ some 60 → uq t = t)
/-- The name of a section: word characters, a star, and perhaps a number, and behind this perhaps one more star; a line feed at the end does no harm. -/
def IsPart (name base : PStr) (num : Option PStr) : Prop := base ≠ [] ∧ (∀ c ∈ base, Em.isWord c = true) ∧ ∃ tail, (tail = [] ∨ tail = [10]) ∧ match num with
  | none => name = base ++ [42] ++ tail
  | some ds => ds ≠ [] ∧ (∀ c ∈ ds, 48 ≤ c ∧ c ≤ 57) ∧ (name = base ++ [42] ++ ds ++ tail ∨ name = base ++ [42] ++ ds ++ [42] ++ tail)
/-- `%XY` is the character with this number; every other character is itself. -/
inductive Pct : PStr → PStr → Prop
  | nil : Pct [] []
  | hex {a b x y t u} : hexD a = some x → hexD b = some y → Pct t u → Pct (37 :: a :: b :: t) ((16 * x + y) :: u)
  | lone {t u} : (∀ a b r, t = a :: b :: r → hexD a = none ∨ hexD b = none) → Pct t u → Pct (37 :: t) (37 :: u)
  | char {c t u} : c ≠ 37 → Pct t u → Pct (c :: t) (c :: u)

/-- A section: its number if it has one, its value, and whether its name ends with a star -/
structure Sec where
  num : Option Nat
  value : PStr
  enc : Bool
abbrev Par := PStr × PStr
def secOf (p : Par) : Option (PStr × Sec) := (contMatch p.1).map fun m => (m.1, ⟨m.2.map val, uq p.2, ([42] : PStr).isSuffixOf p.1⟩)
def quoted (t : PStr) : PStr := 34 :: (escT2 t ++ [34])
def pairV (a : PStr) (b : V) : V := .tup (.chain [.str a, b])
/-- The parameters that are no sections, each with its value in quotes -/
def plains (l : List Par) : List V := l.filterMap fun p => if contMatch p.1 = none then some (pairV p.1 (.str (quoted (uq p.2)))) else none
def partsOf (b : PStr) (l : List Par) : List Sec := l.filterMap fun p => (secOf p).bind fun q => if q.1 = b then some q.2 else none
/-- Each name once, in the order of the first places -/
def firsts : List PStr → List PStr
  | [] => []
  | b :: l => b :: (firsts l).filter (· ≠ b)
def bases (l : List Par) : List PStr := firsts (l.filterMap fun p => (secOf p).map (·.1))
abbrev Num := Nat × PStr × Bool
/-- A section without a number has the number 0; but it does not count if there is one with 0. -/
def counted (l : List Sec) : List Num := if ∃ s ∈ l, s.num = some 0 then l.filterMap fun s => s.num.map fun k => (k, s.value, s.enc) else l.map fun s => (s.num.getD 0, s.value, s.enc)
/-- The sections by their numbers; those with one number in the order in which they came -/
def InOrder (l r : List Num) : Prop := r.Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ k, r.filter (·.1 = k) = l.filter (·.1 = k)
/-- `all` begins with the charset and the language, each with a `'` behind it, if there are two of them. -/
def Split (all : PStr) (v : V) : Prop := (all.count 39 < 2 ∧ v = .tup (.chain [.none, .none, .str (34 :: (all ++ [34]))])) ∨
  ∃ charset language rest, 39 ∉ charset ∧ 39 ∉ language ∧ all = charset ++ [39] ++ language ++ [39] ++ rest ∧ v = .tup (.chain [.str charset, .str language, .str (34 :: (rest ++ [34]))])
/-- What the sections `l` of one name give: their values one after the other by their numbers, those of a name with a star at its end with the `%XY` read. If there is such
a one, charset and language are cut off from the front. The value is in quotes, with a backslash before each quote and backslash. -/
def Joined (l : List Sec) (v : V) : Prop := ∃ (r : List Num) (us : List PStr), InOrder (counted l) r ∧ us.length = r.length ∧ (∀ p ∈ r.zip us, if p.1.2.2 = true then Pct p.1.2.1 p.2 else p.2 = p.1.2.1) ∧
  if ∃ p ∈ r, p.2.2 = true then Split (escT2 us.flatten) v else v = .str (quoted us.flatten)
abbrev ParFn := Nat → Nat → V → JM St V V
def parV (p : Par) : V := pairV p.1 (.str p.2)
/-- `decode_params(params)`: the first one as it is; then those that are no sections; then one for each name of sections. No number has more than 4300 digits. -/
def ParamsLaw (f : ParFn) : Prop := ∀ (F n : Nat) (s : St) (first : Par) (l : List Par), l.length + 1 < F → (∀ p ∈ l, ∀ b ds, contMatch p.1 = some (b, some ds) → ds.length ≤ 4300) →
  ∃ (vs : List V) (s' : St), f F n (.list (.chain ((first :: l).map parV))) s = (.ok (.list (.chain (parV first :: plains l ++ (bases l).zipWith pairV vs))), s') ∧
    vs.length = (bases l).length ∧ ∀ p ∈ (bases l).zip vs, Joined (partsOf p.1 l) p.2
def real : ParFn := fun F n => decParamsP F (utQ F (n + 3))
def ParamsReal : Prop := ParamsLaw real ∧ Unquoted ∧ ∀ name b num, contMatch name = some (b, num) ↔ IsPart name b num

/-! ### Values -/

theorem unquoted_proven : Unquoted := by
  intro t hs
  have e3 : cs "\"" = [34] := by decide
  have e5 : cs "<" = [60] := by decide
  have e6 : cs ">" = [62] := by decide
  have len := escT2_len t
  refine ⟨?_, ?_, fun h1 h2 => ?_⟩
  · unfold uq; rw [if_pos (by simp), e3, ends 34 34, if_pos rfl, inner 34 (escT2 t) (by omega) 34]
    rw [show cs "\\\\" = [92, 92] by decide, show cs "\\" = [92] by decide, show cs "\\\"" = [92, 34] by decide, un1 t _ (Nat.le_refl _), un2 t _ (Nat.le_refl _)]
  · unfold uq; rw [if_pos (by simp), e3, e5, e6]
    rw [show (([34] : PStr).isPrefixOf (60 :: (t ++ [62])) && ([34] : PStr).isSuffixOf (60 :: (t ++ [62]))) = false by simp [List.isPrefixOf], ends 60 62]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [inner 60 t (by omega) 62]
  · unfold uq; split
    · rw [e3, e5, e6]
      cases t with
      | nil => rfl
      | cons c t =>
        have a : c ≠ 34 := by simpa using h1
        have b : c ≠ 60 := by simpa using h2
        simp [List.isPrefixOf, Ne.symm a, Ne.symm b]
    · rfl
theorem pct_hex : ∀ (n : Nat) (t : PStr), t.length ≤ n → Pct t (hexPair t)
  | _, [], _ => .nil
  | n + 1, [c], _ => by
    by_cases h : c = 37
    · subst h; exact .lone (fun _ _ _ e => by cases e) .nil
    · rw [show hexPair [c] = [c] by unfold hexPair; split <;> simp_all [hexPair]]; exact .char h .nil
  | n + 1, [c, d], hn => by
    by_cases h : c = 37
    · subst h; exact .lone (fun _ _ _ e => by cases e) (pct_hex n [d] (by simp at hn ⊢; omega))
    · rw [show hexPair [c, d] = c :: hexPair [d] by rw [hexPair.eq_def]; split <;> simp_all]; exact .char h (pct_hex n [d] (by simp at hn ⊢; omega))
  | n + 1, c :: a :: b :: t, hn => by
    simp only [List.length_cons] at hn
    by_cases h : c = 37
    · subst h
      have e : hexPair (37 :: a :: b :: t) = match hexD a, hexD b with | some x, some y => (16 * x + y) :: hexPair t | _, _ => 37 :: hexPair (a :: b :: t) := by
        first | exact hexPair.eq_1 _ _ _ | rw [hexPair] | (rw [hexPair.eq_def]; dsimp only)
      rw [e]
      cases ha : hexD a with
      | none => exact .lone (fun _ _ _ e => by cases e; exact .inl ha) (pct_hex n (a :: b :: t) (by simp; omega))
      | some x => cases hb : hexD b with
        | none => exact .lone (fun _ _ _ e => by cases e; exact .inr hb) (pct_hex n (a :: b :: t) (by simp; omega))
        | some y => exact .hex ha hb (pct_hex n t (by omega))
    · rw [show hexPair (c :: a :: b :: t) = c :: hexPair (a :: b :: t) by rw [hexPair.eq_def]; split <;> simp_all]
      exact .char h (pct_hex n (a :: b :: t) (by simp; omega))

theorem take_while_app {p : Nat → Bool} : ∀ (b r : PStr), (∀ c ∈ b, p c = true) → (∀ c u, r = c :: u → p c = false) → (b ++ r).takeWhile p = b ∧ (b ++ r).dropWhile p = r
  | [], r, _, h => by cases r with | nil => simp | cons c u => simp [h c u rfl]
  | c :: b, r, h, h2 => by
    have ih := take_while_app b r (fun x hx => h x (List.mem_cons_of_mem _ hx)) h2
    simp [h c (by simp), ih]
def core (t : PStr) : Option (PStr × Option PStr) := match t.dropWhile Em.isWord with
  | 42 :: r => if t.takeWhile Em.isWord = [] then none else
    if r.takeWhile JsonMod.isDigit = [] then if r.dropWhile JsonMod.isDigit = [] then some (t.takeWhile Em.isWord, none) else none
    else if r.dropWhile JsonMod.isDigit = [] ∨ r.dropWhile JsonMod.isDigit = [42] then some (t.takeWhile Em.isWord, some (r.takeWhile JsonMod.isDigit)) else none
  | _ => none
theorem cont_core (t : PStr) : contMatch t = core (if t.getLast? = some 10 then t.dropLast else t) := rfl
def CoreIs (t b : PStr) (num : Option PStr) : Prop := b ≠ [] ∧ (∀ c ∈ b, Em.isWord c = true) ∧ match num with
  | none => t = b ++ [42]
  | some ds => ds ≠ [] ∧ (∀ c ∈ ds, 48 ≤ c ∧ c ≤ 57) ∧ (t = b ++ [42] ++ ds ∨ t = b ++ [42] ++ ds ++ [42])
theorem word_star : Em.isWord 42 = false := by decide
theorem all_take (p : Nat → Bool) (t : PStr) : ∀ c ∈ t.takeWhile p, p c = true := fun c h => List.all_eq_true.1 (List.all_takeWhile (l := t) (p := p)) c h
theorem dig_iff (c : Nat) : JsonMod.isDigit c = true ↔ 48 ≤ c ∧ c ≤ 57 := by simp [JsonMod.isDigit]
theorem core_is (t b : PStr) (num : Option PStr) : core t = some (b, num) ↔ CoreIs t b num := by
  constructor
  · intro h
    have e := List.takeWhile_append_dropWhile (p := Em.isWord) (l := t)
    unfold core at h
    split at h
    · rename_i r hr
      have e2 := List.takeWhile_append_dropWhile (p := JsonMod.isDigit) (l := r)
      rw [hr] at e
      split at h
      · cases h
      rename_i hb
      split at h
      · split at h
        · rename_i h1 h2
          cases h
          rw [h1, h2] at e2
          refine ⟨hb, all_take _ _, ?_⟩
          rw [← e2] at e; exact e.symm
        · cases h
      · rename_i h1
        split at h
        · rename_i h2
          cases h
          refine ⟨hb, all_take _ _, h1, fun c hc => (dig_iff c).1 (all_take _ _ c hc), ?_⟩
          rcases h2 with h2 | h2
          · left; rw [h2, List.append_nil] at e2; rw [e2]; simpa using e.symm
          · right; rw [h2] at e2
            have : t = t.takeWhile Em.isWord ++ 42 :: (r.takeWhile JsonMod.isDigit ++ [42]) := by rw [e2]; exact e.symm
            simpa using this
        · cases h
    · cases h
  · rintro ⟨hb, hw, h⟩
    have key : ∀ r, t = b ++ 42 :: r → t.takeWhile Em.isWord = b ∧ t.dropWhile Em.isWord = 42 :: r := fun r e => by
      rw [e]; exact take_while_app b _ hw fun c u e => by cases e; exact word_star
    cases num with
    | none =>
      obtain ⟨k1, k2⟩ := key [] h
      unfold core; rw [k2, k1]; simp [hb]
    | some ds =>
      obtain ⟨hd, hdig, h⟩ := h
      have hdig' : ∀ c ∈ ds, JsonMod.isDigit c = true := fun c hc => (dig_iff c).2 (hdig c hc)
      rcases h with h | h
      · obtain ⟨k1, k2⟩ := key ds (by simpa using h)
        obtain ⟨m1, m2⟩ := take_while_app ds [] hdig' (fun _ _ e => by cases e)
        rw [List.append_nil] at m1 m2
        unfold core; rw [k2, k1]; simp only [m1, m2, hb, hd, if_false, true_or, if_true]
      · obtain ⟨k1, k2⟩ := key (ds ++ [42]) (by simpa using h)
        obtain ⟨m1, m2⟩ := take_while_app ds [42] hdig' (fun _ _ e => by cases e; decide)
        unfold core; rw [k2, k1]; simp only [m1, m2, hb, hd, if_false, or_true, if_true]
theorem coreIs_end {t b num} (h : CoreIs t b num) : t.getLast? ≠ some 10 := by
  obtain ⟨_, _, h⟩ := h
  cases num with
  | none => rw [h]; simp
  | some ds =>
    obtain ⟨hd, hdig, h | h⟩ := h
    · rcases List.eq_nil_or_concat ds with rfl | ⟨u, x, rfl⟩
      · exact absurd rfl hd
      · rw [List.concat_eq_append] at h hdig
        have := hdig x (by simp)
        rw [h, show b ++ [42] ++ (u ++ [x]) = (b ++ [42] ++ u) ++ [x] by simp, List.getLast?_concat]
        intro e; cases e; omega
    · rw [h, List.getLast?_concat]; simp
theorem cont_is (name b : PStr) (num : Option PStr) : contMatch name = some (b, num) ↔ IsPart name b num := by
  have mid : IsPart name b num ↔ ∃ t tail, (tail = [] ∨ tail = [10]) ∧ name = t ++ tail ∧ CoreIs t b num := by
    constructor
    · rintro ⟨h1, h2, tail, ht, h⟩
      cases num with
      | none => exact ⟨b ++ [42], tail, ht, h, h1, h2, rfl⟩
      | some ds =>
        obtain ⟨h3, h4, h | h⟩ := h
        · exact ⟨_, tail, ht, h, h1, h2, h3, h4, .inl rfl⟩
        · exact ⟨_, tail, ht, h, h1, h2, h3, h4, .inr rfl⟩
    · rintro ⟨t, tail, ht, e, h1, h2, h⟩
      refine ⟨h1, h2, tail, ht, ?_⟩
      cases num with
      | none => rw [e, h]
      | some ds => obtain ⟨h3, h4, h | h⟩ := h
                   · exact ⟨h3, h4, .inl (by rw [e, h])⟩
                   · exact ⟨h3, h4, .inr (by rw [e, h])⟩
  rw [mid, cont_core]
  constructor
  · intro h
    by_cases l : name.getLast? = some 10
    · rw [if_pos l] at h
      refine ⟨name.dropLast, [10], .inr rfl, ?_, (core_is _ _ _).1 h⟩
      rcases List.eq_nil_or_concat name with rfl | ⟨u, x, rfl⟩
      · cases l
      · rw [List.concat_eq_append, List.getLast?_concat] at l; cases l; simp
    · rw [if_neg l] at h; exact ⟨name, [], .inl rfl, by simp, (core_is _ _ _).1 h⟩
  · rintro ⟨t, tail, ht, e, h⟩
    have k := (core_is _ _ _).2 h
    rcases ht with rfl | rfl
    · rw [List.append_nil] at e; subst e; rw [if_neg (coreIs_end h)]; exact k
    · subst e; rw [if_pos (by simp)]; simpa using k

/-! ### Loops -/

theorem set_self {l : List (List V)} {k : Nat} {v : List V} (h : k < l.length) (e : l.getD k [] = v) : l.set k v = l := by
  subst e
  apply List.ext_getElem (by simp)
  intro i h1 h2
  by_cases c : k = i
  · subst c; simp [h]
  · simp [c]
theorem its_set' {l : List (List V)} {k : Nat} {v : List V} (h : k < l.length) : (l.set k v).getD k [] = v := by simp [h]
theorem getD_set_ne {l : List (List V)} {k i : Nat} {v : List V} (h : k ≠ i) : (l.set k v).getD i [] = l.getD i [] := by simp [List.getD_eq_getElem?_getD, List.getElem?_set, h]
theorem getD_app {l m : List (List V)} {i : Nat} (h : i < l.length) : (l ++ m).getD i [] = l.getD i [] := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_new {l : List (List V)} {v : List V} : (l ++ [v]).getD l.length [] = v := by simp [List.getD_eq_getElem?_getD]
/-- A loop whose body changes only the variables -/
theorem for_typed {β δ ε : Type} (W : XWorld St V) (hW : W.next = tapeNext) (body : β → V → JM St V β) (enc : δ → β) (f : δ → ε → δ) (toV : ε → V) (k : Nat)
    (h : ∀ d x s, body (enc d) (toV x) s = (.ok (enc (f d x)), s)) : ∀ (l : List ε) (d : δ) (m : Nat) (s : St), k < s.its.length → s.its.getD k [] = l.map toV → l.length < m →
    forX W (.it k) body m (enc d) s = (.ok (enc (l.foldl f d)), { s with its := s.its.set k [] })
  | [], d, m, s, hk, hs, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    rw [forX, bind_run, hW, next_nil hs, show s.its.set k [] = s.its from set_self hk hs]; rfl
  | a :: l, d, m, s, hk, hs, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    rw [forX, bind_run, hW, next_cons (by rw [hs]; rfl)]
    dsimp only
    rw [bind_run, h d a _]
    dsimp only
    rw [for_typed W hW body enc f toV k h l (f d a) m { s with its := s.its.set k (l.map toV) } (by simpa using hk) (its_set hk) (by simp at hm; omega)]
    simp [List.set_set]
/-- A loop with an invariant of what is left, the variables and the state -/
theorem for_state {β : Type} (W : XWorld St V) (hW : W.next = tapeNext) (body : β → V → JM St V β) (k : Nat) (I : List V → β → St → Prop)
    (get : ∀ r v s, I r v s → s.its.getD k [] = r)
    (step : ∀ a r v s, I (a :: r) v s → ∃ v' s', body v a { s with its := s.its.set k r } = (.ok v', s') ∧ I r v' s') : ∀ (l : List V) (v : β) (m : Nat) (s : St), I l v s → l.length < m →
    ∃ v' s', forX W (.it k) body m v s = (.ok v', s') ∧ I [] v' s'
  | [], v, m, s, h, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    exact ⟨v, s, by rw [forX, bind_run, hW, next_nil (get _ _ _ h)]; rfl, h⟩
  | a :: l, v, m, s, h, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    obtain ⟨v1, s1, e1, h1⟩ := step a l v s h
    obtain ⟨v2, s2, e2, h2⟩ := for_state W hW body k I get step l v1 m s1 h1 (by simp at hm; omega)
    refine ⟨v2, s2, ?_, h2⟩
    rw [forX, bind_run, hW, next_cons (get _ _ _ h)]
    dsimp only
    rw [bind_run, e1]; exact e2

/-! ### The first loop: the dict of the sections -/

abbrev Grp := PStr × Nat × List V
def numV : Option Nat → V | none => .none | some k => .int k
def secV (x : Sec) : V := .tup (.chain [numV x.num, .str x.value, .bool x.enc])
def flat (G : List Grp) : List V := G.flatMap fun g => [.str g.1, .it g.2.1]
theorem key_find (b : PStr) : ∀ G : List Grp, keyIn (.str b) (flat G) = (G.find? (·.1 = b)).map fun g => .it g.2.1
  | [] => rfl
  | g :: G => by
    show (if V.str g.1 = V.str b then some (.it g.2.1) else keyIn (.str b) (flat G)) = _
    by_cases h : g.1 = b
    · simp [h]
    · rw [if_neg (by simpa using h), key_find b G]; simp [h]
theorem pairs_flat : ∀ G : List Grp, pairsOf (flat G) = G.map fun g => pairV g.1 (.it g.2.1)
  | [] => rfl
  | g :: G => by show _ :: pairsOf (flat G) = _; rw [pairs_flat G]; rfl
abbrev Wd (F n : Nat) := utQ F (n + 3)
theorem unq_val (F n : Nat) (t : PStr) (s : St) : g (Wd F n) "unquote" [.str t] s = (.ok (.str (uq t)), s) := by
  show ((unquP (utQ F (n + 2)) (.str t) { tape := [] }).1, s) = _
  by_cases h : 1 < t.length
  · rw [unq_steps F (n + 1) t _ h]; unfold uq; rw [if_pos h]
  · unfold unquP
    have : ¬((t.length : Int) > 1) := by omega
    rw [bind_run, show g (utQ F (n + 2)) "len" [.str t] { tape := [] } = (.ok (.int t.length), { tape := [] }) from rfl]
    dsimp only
    rw [bind_run, show cmpB (utQ F (n + 2)) ">" (.int t.length) ((utQ F (n + 2)).int 1) { tape := [] } = (.ok (decide ((t.length : Int) > 1)), { tape := [] }) from rfl]
    simp only [this, decide_false, Bool.false_eq_true, if_false]; unfold uq; rw [if_neg h]; rfl
theorem quote_val (F n : Nat) (t : PStr) (s : St) : g (Wd F n) "quote" [.str t] s = (.ok (.str (escT2 t)), s) := by
  show ((quoteStrP emR0 (.str t) { tape := [] }).1, s) = _
  rw [quote_esc]
theorem text_val (F n : Nat) (t : PStr) (s : St) : (Wd F n).text (.str t) s = (.ok t, s) := by
  show (do match ← pctOne (cs "%s") (.str t) with | .str t => return t | _ => outside : JM St V PStr) s = _
  rw [bind_run, show pctOne (cs "%s") (.str t) s = (.ok (.str ([] ++ t)), s) from rfl]; rfl
theorem quoted_eq (t : PStr) : cs "\"" ++ escT2 t ++ cs "\"" = quoted t := by rw [show cs "\"" = [34] by decide]; simp [quoted]

def kV : Option PStr → V | some k => .str k | none => .none
theorem pass_plain (F n d : Nat) (new : List V) (p : Par) (h : contMatch p.1 = none) (s : St) :
    parPass (Wd F n) (.it d) new (parV p) s = (.ok (new ++ [pairV p.1 (.str (quoted (uq p.2)))]), s) := by
  unfold parPass
  rw [bind_run, show (Wd F n).unpack2 (parV p) s = (.ok (.str p.1, .str p.2), s) from rfl]
  dsimp only
  rw [bind_run, show (Wd F n).op (.meth "endswith") [.str p.1, (Wd F n).str (cs "*")] s = (.ok (.bool ((cs "*").isSuffixOf p.1)), s) from rfl]
  dsimp only
  rw [bind_run, unq_val]
  dsimp only
  rw [bind_run, show g (Wd F n) "rfc2231_continuation.match" [.str p.1] s = (.ok (match contMatch p.1 with
    | some (n, k) => .cons (.glob "match") (.chain [.str n, kV k]) | none => .none), s) from rfl, h]
  dsimp only
  rw [bind_run, show (Wd F n).truth .none s = (.ok false, s) from rfl]
  dsimp only
  simp only [Bool.false_eq_true, if_false]
  rw [bind_run, quote_val]
  dsimp only
  rw [bind_run, text_val]
  dsimp only
  rw [quoted_eq]; rfl
def put (d : Nat) (b : PStr) (v : V) (s : St) : St := match keyIn (.str b) (s.its.getD d []) with
  | some (.it j) => { s with its := s.its.set j (s.its.getD j [] ++ [v]) }
  | _ => { s with its := ((s.its ++ [[]]).set d (s.its.getD d [] ++ [V.str b, V.it s.its.length])).set s.its.length [v] }
theorem pass_sec (F n d : Nat) (new : List V) (p : Par) (b : PStr) (x : Sec) (h : secOf p = some (b, x)) (hl : ∀ b ds, contMatch p.1 = some (b, some ds) → ds.length ≤ 4300) (s : St) (hd : d < s.its.length)
    (hk : ∀ v, keyIn (.str b) (s.its.getD d []) = some v → ∃ j, v = .it j) :
    parPass (Wd F n) (.it d) new (parV p) s = (.ok new, put d b (secV x) s) := by
  unfold secOf at h
  cases hm : contMatch p.1 with
  | none => rw [hm] at h; cases h
  | some m =>
  obtain ⟨b', k⟩ := m
  rw [hm] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold parPass
  rw [bind_run, show (Wd F n).unpack2 (parV p) s = (.ok (.str p.1, .str p.2), s) from rfl]
  dsimp only
  rw [bind_run, show (Wd F n).op (.meth "endswith") [.str p.1, (Wd F n).str (cs "*")] s = (.ok (.bool (([42] : PStr).isSuffixOf p.1)), s) from rfl]
  dsimp only
  rw [bind_run, unq_val]
  dsimp only
  rw [bind_run, show g (Wd F n) "rfc2231_continuation.match" [.str p.1] s = (.ok (match contMatch p.1 with
    | some (n, k) => .cons (.glob "match") (.chain [.str n, kV k]) | none => .none), s) from rfl, hm]
  dsimp only
  rw [bind_run, show (Wd F n).truth (.cons (.glob "match") (.chain [.str b', kV k])) s = (.ok true, s) from rfl]
  dsimp only
  simp only [if_true]
  rw [bind_run, show (Wd F n).op (.meth "group") [.cons (.glob "match") (.chain [.str b', kV k]), (Wd F n).str (cs "name"), (Wd F n).str (cs "num")] s =
    (.ok (.tup (.chain [.str b', kV k])), s) from rfl]
  dsimp only
  rw [bind_run, show (Wd F n).unpack2 (.tup (.chain [.str b', kV k])) s = (.ok (.str b', kV k), s) from rfl]
  dsimp only
  have num : ∀ K : V → JM St V (List V), (if (Wd F n).isNone (kV k) = true then pure (kV k) >>= K else g (Wd F n) "int" [kV k] >>= K) s = K (numV (k.map val)) s := fun K => by
    cases k with
    | none => rfl
    | some ds =>
      obtain ⟨_, _, _, _, hd, hdig, _⟩ := (cont_is _ _ _).1 hm
      show ((match intT ds with | some i => pure (.int i) | none => raise (.py (.valueError "invalid literal for int() with base 10")) : JM St V V) >>= K) s = _
      rw [int_digits hdig hd (hl _ _ hm)]; rfl
  refine (num _).trans ?_
  have dflt : (Wd F n).op (.meth "setdefault") [.it d, .str b', (Wd F n).list []] s = (do
      match keyIn (.str b') (← cell d) with
      | some r => return r
      | none => do
        let r ← newIter []
        let _ ← putCell d ((← cell d) ++ [.str b', r])
        return r : JM St V V) s := rfl
  rw [bind_run, dflt, bind_run, show cell d s = (.ok (s.its.getD d []), s) from rfl]
  dsimp only
  unfold put
  cases hf : keyIn (.str b') (s.its.getD d []) with
  | some v =>
    obtain ⟨j, rfl⟩ := hk v hf
    rfl
  | none =>
    have e1 : (newIter [] >>= fun r => cell d >>= fun c => putCell d (c ++ [.str b', r]) >>= fun _ => (pure r : JM St V V)) s =
        (.ok (.it s.its.length), { s with its := (s.its ++ [[]]).set d (s.its.getD d [] ++ [V.str b', V.it s.its.length]) }) := by
      rw [← getD_app (m := [[]]) hd]; rfl
    dsimp only
    rw [show ((do let r ← newIter []; let _ ← putCell d ((← cell d) ++ [.str b', r]); return r : JM St V V) s) = _ from e1]
    dsimp only
    have e2 : ((s.its ++ [[]]).set d (s.its.getD d [] ++ [V.str b', V.it s.its.length])).getD s.its.length [] = [] := by rw [getD_set_ne (by omega), getD_new]
    rw [bind_run]
    show ((.ok new, { s with its := ((s.its ++ [[]]).set d (s.its.getD d [] ++ [V.str b', V.it s.its.length])).set s.its.length (((s.its ++ [[]]).set d (s.its.getD d [] ++ [V.str b', V.it s.its.length])).getD s.its.length [] ++ [secV ⟨k.map val, uq p.2, ([42] : PStr).isSuffixOf p.1⟩]) }) : Out St V (List V)) = _
    rw [e2]; rfl

/-- The dict `it d` has the names and lists of `G`; `k` is the iterator of the loop. -/
structure Dict (s : St) (d k : Nat) (G : List Grp) : Prop where
  d1 : d < s.its.length
  k1 : k < s.its.length
  dk : d ≠ k
  own : s.its.getD d [] = flat G
  cells : ∀ g ∈ G, s.its.getD g.2.1 [] = g.2.2 ∧ g.2.1 < s.its.length ∧ g.2.1 ≠ d ∧ g.2.1 ≠ k
  apart : (G.map (·.2.1)).Nodup
  names : (G.map (·.1)).Nodup
def addTo (b : PStr) (v : V) (new : Nat) (G : List Grp) : List Grp :=
  if b ∈ G.map (·.1) then G.map fun g => if g.1 = b then (g.1, g.2.1, g.2.2 ++ [v]) else g else G ++ [(b, new, [v])]
theorem flat_map {f : Grp → Grp} (h : ∀ g, (f g).1 = g.1 ∧ (f g).2.1 = g.2.1) (G : List Grp) : flat (G.map f) = flat G := by
  unfold flat; rw [List.flatMap_map]; congr 1; funext g; rw [(h g).1, (h g).2]
theorem nodup_eq {α β : Type} [DecidableEq β] {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, _, h, _, _, _ => by cases h
  | x :: l, h, a, ha, b, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hb') h.1
    · exact absurd (e ▸ List.mem_map_of_mem ha') h.1
    · exact nodup_eq h.2 a ha' b hb' e
theorem dict_put {s : St} {d k : Nat} {G : List Grp} (D : Dict s d k G) (b : PStr) (v : V) :
    Dict (put d b v s) d k (addTo b v s.its.length G) ∧ (put d b v s).its.getD k [] = s.its.getD k [] := by
  unfold put
  rw [D.own, key_find]
  unfold addTo
  cases hf : G.find? (·.1 = b) with
  | some g0 =>
    have m := List.mem_of_find?_eq_some hf
    have e : g0.1 = b := by simpa using List.find?_some hf
    subst e
    obtain ⟨c1, c2, c3, c4⟩ := D.cells g0 m
    rw [if_pos (List.mem_map_of_mem m)]
    dsimp only [Option.map_some]
    refine ⟨⟨by simpa using D.d1, by simpa using D.k1, D.dk, ?_, ?_, ?_, ?_⟩, getD_set_ne c4⟩
    · rw [getD_set_ne c3, D.own, flat_map fun g => ⟨by split <;> rfl, by split <;> rfl⟩]
    · intro g' hg'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
      obtain ⟨a1, a2, a3, a4⟩ := D.cells g hg
      by_cases q : g.1 = g0.1
      · have : g = g0 := nodup_eq D.names g hg g0 m q
        subst this
        simp only [if_true]
        exact ⟨by rw [its_set c2, c1], by simpa using a2, a3, a4⟩
      · have ne : g0.2.1 ≠ g.2.1 := fun h => q (by rw [nodup_eq D.apart g hg g0 m h.symm])
        simp only [q, if_false]
        exact ⟨by rw [getD_set_ne ne, a1], by simpa using a2, a3, a4⟩
    · rw [List.map_map]
      rw [show (fun g : Grp => g.2.1) ∘ (fun g => if g.1 = g0.1 then (g.1, g.2.1, g.2.2 ++ [v]) else g) = (·.2.1) from funext fun g => by simp only [Function.comp]; split <;> rfl]; exact D.apart
    · rw [List.map_map]
      rw [show (fun g : Grp => g.1) ∘ (fun g => if g.1 = g0.1 then (g.1, g.2.1, g.2.2 ++ [v]) else g) = (·.1) from funext fun g => by simp only [Function.comp]; split <;> rfl]; exact D.names
  | none =>
    have no : b ∉ G.map (·.1) := fun h => by
      obtain ⟨g, hg, e⟩ := List.mem_map.1 h
      have := List.find?_eq_none.1 hf g hg
      simp [e] at this
    rw [if_neg no]
    dsimp only [Option.map_none]
    have d1 := D.d1; have k1 := D.k1
    refine ⟨⟨by simp; omega, by simp; omega, D.dk, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [getD_set_ne (by omega), its_set' (by simp; omega)]; simp [flat]
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨a1, a2, a3, a4⟩ := D.cells g hg
        exact ⟨by rw [getD_set_ne (by omega), getD_set_ne (Ne.symm a3), getD_app a2, a1], by simp; omega, a3, a4⟩
      · rw [List.mem_singleton] at hg; subst hg
        exact ⟨its_set' (by simp), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨D.apart, by simp, fun a ha b hb e => ?_⟩
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      have := (D.cells g hg).2.1; omega
    · rw [List.map_append, List.nodup_append]
      refine ⟨D.names, by simp, fun a ha c hc e => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
      subst hc; subst e; exact no ha
    · rw [getD_set_ne (by omega), getD_set_ne D.dk, getD_app k1]

theorem firsts_snoc (b : PStr) : ∀ l : List PStr, firsts (l ++ [b]) = if b ∈ l then firsts l else firsts l ++ [b]
  | [] => rfl
  | a :: l => by
    rw [List.cons_append, firsts, firsts_snoc b l, firsts]
    by_cases h : b ∈ l
    · simp [h]
    · by_cases e : b = a
      · subst e; simp [h]
      · simp [h, e]
theorem firsts_mem (b : PStr) : ∀ l : List PStr, b ∈ firsts l ↔ b ∈ l
  | [] => Iff.rfl
  | a :: l => by
    rw [firsts, List.mem_cons, List.mem_filter, firsts_mem b l, List.mem_cons]
    by_cases e : b = a <;> simp [e]
/-- The groups hold the sections of `l`. -/
def Holds (G : List Grp) (l : List Par) : Prop := G.map (·.1) = bases l ∧ ∀ g ∈ G, g.2.2 = (partsOf g.1 l).map secV
theorem holds_plain {G l p} (h : Holds G l) (e : secOf p = none) : Holds G (l ++ [p]) := by
  unfold Holds bases partsOf at *; simpa [List.filterMap_append, e] using h
theorem holds_sec {G l p b x} (h : Holds G l) (e : secOf p = some (b, x)) (new : Nat) : Holds (addTo b (secV x) new G) (l ++ [p]) := by
  obtain ⟨h1, h2⟩ := h
  have mem : b ∈ G.map (·.1) ↔ b ∈ l.filterMap fun p => (secOf p).map (·.1) := by rw [h1]; exact firsts_mem b _
  have eb : bases (l ++ [p]) = if b ∈ G.map (·.1) then bases l else bases l ++ [b] := by
    unfold bases; rw [List.filterMap_append, show [p].filterMap (fun p => (secOf p).map (·.1)) = [b] by simp [e], firsts_snoc]
    by_cases q : b ∈ G.map (·.1)
    · rw [if_pos q, if_pos (mem.1 q)]
    · rw [if_neg q, if_neg fun h => q (mem.2 h)]
  have ep : ∀ c, partsOf c (l ++ [p]) = partsOf c l ++ if b = c then [x] else [] := fun c => by
    unfold partsOf; rw [List.filterMap_append]; congr 1
    by_cases q : b = c <;> simp [e, q]
  unfold addTo
  by_cases q : b ∈ G.map (·.1)
  · rw [if_pos q] at eb ⊢
    refine ⟨?_, fun g' hg' => ?_⟩
    · rw [eb, List.map_map, ← h1]; congr 1; funext g; simp only [Function.comp]; split <;> rfl
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
      by_cases c : g.1 = b
      · simp only [c, if_true]; rw [ep, h2 g hg, c]; simp
      · simp only [c, if_false]; rw [ep, h2 g hg, if_neg (Ne.symm c)]; simp
  · rw [if_neg q] at eb ⊢
    refine ⟨by rw [eb, ← h1]; simp, fun g hg => ?_⟩
    rcases List.mem_append.1 hg with hg | hg
    · rw [ep, h2 g hg, if_neg fun c => q (by rw [c]; exact List.mem_map_of_mem hg)]; simp
    · rw [List.mem_singleton] at hg; subst hg
      have none_ : partsOf b l = [] := by
        unfold partsOf
        rw [List.filterMap_eq_nil_iff]
        intro p' hp'
        cases hs : secOf p' with
        | none => rfl
        | some y =>
          have : y.1 ≠ b := fun c => q (mem.2 (List.mem_filterMap.2 ⟨p', hp', by rw [hs, ← c]; rfl⟩))
          simp [this]
      dsimp only
      rw [ep, none_]; simp
end PyLean.TextLibs.Rt.Par
