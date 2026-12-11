import PyLean.Ipaddress.Parse6Errors

/-!
The characters `_BaseV6._ip_int_from_string` (Lib/ipaddress.py:1649-1760) accepts: a text it
parses holds only hex digits, `:` and `.` (`v6C`). Every part of the split is either parsed by
`_parse_hextet` (hex digits only, :1762-1785), or is the IPv4 suffix that `IPv4Address` parses
(decimal digits and `.`, :1180-1239), or is one of the empty parts around `::` that the layout
(:1710-1745) skips. Used for `exploded` of a scoped `IPv6Network`, whose re-parse sees `%`.
-/

namespace PyLean.Ipaddress

open PyLean

theorem splitMax_mem (sep : Char) : ∀ (m : Nat) (s : List Char) (c : Char), c ∈ s → c ≠ sep →
    ∃ p ∈ splitMax sep m s, c ∈ p
  | _, [], _, h, _ => by cases h
  | m, d :: cs, c, h, hc => by
    unfold splitMax
    by_cases hd : d = sep ∧ m > 0
    · rw [if_pos hd]
      have hcs : c ∈ cs := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd (e.trans hd.1) hc
        · exact e
      obtain ⟨p, hp, hcp⟩ := splitMax_mem sep (m - 1) cs c hcs hc
      exact ⟨p, List.mem_cons_of_mem _ hp, hcp⟩
    · rw [if_neg hd]
      have ih : c = d ∨ ∃ p ∈ splitMax sep m cs, c ∈ p := by
        rcases List.mem_cons.mp h with e | e
        · exact Or.inl e
        · exact Or.inr (splitMax_mem sep m cs c e hc)
      cases hs : splitMax sep m cs with
      | nil =>
        rcases ih with e | ⟨p, hp, _⟩
        · exact ⟨[d], by simp, by simp [e]⟩
        · rw [hs] at hp; cases hp
      | cons q qs =>
        rcases ih with e | ⟨p, hp, hcp⟩
        · exact ⟨d :: q, by simp, by simp [e]⟩
        · rw [hs] at hp
          rcases List.mem_cons.mp hp with e | e
          · subst e; exact ⟨d :: p, by simp, List.mem_cons_of_mem _ hcp⟩
          · exact ⟨p, List.mem_cons_of_mem _ e, hcp⟩

theorem splitOn1_mem (sep : Char) : ∀ (s : List Char) (c : Char), c ∈ s → c ≠ sep →
    ∃ p ∈ splitOn1 sep s, c ∈ p
  | [], _, h, _ => by cases h
  | d :: cs, c, h, hc => by
    unfold splitOn1
    by_cases hd : d = sep
    · rw [if_pos hd]
      have hcs : c ∈ cs := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd (e.trans hd) hc
        · exact e
      obtain ⟨p, hp, hcp⟩ := splitOn1_mem sep cs c hcs hc
      exact ⟨p, List.mem_cons_of_mem _ hp, hcp⟩
    · rw [if_neg hd]
      have ih : c = d ∨ ∃ p ∈ splitOn1 sep cs, c ∈ p := by
        rcases List.mem_cons.mp h with e | e
        · exact Or.inl e
        · exact Or.inr (splitOn1_mem sep cs c e hc)
      cases hs : splitOn1 sep cs with
      | nil =>
        rcases ih with e | ⟨p, hp, _⟩
        · exact ⟨[d], by simp, by simp [e]⟩
        · rw [hs] at hp; cases hp
      | cons q qs =>
        rcases ih with e | ⟨p, hp, hcp⟩
        · exact ⟨d :: q, by simp, by simp [e]⟩
        · rw [hs] at hp
          rcases List.mem_cons.mp hp with e | e
          · subst e; exact ⟨d :: p, by simp, List.mem_cons_of_mem _ hcp⟩
          · exact ⟨p, List.mem_cons_of_mem _ e, hcp⟩

theorem parseOctets_ok : ∀ (os : List (List Char)) (bs : List Nat), parseOctets os = .ok bs →
    ∀ o ∈ os, o.all isDigitC = true
  | [], _, _, o, h => by cases h
  | o :: os, bs, h, q, hq => by
    unfold parseOctets at h
    cases ho : parseOctet o with
    | error e => rw [ho] at h; cases h
    | ok v =>
      rw [ho] at h
      cases hr : parseOctets os with
      | error e => rw [hr] at h; cases h
      | ok bs' =>
        rcases List.mem_cons.mp hq with e | e
        · subst e
          unfold parseOctet at ho
          by_cases h1 : q.isEmpty = true
          · simp [h1] at ho
          by_cases h2 : q.all isDigitC = true
          · exact h2
          · simp [h2] at ho; split at ho <;> cases ho
        · exact parseOctets_ok os bs' hr q e

/-- A text `IPv4Address` parses holds only decimal digits and `.`. -/
theorem ipIntFromString4_chars (x : List Char) (v : Nat) (h : ipIntFromString4 x = .ok v) :
    ∀ c ∈ x, quadC c = true := by
  intro c hc
  by_cases hdot : c = '.'
  · simp [quadC, hdot]
  unfold ipIntFromString4 at h
  by_cases h0 : x.isEmpty = true
  · simp [h0] at h
  rw [if_neg h0] at h
  simp only at h
  by_cases h4 : (splitOn1 '.' x).length ≠ 4
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  cases hp : parseOctets (splitOn1 '.' x) with
  | error e => rw [hp] at h; obtain ⟨o, e⟩ := e; simp at h
  | ok bs =>
    obtain ⟨p, hp', hcp⟩ := splitOn1_mem '.' x c hc hdot
    have := List.all_eq_true.mp (parseOctets_ok _ bs hp p hp') c hcp
    simp [quadC, this]

theorem ipv4Init_chars (x : List Char) (v : Nat) (h : ipv4Init (.str x) = .ok v) :
    ∀ c ∈ x, quadC c = true := by
  by_cases hs : '/' ∈ x
  · simp [ipv4Init, hs] at h
  · simp only [ipv4Init, hs, ↓reduceIte] at h; exact ipIntFromString4_chars x v h

theorem mem_dropLast_or {α : Type} [Inhabited α] : ∀ (P : List α) (p : α), p ∈ P →
    p ∈ P.dropLast ∨ p = P.getLast!
  | [], _, h => by cases h
  | [a], p, h => by simp at h; simp [h]
  | a :: b :: t, p, h => by
    rcases List.mem_cons.mp h with e | e
    · subst e; left; simp
    · rcases mem_dropLast_or (b :: t) p e with e' | e'
      · left; simp only [List.dropLast_cons₂]; exact List.mem_cons_of_mem _ e'
      · right; rw [e']; simp

/-- A part of the split either survives the IPv4-suffix step or is the suffix `IPv4Address`
parsed. -/
theorem suffix_parts (s : List Char) (P Q : List (List Char)) (h : ipv6Suffix s P = .ok Q) :
    ∀ p ∈ P, p ∈ Q ∨ ∀ c ∈ p, quadC c = true := by
  intro p hp
  unfold ipv6Suffix at h
  by_cases hd : '.' ∈ P.getLast!
  · rw [if_pos hd] at h
    cases hv : ipv4Init (.str P.getLast!) with
    | error e => rw [hv] at h; cases h
    | ok v =>
      rw [hv] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rcases mem_dropLast_or P p hp with e | e
      · left; exact List.mem_append_left _ e
      · right; rw [e]; exact ipv4Init_chars _ v hv
  · rw [if_neg hd] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; left; exact hp

theorem parseHextets_allHex : ∀ (P : List (List Char)) (vs : List Nat), parseHextets P = .ok vs →
    ∀ p ∈ P, p.all isHexC = true
  | [], _, _, p, h => by cases h
  | q :: qs, vs, h, p, hp => by
    unfold parseHextets at h
    cases hq : parseHextet q with
    | error e => rw [hq] at h; cases h
    | ok v =>
      rw [hq] at h
      cases hr : parseHextets qs with
      | error e => rw [hr] at h; cases h
      | ok vs' =>
        rcases List.mem_cons.mp hp with e | e
        · subst e
          unfold parseHextet at hq
          by_cases h2 : p.all isHexC = true
          · exact h2
          · simp [h2] at hq
        · exact parseHextets_allHex qs vs' hr p e

theorem innerEmpty_mem (Q : List (List Char)) (k : Nat) (hk : k ∈ innerEmpty Q) :
    1 ≤ k ∧ k + 1 < Q.length ∧ Q[k]? = some [] := by
  unfold innerEmpty at hk
  obtain ⟨⟨p, i⟩, hm, he⟩ := List.mem_filterMap.mp hk
  by_cases hp : p.isEmpty = true
  · simp only [hp, ↓reduceIte, Option.some.injEq] at he
    subst he
    have hm' := List.mem_zipIdx hm
    obtain ⟨_, hi, hget⟩ := hm'
    simp only [Nat.zero_add, List.length_take, List.length_drop] at hi hget
    have hp' : p = [] := List.isEmpty_iff.mp hp
    refine ⟨by omega, by omega, ?_⟩
    have : ((Q.drop 1).take (Q.length - 2))[i]? = some p := by
      rw [List.getElem?_eq_getElem (by simp; omega)]; simp [hget]
    rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop] at this
    rw [show 1 + i = i + 1 by omega] at this
    rw [this, hp']
  · simp [hp] at he

theorem head!_getElem? (Q : List (List Char)) (h : 0 < Q.length) : Q[0]? = some Q.head! := by
  cases Q with
  | nil => simp at h
  | cons a t => rfl

theorem getLast!_getElem? (Q : List (List Char)) (h : 0 < Q.length) :
    Q[Q.length - 1]? = some Q.getLast! := by
  rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?]
  rw [List.getElem?_eq_getElem (by omega)]
  simp

/-- Every part of a layout the hextet loops accept is parsed or is empty. -/
theorem layout_parts (s : List Char) (Q : List (List Char)) (hi lo sk n : Nat)
    (hl : ipv6Layout s Q = .ok (hi, lo, sk)) (hh : ipv6Hextets s Q hi lo sk = .ok n) :
    ∀ q ∈ Q, q = [] ∨ q.all isHexC = true := by
  have hparsed : ∀ q ∈ Q.take hi ++ Q.drop (Q.length - lo), q.all isHexC = true := by
    unfold ipv6Hextets at hh
    cases hp : parseHextets (Q.take hi ++ Q.drop (Q.length - lo)) with
    | error e => rw [hp] at hh; obtain ⟨p, e⟩ := e; simp [throw, throwThe, MonadExceptOf.throw] at hh
    | ok vs => exact parseHextets_allHex _ vs hp
  intro q hq
  obtain ⟨i, hi', hqi⟩ := List.getElem_of_mem hq
  have hgi : Q[i]? = some q := by rw [List.getElem?_eq_getElem hi', hqi]
  by_cases c1 : i < hi
  · right; apply hparsed; apply List.mem_append_left
    rw [List.mem_iff_getElem?]; exact ⟨i, by rw [List.getElem?_take, if_pos c1, hgi]⟩
  by_cases c2 : Q.length - lo ≤ i
  · right; apply hparsed; apply List.mem_append_right
    rw [List.mem_iff_getElem?]
    exact ⟨i - (Q.length - lo), by rw [List.getElem?_drop, show Q.length - lo + (i - (Q.length - lo)) = i by omega, hgi]⟩
  left
  have h9 : ¬ Q.length > 9 := by
    intro h9; unfold ipv6Layout at hl; simp [h9] at hl; cases hl
  have h2 : ¬ 2 ≤ (innerEmpty Q).length := by
    intro h2; unfold ipv6Layout at hl; rw [skipScan_eq] at hl
    simp [h9, decide_eq_true h2] at hl; cases hl
  cases hk : innerEmpty Q with
  | nil =>
    rw [layout_noskip s Q h9 hk] at hl
    by_cases a : Q.length ≠ 8
    · rw [if_pos a] at hl; cases hl
    rw [if_neg a] at hl
    by_cases b : Q.head!.isEmpty = true
    · rw [if_pos b] at hl; cases hl
    rw [if_neg b] at hl
    by_cases c : Q.getLast!.isEmpty = true
    · rw [if_pos c] at hl; cases hl
    rw [if_neg c] at hl
    cases hl; omega
  | cons k t =>
    have ht : t = [] := by
      rw [hk] at h2; cases t with
      | nil => rfl
      | cons _ _ => simp at h2
    subst ht
    obtain ⟨k1, k2, k3⟩ := innerEmpty_mem Q k (by rw [hk]; simp)
    rw [layout_skip s Q k h9 hk] at hl
    by_cases a : Q.head!.isEmpty = true ∧ layoutHi Q k ≠ 0
    · rw [if_pos a] at hl; cases hl
    rw [if_neg a] at hl
    by_cases b : Q.getLast!.isEmpty = true ∧ layoutLo Q k ≠ 0
    · rw [if_pos b] at hl; cases hl
    rw [if_neg b] at hl
    by_cases c : 8 < layoutHi Q k + layoutLo Q k + 1
    · rw [if_pos c] at hl; cases hl
    rw [if_neg c] at hl
    simp only [Except.ok.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, -⟩ := hl
    have h0 := head!_getElem? Q (by omega)
    have hL := getLast!_getElem? Q (by omega)
    simp only [layoutHi, layoutLo] at c1 c2 a b
    by_cases e1 : i = k
    · subst e1; rw [hgi] at k3; cases k3; rfl
    by_cases e2 : i = 0
    · subst e2
      by_cases hh0 : Q.head!.isEmpty = true
      · rw [hgi] at h0; cases h0; exact List.isEmpty_iff.mp hh0
      · simp only [hh0, Bool.false_eq_true, ↓reduceIte] at c1; omega
    by_cases e3 : i = Q.length - 1
    · subst e3
      by_cases hl0 : Q.getLast!.isEmpty = true
      · rw [hgi] at hL; cases hL; exact List.isEmpty_iff.mp hl0
      · simp only [hl0, Bool.false_eq_true, ↓reduceIte] at c2; omega
    exfalso
    by_cases hh0 : Q.head!.isEmpty = true <;> by_cases hl0 : Q.getLast!.isEmpty = true <;>
      simp only [hh0, hl0, true_and, Bool.false_eq_true, false_and, not_false_eq_true, ↓reduceIte,
        Decidable.not_not] at c1 c2 a b <;> omega

/-- `v6C`, the characters a parsed IPv6 text can hold. -/
theorem quad_v6C (c : Char) (h : quadC c = true) : v6C c = true := by
  have := v6C_of_quad [c] (by simp [h])
  simpa using this

/-- `_ip_int_from_string` accepts only texts made of hex digits, `:` and `.`. -/
theorem ipIntFromString6_chars (s : List Char) (n : Nat) (h : ipIntFromString6 s = .ok n) :
    ∀ c ∈ s, v6C c = true := by
  intro c hc
  by_cases hcol : c = ':'
  · simp [v6C, hcol]
  have h0 : s ≠ [] := by intro e; subst e; cases hc
  by_cases h45 : s.length > 45
  · unfold ipIntFromString6 at h
    have he : s.isEmpty = false := by cases s <;> simp_all
    simp only [he, h45, Bool.false_eq_true, ↓reduceIte] at h
    cases h
  by_cases h3 : (splitMax ':' 9 s).length < 3
  · unfold ipIntFromString6 at h
    have he : s.isEmpty = false := by cases s <;> simp_all
    simp only [he, h45, h3, Bool.false_eq_true, ↓reduceIte] at h
    cases h
  rw [prefix_eq s h0 (by omega) (by omega)] at h
  cases hsuf : ipv6Suffix s (splitMax ':' 9 s) with
  | error e => rw [hsuf] at h; cases h
  | ok Q =>
    rw [hsuf] at h
    simp only [bind, Except.bind] at h
    cases hlay : ipv6Layout s Q with
    | error e => rw [hlay] at h; cases h
    | ok t =>
      rw [hlay] at h
      obtain ⟨hi, lo, sk⟩ := t
      have hQ := layout_parts s Q hi lo sk n hlay h
      obtain ⟨p, hp, hcp⟩ := splitMax_mem ':' 9 s c hc hcol
      rcases suffix_parts s _ Q hsuf p hp with hpQ | hq
      · rcases hQ p hpQ with e | e
        · subst e; cases hcp
        · exact v6C_of_hex p e |> fun h => List.all_eq_true.mp h c hcp
      · exact quad_v6C c (hq c hcp)

end PyLean.Ipaddress
