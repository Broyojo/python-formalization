import PyLean.CoreLibs.ArgMod.Opt

/-! Which arguments are options: the statements about `_get_option_tuples` and `_parse_optional`, and the laws of `--` and of abbreviations. -/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

section
variable {ω U : Type} (W : World ω U) (P : Parser U)

/-- `s.partition('=')`: the text before the first `=`, and the text after it if there is one. -/
def CutAt (s pre : PStr) (ex : Option PStr) : Prop := 61 ∉ pre ∧ match ex with
  | none => s = pre
  | some e => s = pre ++ 61 :: e
theorem partEq_iff : ∀ (s pre : PStr) (ex : Option PStr), partEq s = (pre, ex) ↔ CutAt s pre ex
  | [], pre, ex => by
    unfold partEq CutAt
    constructor
    · intro h; cases h; simp
    · rintro ⟨_, h⟩
      cases ex with
      | none => simp at h; subst h; rfl
      | some e => simp at h
  | c :: l, pre, ex => by
    unfold partEq CutAt
    by_cases h : c = 61
    · subst h
      simp only [ite_true, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; simp
      · rintro ⟨h1, h2⟩
        cases pre with
        | nil => cases ex with
          | none => simp at h2
          | some e => simp at h2; simp [h2]
        | cons d pre => cases ex with
          | none => simp only [List.cons.injEq] at h2; rw [← h2.1] at h1; simp at h1
          | some e => simp only [List.cons_append, List.cons.injEq] at h2; rw [← h2.1] at h1; simp at h1
    · simp only [if_neg h, Prod.mk.injEq]
      cases pre with
      | nil =>
        constructor
        · rintro ⟨h1, _⟩; cases h1
        · rintro ⟨_, h2⟩
          cases ex with
          | none => cases h2
          | some e => simp only [List.nil_append, List.cons.injEq] at h2; exact absurd h2.1 h
      | cons d pre =>
        have ih := partEq_iff l pre ex
        unfold CutAt at ih
        rw [Prod.ext_iff] at ih
        simp only [List.mem_cons, not_or]
        have hc1 : c :: (partEq l).1 = d :: pre ↔ c = d ∧ (partEq l).1 = pre := List.cons.injEq .. ▸ Iff.rfl
        rw [hc1]
        constructor
        · rintro ⟨⟨rfl, h1⟩, h2⟩
          obtain ⟨g1, g2⟩ := ih.1 ⟨h1, h2⟩
          refine ⟨⟨fun e => h e.symm, g1⟩, ?_⟩
          cases ex with
          | none => exact congrArg (List.cons c) g2
          | some e => exact congrArg (List.cons c) g2
        · rintro ⟨⟨h1, h2⟩, h3⟩
          cases ex with
          | none =>
            obtain ⟨e1, e2⟩ := List.cons.inj h3
            have := ih.2 ⟨h2, e2⟩
            exact ⟨⟨e1, this.1⟩, this.2⟩
          | some e =>
            obtain ⟨e1, e2⟩ := List.cons.inj h3
            have := ih.2 ⟨h2, e2⟩
            exact ⟨⟨e1, this.1⟩, this.2⟩

/-- `_get_option_tuples(s)` for a text of two characters or more whose first is a prefix character. With `pre` and `ex` before and after the first `=`: if the second is a prefix character too, the
option strings that begin with `pre`, in the order in which they were added, with the explicit argument `ex`; none without `allow_abbrev`. Else also the option of the first two
characters, with all that follows them as its explicit argument, and the others only with `allow_abbrev`. -/
def TuplesAre (s : PStr) (r : List (Tup U)) : Prop := ∀ c d rest pre ex, s = c :: d :: rest → CutAt s pre ex →
  let long (q : PStr × Act U) : Tup U := ⟨some q.2, q.1, ex.map fun _ => [61], ex⟩
  if d ∈ P.chars then r = if P.abbrev_ then (P.optMap.filter fun q => pre.isPrefixOf q.1).map long else []
  else r = (P.optMap.filter fun q => decide (q.1 = [c, d]) || P.abbrev_ && pre.isPrefixOf q.1).map fun q => if q.1 = [c, d] then ⟨some q.2, q.1, some [], some rest⟩ else long q
theorem filterMap_split {α β : Type} (p : α → Bool) (g : α → β) (f : α → Option β) (h : ∀ a, f a = if p a then some (g a) else none) : ∀ l : List α, l.filterMap f = (l.filter p).map g
  | [] => rfl
  | a :: l => by
    have := filterMap_split p g f h l
    cases e : p a <;> simp [h, e, this]
theorem tuples_iff (s : PStr) (r : List (Tup U)) (h : ∃ c d rest, s = c :: d :: rest ∧ c ∈ P.chars) : TuplesAre P s r ↔ optionTuples P s = .ok r := by
  obtain ⟨c, d, rest, rfl, hc⟩ := h
  have e : ∀ pre ex, CutAt (c :: d :: rest) pre ex ↔ (pre, ex) = partEq (c :: d :: rest) := fun pre ex => (partEq_iff ..).symm.trans eq_comm
  rcases hp : partEq (c :: d :: rest) with ⟨pre, ex⟩
  have h1 : TuplesAre P (c :: d :: rest) r ↔
      let long (q : PStr × Act U) : Tup U := ⟨some q.2, q.1, ex.map fun _ => [61], ex⟩
      if d ∈ P.chars then r = if P.abbrev_ then (P.optMap.filter fun q => pre.isPrefixOf q.1).map long else []
      else r = (P.optMap.filter fun q => decide (q.1 = [c, d]) || P.abbrev_ && pre.isPrefixOf q.1).map fun q => if q.1 = [c, d] then ⟨some q.2, q.1, some [], some rest⟩ else long q := by
    unfold TuplesAre
    constructor
    · intro H; exact H c d rest pre ex rfl ((e ..).2 hp.symm)
    · intro H c' d' rest' pre' ex' h1 h2
      cases h1
      rw [e, hp] at h2; cases h2; exact H
  rw [h1]
  unfold optionTuples
  rw [hp]
  have hc' : ¬ c ∉ P.chars := not_not_intro hc
  dsimp only
  rw [if_neg hc']
  by_cases hd : d ∈ P.chars
  · rw [if_pos hd, if_pos hd, Except.ok.injEq]
    have : (P.optMap.filterMap fun (o, a) => if pre.isPrefixOf o then some (⟨some a, o, ex.map fun _ => [61], ex⟩ : Tup U) else none) =
        (P.optMap.filter fun q => pre.isPrefixOf q.1).map fun q => ⟨some q.2, q.1, ex.map fun _ => [61], ex⟩ := filterMap_split _ _ _ (fun _ => rfl) _
    rw [this]; exact eq_comm
  · rw [if_neg hd, if_neg hd, Except.ok.injEq]
    have : (P.optMap.filterMap fun (o, a) =>
          if o = (c :: d :: rest).take 2 then some (⟨some a, o, some [], some ((c :: d :: rest).drop 2)⟩ : Tup U)
          else if P.abbrev_ ∧ pre.isPrefixOf o then some ⟨some a, o, ex.map fun _ => [61], ex⟩ else none) =
        (P.optMap.filter fun q => decide (q.1 = [c, d]) || P.abbrev_ && pre.isPrefixOf q.1).map fun q => if q.1 = [c, d] then ⟨some q.2, q.1, some [], some rest⟩ else ⟨some q.2, q.1, ex.map fun _ => [61], ex⟩ := by
      apply filterMap_split
      rintro ⟨o, a⟩
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      by_cases g : o = [c, d]
      · simp [g]
      · simp [g]
    rw [this]; exact eq_comm

/-- What `_get_option_tuples` raises for every other text; `_parse_optional` never asks for one. -/
theorem tuples_other (s : PStr) : (s = [] → optionTuples P s = .error (.py "IndexError" (cs "string index out of range"))) ∧
    (∀ c rest, s = c :: rest → c ∉ P.chars → optionTuples P s = .error (.arg none (cs "unexpected option string: " ++ s))) ∧
    ∀ c, s = [c] → c ∈ P.chars → optionTuples P s = .error (.py "IndexError" (cs "string index out of range")) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rfl
  · rintro c rest rfl h; unfold optionTuples; dsimp only; rw [if_pos h]
  · rintro c rfl h; unfold optionTuples; dsimp only; rw [if_neg (not_not_intro h)]

/-- `_parse_optional(s)`. A positional, that is None: the empty text; one that does not begin with a prefix character; one character that is no option; a text that is no option in any way and is a negative number, in a
parser with no option like one, or has a space in it. An option: exactly an option string; an option string, `=` and its argument; the interpretations of `_get_option_tuples` if there are
any; and else an unknown one. The first of these cases that holds counts. -/
def OptionalIs (s : PStr) (r : Option (List (Tup U))) : Prop :=
  if ∀ c, s.head? = some c → c ∉ P.chars then r = none
  else match P.optMap.lookup s with
    | some a => r = some [⟨some a, s, none, none⟩]
    | none =>
      if s.length = 1 then r = none
      else ∀ pre ex, CutAt s pre ex →
        match (ex.bind fun e => (P.optMap.lookup pre).map fun a => (⟨some a, pre, some [61], some e⟩ : Tup U)) with
        | some t => r = some [t]
        | none => ∀ ts, TuplesAre P s ts →
          if ts ≠ [] then r = some ts
          else if negNumber W s ∧ P.neg = false ∨ 32 ∈ s then r = none
          else r = some [⟨none, s, none, none⟩]
theorem optional_iff (s : PStr) (r : Option (List (Tup U))) : OptionalIs W P s r ↔ parseOptional W P s = .ok r := by
  unfold OptionalIs parseOptional
  cases s with
  | nil => simp [eq_comm]
  | cons c rest =>
    dsimp only
    by_cases hc : c ∈ P.chars
    · have hc' : ¬ c ∉ P.chars := not_not_intro hc
      have ha : ¬ ∀ x, (c :: rest).head? = some x → x ∉ P.chars := fun h => h c rfl hc
      rw [if_neg hc', if_neg ha]
      cases P.optMap.lookup (c :: rest) with
      | some a => dsimp only; rw [Except.ok.injEq]; exact eq_comm
      | none =>
        dsimp only
        cases rest with
        | nil => show (r = none ↔ (Except.ok none : Except (Exc U) (Option (List (Tup U)))) = .ok r); rw [Except.ok.injEq]; exact eq_comm
        | cons d rest =>
          have e1 : ¬ (c :: d :: rest).length = 1 := by simp
          have e2 : ¬ d :: rest = [] := by simp
          rw [if_neg e1, if_neg e2]
          rcases hp : partEq (c :: d :: rest) with ⟨pre, ex⟩
          have hcut := (partEq_iff ..).1 hp
          have only : ∀ Q : PStr → Option PStr → Prop, (∀ pre ex, CutAt (c :: d :: rest) pre ex → Q pre ex) ↔ Q pre ex := by
            intro Q
            refine ⟨fun H => H _ _ hcut, fun H pre' ex' h => ?_⟩
            rw [← partEq_iff, hp] at h; cases h; exact H
          rw [only]
          dsimp only
          obtain ⟨ts, hts⟩ : ∃ ts, optionTuples P (c :: d :: rest) = .ok ts := by
            unfold optionTuples; rw [hp]; dsimp only; rw [if_neg hc']; split <;> exact ⟨_, rfl⟩
          have only2 : ∀ Q : List (Tup U) → Prop, (∀ ts, TuplesAre P (c :: d :: rest) ts → Q ts) ↔ Q ts := by
            intro Q
            have hi := fun r => tuples_iff P (c :: d :: rest) r ⟨c, d, rest, rfl, hc⟩
            refine ⟨fun H => H _ ((hi _).2 hts), fun H ts' h => ?_⟩
            rw [hi, hts] at h; cases h; exact H
          have tail : (∀ ts, TuplesAre P (c :: d :: rest) ts → if ts ≠ [] then r = some ts else if negNumber W (c :: d :: rest) ∧ P.neg = false ∨ 32 ∈ c :: d :: rest then r = none
              else r = some [⟨none, c :: d :: rest, none, none⟩]) ↔ (match optionTuples P (c :: d :: rest) with
              | .error e => .error e
              | .ok (t :: ts) => .ok (some (t :: ts))
              | .ok [] => if negNumber W (c :: d :: rest) ∧ P.neg = false then .ok none else if 32 ∈ c :: d :: rest then .ok none else .ok (some [⟨none, c :: d :: rest, none, none⟩])) =
              (.ok r : Except (Exc U) (Option (List (Tup U)))) := by
            rw [only2, hts]
            cases ts with
            | cons t ts => simp [eq_comm]
            | nil =>
              simp only [ne_eq, not_true_eq_false, ite_false]
              by_cases h1 : negNumber W (c :: d :: rest) ∧ P.neg = false
              · have h3 : negNumber W (c :: d :: rest) ∧ P.neg = false ∨ 32 ∈ c :: d :: rest := .inl h1
                rw [if_pos h3, if_pos h1, Except.ok.injEq]; exact eq_comm
              · by_cases h2 : 32 ∈ c :: d :: rest
                · have h3 : negNumber W (c :: d :: rest) ∧ P.neg = false ∨ 32 ∈ c :: d :: rest := .inr h2
                  rw [if_pos h3, if_neg h1, if_pos h2, Except.ok.injEq]; exact eq_comm
                · have h3 : ¬ (negNumber W (c :: d :: rest) ∧ P.neg = false ∨ 32 ∈ c :: d :: rest) := fun h => h.elim h1 h2
                  rw [if_neg h3, if_neg h1, if_neg h2, Except.ok.injEq]; exact eq_comm
          cases ex with
          | none => dsimp only [Option.bind_none]; exact tail
          | some e => cases P.optMap.lookup pre with
            | none => dsimp only [Option.bind_some, Option.map_none]; exact tail
            | some a => dsimp only [Option.bind_some, Option.map_some]; rw [Except.ok.injEq]; exact eq_comm
    · have ha : ∀ x, (c :: rest).head? = some x → x ∉ P.chars := fun x h => by cases h; exact hc
      rw [if_pos ha, if_pos hc, Except.ok.injEq]; exact eq_comm

/-! ### Laws -/

/-- After the first `--` every argument is a plain one, whatever it is, a second `--` too; what is before it does not depend on what is after it. -/
def DashesLaw : Prop := ∀ (ω U : Type) (W : World ω U) (P : Parser U) (l m : List PStr), [45, 45] ∉ l →
  classify W P (l ++ [45, 45] :: m) = (classify W P l).map fun ts => ts ++ ⟨[45, 45], .D, []⟩ :: m.map fun s => ⟨s, .A, []⟩
theorem dashesLaw : DashesLaw := by
  intro ω U W P l m
  induction l with
  | nil => intro _; simp [classify, Except.map]
  | cons s l ih =>
    intro h
    simp only [List.mem_cons, not_or] at h
    have h1 : ¬ s = [45, 45] := fun e => h.1 e.symm
    rw [List.cons_append]
    unfold classify
    rw [if_neg h1, if_neg h1, ih h.2]
    cases parseOptional W P s with
    | error e => rfl
    | ok r => cases classify W P l <;> rfl
theorem lookup_mid {A : Type} (o : PStr) (a : A) : ∀ (l m : List (PStr × A)), (∀ q ∈ l, q.1 ≠ o) → (l ++ (o, a) :: m).lookup o = some a
  | [], m, _ => by simp
  | (k, v) :: l, m, h => by
    have h1 : (o == k) = false := by simpa using fun e : o = k => h (k, v) (by simp) e.symm
    rw [List.cons_append, List.lookup_cons, h1]
    exact lookup_mid o a l m fun q hq => h q (by simp [hq])
theorem lookup_absent {A : Type} (o : PStr) : ∀ (l : List (PStr × A)), (∀ q ∈ l, q.1 ≠ o) → l.lookup o = none
  | [], _ => rfl
  | (k, v) :: l, h => by
    have h1 : (o == k) = false := by simpa using fun e : o = k => h (k, v) (by simp) e.symm
    rw [List.lookup_cons, h1]
    exact lookup_absent o l fun q hq => h q (by simp [hq])
theorem isPrefixOf_self : ∀ l : PStr, l.isPrefixOf l = true
  | [] => rfl
  | _ :: l => by simp [List.isPrefixOf]
/-- What an option string is read as, alone and with `=x`. -/
def readAs (a : Act U) (o : PStr) (x : Option PStr) : Tup U := ⟨some a, o, x.map fun _ => [61], x⟩
def written (o : PStr) : Option PStr → PStr
  | none => o
  | some x => o ++ 61 :: x
/-- A long option `o` and an abbreviation `pre` of it are read alike, alone and with `=x`: as the action of `o`, with the option string `o`. `pre` begins with two prefix characters, has no `=` in it, and `o` is the
only option string that begins with it. No option string has a `=`. -/
def AbbrevLaw : Prop := ∀ (ω U : Type) (W : World ω U) (P : Parser U) (c d : Nat) (rest o : PStr) (a : Act U) (x : Option PStr),
  let pre := c :: d :: rest
  P.abbrev_ = true → c ∈ P.chars → d ∈ P.chars → 61 ∉ pre → (∃ l m, P.optMap = l ++ (o, a) :: m ∧ ∀ q ∈ l ++ m, ¬ pre.isPrefixOf q.1) → pre.isPrefixOf o → (∀ q ∈ P.optMap, 61 ∉ q.1) →
  parseOptional W P (written pre x) = .ok (some [readAs a o x]) ∧ parseOptional W P (written o x) = .ok (some [readAs a o x])
theorem written_cut (o : PStr) (x : Option PStr) (h : 61 ∉ o) : partEq (written o x) = (o, x) := by
  rw [partEq_iff]; cases x <;> exact ⟨h, rfl⟩
/-- The exact option string, alone and with `=x`. -/
theorem read_exact (W : World ω U) (P : Parser U) (o : PStr) (a : Act U) (x : Option PStr) (h : P.optMap.lookup o = some a) (hc : ∃ c ∈ P.chars, o.head? = some c)
    (h1 : 61 ∉ o) (h2 : ∀ q ∈ P.optMap, 61 ∉ q.1) : parseOptional W P (written o x) = .ok (some [readAs a o x]) := by
  obtain ⟨c, hc, hh⟩ := hc
  cases o with
  | nil => cases hh
  | cons c' o =>
    cases hh
    have hc' : ¬ c ∉ P.chars := not_not_intro hc
    cases x with
    | none => unfold written parseOptional; dsimp only; rw [if_neg hc', h]; rfl
    | some x =>
      have hp := written_cut (c :: o) (some x) h1
      have hl : P.optMap.lookup (written (c :: o) (some x)) = none := lookup_absent _ _ fun q hq e => h2 q hq (by rw [e]; simp [written])
      change partEq (c :: (o ++ 61 :: x)) = _ at hp
      change P.optMap.lookup (c :: (o ++ 61 :: x)) = _ at hl
      change parseOptional W P (c :: (o ++ 61 :: x)) = _
      unfold parseOptional; dsimp only
      rw [if_neg hc', hl]; dsimp only
      rw [if_neg (by simp), hp]; dsimp only; rw [h]; rfl
theorem abbrevLaw : AbbrevLaw := by
  intro ω U W P c d rest o a x
  dsimp only
  intro hab hc hd h1 ⟨l, m, hm, hu⟩ hpre h2
  have hc' : ¬ c ∉ P.chars := not_not_intro hc
  have hne : ∀ q ∈ l ++ m, q.1 ≠ o := fun q hq e => hu q hq (by rw [e]; exact hpre)
  have hlo : P.optMap.lookup o = some a := by rw [hm]; exact lookup_mid o a l m fun q hq => hne q (by simp [hq])
  have ho : 61 ∉ o := h2 (o, a) (by rw [hm]; simp)
  have hex : ∃ c ∈ P.chars, o.head? = some c := by
    cases o with
    | nil => simp [List.isPrefixOf] at hpre
    | cons c' o => simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at hpre; exact ⟨c', hpre.1 ▸ hc, rfl⟩
  refine ⟨?_, read_exact W P o a x hlo hex ho h2⟩
  by_cases e : c :: d :: rest = o
  · rw [e]; exact read_exact W P o a x hlo hex ho h2
  have hno : P.optMap.lookup (c :: d :: rest) = none := by
    apply lookup_absent; intro q hq g
    rw [hm] at hq
    simp only [List.mem_append, List.mem_cons] at hq
    rcases hq with hq | rfl | hq
    · exact hu q (by simp [hq]) (by rw [g]; exact isPrefixOf_self _)
    · exact e g.symm
    · exact hu q (by simp [hq]) (by rw [g]; exact isPrefixOf_self _)
  have hp := written_cut (c :: d :: rest) x h1
  have hl : P.optMap.lookup (written (c :: d :: rest) x) = none := by
    cases x with
    | none => exact hno
    | some x => exact lookup_absent _ _ fun q hq e => h2 q hq (by rw [e]; simp [written])
  have ht : optionTuples P (written (c :: d :: rest) x) = .ok [readAs a o x] := by
    have hf : (P.optMap.filterMap fun (o, a) => if (c :: d :: rest).isPrefixOf o then some (⟨some a, o, x.map fun _ => [61], x⟩ : Tup U) else none) = [readAs a o x] := by
      have hz : ∀ l : List (PStr × Act U), (∀ q ∈ l, ¬ (c :: d :: rest).isPrefixOf q.1) →
          (l.filterMap fun (o, a) => if (c :: d :: rest).isPrefixOf o then some (⟨some a, o, x.map fun _ => [61], x⟩ : Tup U) else none) = [] := by
        intro l h; rw [List.filterMap_eq_nil_iff]; intro q hq; exact if_neg (h q hq)
      rw [hm, List.filterMap_append, hz l fun q hq => hu q (by simp [hq]), List.nil_append, List.filterMap_cons]
      dsimp only
      rw [if_pos hpre, hz m fun q hq => hu q (by simp [hq])]; rfl
    unfold optionTuples
    rw [hp]
    cases x <;> (unfold written; dsimp only [List.cons_append]; rw [if_neg hc', if_pos hd, if_pos hab]; exact congrArg _ hf)
  have hw : ∃ r, written (c :: d :: rest) x = c :: d :: r := by cases x <;> exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := hw
  rw [hr] at hp hl ht ⊢
  unfold parseOptional; dsimp only
  rw [if_neg hc', hl]; dsimp only
  rw [if_neg (by simp), hp]; dsimp only
  rw [hno, ht]
  cases x <;> rfl
end
end PyLean.CoreLibs.ArgMod
