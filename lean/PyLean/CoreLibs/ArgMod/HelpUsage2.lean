import PyLean.CoreLibs.ArgMod.HelpUsage

/-! The usage of `HelpFormatter`, continued: the parts, the lines and the whole text. -/

namespace PyLean.CoreLibs.ArgMod.Help

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {U : Type}

/-! ### Parts -/

/-- The text of one action in the usage. A positional: its arguments, without the outer brackets in a group, where an empty text is an IndexError. An option that takes nothing: `format_usage()`; else its
first string and the arguments; and brackets around, unless it or its group is required or it is in a group with others. -/
def PartRow (f : ∀ {U : Type}, Env U → Fmt → Bool → Bool → Act U → R U PStr) : Prop := ∀ {U : Type} (E : Env U) F big req (a : Act U),
  (a.opts = [] → (∀ e, metaPos E F a = .error e → f E F big req a = .error e) ∧ ∀ d, metaPos E F a = .ok d →
    (∀ e, formatArgs E a d = .error e → f E F big req a = .error e) ∧ ∀ s, formatArgs E a d = .ok s →
      (big = false → f E F big req a = .ok (F.t.sumAction ++ s ++ F.t.reset)) ∧
      (big = true → (s = [] → f E F big req a = .error (.py "IndexError" (cs "string index out of range"))) ∧
        (∀ x, s = cs "[" ++ x ++ cs "]" → f E F big req a = .ok (F.t.sumAction ++ x ++ F.t.reset)) ∧
        (s ≠ [] → ¬ (s.head? = some 91 ∧ s.getLast? = some 93) → f E F big req a = .ok (F.t.sumAction ++ s ++ F.t.reset)))) ∧
  ∀ o l, a.opts = o :: l →
    let color := if 2 < o.length then F.t.sumLong else F.t.sumShort
    let fin (p : PStr) := (a.required = true ∨ req = true ∨ big = true → f E F big req a = .ok p) ∧ (a.required = false → req = false → big = false → f E F big req a = .ok (cs "[" ++ p ++ cs "]"))
    (a.nargs = .num 0 → fin (color ++ optUsage a ++ F.t.reset)) ∧
    (a.nargs ≠ .num 0 → (∀ e, metaOpt E F a = .error e → f E F big req a = .error e) ∧ ∀ d, metaOpt E F a = .ok d →
      (∀ e, formatArgs E a d = .error e → f E F big req a = .error e) ∧ ∀ s, formatArgs E a d = .ok s → fin (color ++ o ++ cs " " ++ F.t.sumLabel ++ s ++ F.t.reset))
theorem part_row : PartRow usagePart := by
  intro U E F big req a
  constructor
  · intro ho
    refine ⟨fun e h => by simp [usagePart, ho, h, bind, Except.bind], fun d h => ⟨fun e h1 => by simp [usagePart, ho, h, h1, bind, Except.bind], fun s h1 => ⟨fun h2 => by simp [usagePart, ho, h, h1, h2, bind, Except.bind], fun h2 => ⟨fun h3 => ?_, fun x h3 => ?_, fun h3 h4 => ?_⟩⟩⟩⟩
    · simp [usagePart, ho, h, h1, h2, h3, bind, Except.bind]; rfl
    · have e1 : s ≠ [] := by rw [h3]; simp [cs]
      have e2 : s.head? = some 91 := by rw [h3]; rfl
      have e3 : s.getLast? = some 93 := by rw [h3, List.getLast?_append]; rfl
      have e4 : (s.drop 1).dropLast = x := by
        rw [h3]; show (List.drop 1 ([91] ++ x ++ [93])).dropLast = x
        simp
      simp [usagePart, ho, h, h1, h2, e1, e2, e3, bind, Except.bind]
      simpa using e4
    · simp only [usagePart, ho, h, h1, h2, h3, h4, bind, Except.bind, if_true, if_false]
  · intro o l ho
    have hne : a.opts ≠ [] := by rw [ho]; simp
    dsimp only
    have hl : isLong o = decide (2 < o.length) := rfl
    refine ⟨fun h => ⟨fun h1 => ?_, fun h1 h2 h3 => ?_⟩, fun h => ⟨fun e h1 => by simp [usagePart, ho, noArgs, h, h1, bind, Except.bind], fun d h1 => ⟨fun e h2 => by simp [usagePart, ho, noArgs, h, h1, h2, bind, Except.bind], fun s h2 => ⟨fun h3 => ?_, fun h3 h4 h5 => ?_⟩⟩⟩⟩
    · simp only [usagePart, hne, if_false, noArgs, h, decide_true, if_true, bind, Except.bind, ho, List.headD_cons, hl, decide_eq_true_eq, List.cons_ne_nil]; rw [if_pos h1]
    · simp only [usagePart, hne, if_false, noArgs, h, decide_true, if_true, bind, Except.bind, ho, List.headD_cons, hl, decide_eq_true_eq, List.cons_ne_nil]; rw [if_neg (by simp [h1, h2, h3])]
    · simp only [usagePart, hne, if_false, noArgs, h, decide_false, Bool.false_eq_true, h1, h2, bind, Except.bind, ho, List.headD_cons, hl, decide_eq_true_eq, List.cons_ne_nil]; rw [if_pos h3]
    · simp only [usagePart, hne, if_false, noArgs, h, decide_false, Bool.false_eq_true, h1, h2, bind, Except.bind, ho, List.headD_cons, hl, decide_eq_true_eq, List.cons_ne_nil]; rw [if_neg (by simp [h3, h4, h5])]

/-- The brackets and bars of an entry with several actions: `(a | b | c)` if its group is required, else `[a | b | c]`; the parts stay apart, so that a line may end after a bar. -/
def GroupedRow (f : Bool → List PStr → List PStr) : Prop := ∀ r p m q,
  f r (p :: (m ++ [q])) = ((if r then cs "(" else cs "[") ++ p ++ cs " |") :: (m.map (· ++ cs " |") ++ [q ++ if r then cs ")" else cs "]"])
theorem grouped_row : GroupedRow grouped := by
  intro r p m q
  have h : ∀ x : PStr, (x :: (m ++ [q])).dropLast = x :: m := fun x => by rw [← List.cons_append]; exact List.dropLast_concat
  have h' : ∀ x : PStr, (x :: (m ++ [q])).getLast? = some q := fun x => by rw [← List.cons_append]; exact List.getLast?_concat
  simp only [grouped, h, h', Option.getD_some]
  cases r <;> simp

/-- `_get_actions_usage_parts`: the actions whose help is not `SUPPRESS`, in the entries of `OnceLaw`, first the options, then the positionals; the parts of an entry in turn, with the brackets of
the group if there are several. The two lists are the parts before and after `pos_start`. -/
def PartsRow (f : ∀ {U : Type}, Env U → Fmt → List (Act U) → List (Group U) → R U (List PStr × List PStr)) : Prop := ∀ {U : Type} (E : Env U) F acts groups,
  let b := bothEntries (acts.filter fun a => decide (a.help ≠ some SUPPRESS)) groups
  let one (e : Ent U) : R U (List PStr) := (e.2.mapM (usagePart E F (decide (1 < e.2.length)) (e.1.getD false))).map fun l => if 1 < e.2.length then grouped (e.1.getD false) l else l
  (∀ e, b.1.mapM one = .error e → f E F acts groups = .error e) ∧ ∀ l, b.1.mapM one = .ok l →
    (∀ e, b.2.mapM one = .error e → f E F acts groups = .error e) ∧ ∀ r, b.2.mapM one = .ok r → f E F acts groups = .ok (l.flatten, r.flatten)
theorem entParts_eq (E : Env U) (F : Fmt) : entParts E F = fun e : Ent U => (e.2.mapM (usagePart E F (decide (1 < e.2.length)) (e.1.getD false))).map fun l => if 1 < e.2.length then grouped (e.1.getD false) l else l := by
  funext e
  simp only [entParts, bind, Except.bind, Except.map, decide_eq_true_eq]
theorem parts_row : PartsRow usageParts := by
  intro U E F acts groups
  dsimp only
  rw [← entParts_eq]
  refine ⟨fun e h => ?_, fun l h => ⟨fun e h1 => ?_, fun r h1 => ?_⟩⟩ <;> simp only [bothEntries] at * <;> simp only [usageParts, *, bind, Except.bind]

/-! ### Lines -/

variable (E : Env U)
/-- The visible columns of a line without colours: those of its parts, and a space between them. -/
theorem line_length (indent : PStr) (l : List PStr) (hl : l ≠ []) (hc : ∀ p ∈ l, E.decolor p = p) : ((lineText indent l).length : Int) = indent.length - 1 + cost E l := by
  unfold lineText
  rw [List.length_append]
  have : ∀ l : List PStr, l ≠ [] → (∀ p ∈ l, E.decolor p = p) → ((join [32] l).length : Int) = cost E l - 1 := by
    intro l; induction l with
    | nil => intro h; exact absurd rfl h
    | cons p l ih =>
      intro _ hc
      cases l with
      | nil => simp [join, cost, hc p (by simp)]
      | cons q l =>
        have := ih (by simp) (fun x hx => hc x (by simp [hx]))
        simp only [join, List.length_append, List.length_singleton]
        have hs : cost E (p :: q :: l) = (p.length + 1) + cost E (q :: l) := by simp [cost, hc p (by simp)]
        rw [hs]; omega
  rw [Int.natCast_add, this l hl hc]; omega
/-- The wrapped usage. If the prefix and the program take at most three quarters of the width, the program and the options start on the line of the prefix, or the positionals if there are no
options, the other lines are indented past the program, and the positionals after options start a line. Else the program has the first line, the others are indented past the prefix, and options and
positionals share lines only if one line is enough. Every block is cut as `Wraps` says, which leaves one way. -/
def WrappedRow (f : ∀ {U : Type}, Env U → Fmt → Int → Int → List PStr → List PStr → List PStr) : Prop := ∀ {U : Type} (E : Env U) F (pre tw : Int) opts pos, 0 ≤ pre →
  let k : Int := (E.decolor F.prog).length
  let text (n : Int) (l : List (List PStr)) := l.map (lineText (spaces n))
  (4 * (pre + k) ≤ 3 * tw →
    let n := pre + k + 1
    (∀ a b, opts ≠ [] → Wraps E tw n pre (F.prog :: opts) a → Wraps E tw n n pos b → f E F pre tw opts pos = (a.take 1).map (join [32]) ++ text n (a.drop 1) ++ text n b) ∧
    (∀ a, opts = [] → pos ≠ [] → Wraps E tw n pre (F.prog :: pos) a → f E F pre tw opts pos = (a.take 1).map (join [32]) ++ text n (a.drop 1)) ∧
    (opts = [] → pos = [] → f E F pre tw opts pos = [F.prog])) ∧
  (3 * tw < 4 * (pre + k) → ∀ a, Wraps E tw pre pre (opts ++ pos) a →
    (a.length ≤ 1 → f E F pre tw opts pos = F.prog :: text pre a) ∧
    (1 < a.length → ∀ b c, Wraps E tw pre pre opts b → Wraps E tw pre pre pos c → f E F pre tw opts pos = F.prog :: (text pre b ++ text pre c)))
theorem linesOf_none (tw n : Int) (hn : 0 ≤ n) (parts : List PStr) (a : List (List PStr)) (h : Wraps E tw n n parts a) : linesOf E tw parts (spaces n) none = a.map (lineText (spaces n)) := by
  have hl : ((spaces n).length : Int) = n := by simp [spaces]; omega
  simp only [linesOf, Option.getD_none, hl]
  rw [wraps_unique E tw n a _ n parts h (lines_wrap E tw n n parts)]
theorem linesOf_some (tw n s : Int) (hn : 0 ≤ n) (parts : List PStr) (a : List (List PStr)) (h : Wraps E tw n s parts a) :
    linesOf E tw parts (spaces n) (some s) = (a.take 1).map (join [32]) ++ (a.drop 1).map (lineText (spaces n)) := by
  have hl : ((spaces n).length : Int) = n := by simp [spaces]; omega
  simp only [linesOf, Option.getD_some, hl]
  rw [wraps_unique E tw n a _ s parts h (lines_wrap E tw n s parts)]
theorem wrapped_row : WrappedRow wrapped := by
  intro U E F pre tw opts pos hp
  dsimp only
  have hk : (0 : Int) ≤ (E.decolor F.prog).length := Int.natCast_nonneg _
  refine ⟨fun h => ⟨fun a b h1 ha hb => ?_, fun a h1 h2 ha => ?_, fun h1 h2 => ?_⟩, fun h a ha => ⟨fun h1 => ?_, fun h1 b c hb hc => ?_⟩⟩
  · simp only [wrapped, h, if_true, h1, ne_eq, not_false_eq_true]
    rw [linesOf_some E tw _ pre (by omega) _ a ha, linesOf_none E tw _ (by omega) _ b hb]
  · simp only [wrapped, h, if_true, h1, h2, ne_eq, not_true, if_false, not_false_eq_true]
    rw [linesOf_some E tw _ pre (by omega) _ a ha]
  · simp only [wrapped, h, if_true, h1, h2, ne_eq, not_true, if_false]
  · have h' : ¬ 4 * (pre + ((E.decolor F.prog).length : Int)) ≤ 3 * tw := by omega
    simp only [wrapped, h', if_false]
    rw [linesOf_none E tw pre hp _ a ha, if_neg (by simp; omega)]
  · have h' : ¬ 4 * (pre + ((E.decolor F.prog).length : Int)) ≤ 3 * tw := by omega
    simp only [wrapped, h', if_false]
    rw [linesOf_none E tw pre hp _ a ha, if_pos (by simpa using h1), linesOf_none E tw pre hp _ b hb, linesOf_none E tw pre hp _ c hc]

/-- `_format_usage`. A usage text goes through `%` with the program. Without actions only the program. Else the program and the parts on one line, without the empty ones, if they fit with the prefix,
or the lines above; the program at the start is coloured afterwards. The prefix is `usage: ` if there is none, and an empty line ends it. -/
def UsageRow (f : ∀ {U : Type}, Env U → Fmt → Int → Option PStr → List (Act U) → List (Group U) → Option PStr → R U PStr) : Prop := ∀ {U : Type} (E : Env U) F ind usage acts groups pre,
  let p := pre.getD (cs "usage: ")
  let prog := F.t.prog ++ F.prog ++ F.t.reset
  let fin (u : PStr) : R U PStr := .ok (F.t.usage ++ p ++ F.t.reset ++ u ++ [10, 10])
  (∀ u, usage = some u → let r := E.mod u [(cs "prog", .str (prog ++ F.t.progExtra))]
    (∀ e, r = .error e → f E F ind usage acts groups pre = .error e) ∧ ∀ s, r = .ok s → f E F ind usage acts groups pre = fin (F.t.progExtra ++ s ++ F.t.reset)) ∧
  (usage = none → acts = [] → f E F ind usage acts groups pre = fin prog) ∧
  (usage = none → acts ≠ [] → (∀ e, usageParts E F acts groups = .error e → f E F ind usage acts groups pre = .error e) ∧ ∀ o q, usageParts E F acts groups = .ok (o, q) →
    let line := join [32] ((F.prog :: (o ++ q)).filter fun x => decide (x ≠ []))
    ((p.length : Int) + (E.decolor line).length ≤ F.width - ind → f E F ind usage acts groups pre = fin (prog ++ cut F.prog line)) ∧
    (F.width - ind < (p.length : Int) + (E.decolor line).length → f E F ind usage acts groups pre = fin (prog ++ cut F.prog (join [10] (wrapped E F p.length (F.width - ind) o q)))))
theorem usage_row : UsageRow formatUsage := by
  intro U E F ind usage acts groups pre
  dsimp only
  refine ⟨fun u hu => ⟨fun e h => ?_, fun s h => ?_⟩, fun hu h => ?_, fun hu ha => ⟨fun e h => ?_, fun o q h => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩⟩
  · subst hu; simp only [formatUsage, bind, Except.bind]; rw [h]
  · subst hu; simp only [formatUsage, bind, Except.bind]; rw [h]; rfl
  · subst hu; simp only [formatUsage, bind, Except.bind, h, if_true]; rfl
  · subst hu; simp only [formatUsage, bind, Except.bind, ha, if_false, h]
  · subst hu; simp only [formatUsage, bind, Except.bind, ha, if_false, h]; rw [if_neg (by omega)]; rfl
  · subst hu; simp only [formatUsage, bind, Except.bind, ha, if_false, h]; rw [if_pos (by omega)]; rfl
/-- No part is lost, doubled or moved by the wrapping, and a line with more than one part ends within the width: the lines of `wrapped` are lists of parts that give the program, the options and the
positionals, in this order. `start` is where the first line begins: after the prefix. -/
theorem usage_wraps (F : Fmt) (pre tw : Int) (opts pos : List PStr) (hp : 0 ≤ pre) : ∃ (first : List PStr) (rest : List (List PStr)) (n : Int),
    wrapped E F pre tw opts pos = join [32] first :: rest.map (lineText (spaces n)) ∧ first ++ rest.flatten = F.prog :: (opts ++ pos) ∧
    (first.length = 1 ∨ pre - 1 + cost E first ≤ tw) ∧ ∀ l ∈ rest, l ≠ [] ∧ (l.length = 1 ∨ n - 1 + cost E l ≤ tw) := by
  have hk : (0 : Int) ≤ (E.decolor F.prog).length := Int.natCast_nonneg _
  have flat : ∀ (n s : Int) (a : List (List PStr)) (parts : List PStr), Wraps E tw n s parts a → a.flatten = parts := by
    intro n s a; induction a generalizing s with
    | nil => intro parts h; rw [Wraps] at h; simp [h]
    | cons l r ih => intro parts h; obtain ⟨_, ⟨x, hx, hw⟩, _⟩ := h; rw [List.flatten_cons, ih n x hw, hx]
  have fits : ∀ (n : Int) (a : List (List PStr)) (parts : List PStr), Wraps E tw n n parts a → ∀ l ∈ a, l ≠ [] ∧ (l.length = 1 ∨ n - 1 + cost E l ≤ tw) := by
    intro n a; induction a with
    | nil => intro parts _ l hl; simp at hl
    | cons m r ih =>
      intro parts h l hl
      obtain ⟨h1, ⟨x, _, hw⟩, hf, _⟩ := h
      rcases List.mem_cons.1 hl with e | hl
      · subst e; exact ⟨h1, hf⟩
      · exact ih x hw l hl
  have lw := fun n s parts => lines_wrap E tw n s parts
  by_cases h : 4 * (pre + ((E.decolor F.prog).length : Int)) ≤ 3 * tw
  · have hr := (wrapped_row E F pre tw opts pos hp).1 h
    have two : ∀ q : List PStr, ∃ first rest, getLines E tw (pre + ((E.decolor F.prog).length : Int) + 1) (F.prog :: q) (pre - 1) [] = first :: rest := by
      intro q; have := lw (pre + ((E.decolor F.prog).length : Int) + 1) pre (F.prog :: q)
      cases hg : getLines E tw (pre + ((E.decolor F.prog).length : Int) + 1) (F.prog :: q) (pre - 1) [] with
      | nil => rw [hg, Wraps] at this; cases this
      | cons l r => exact ⟨l, r, rfl⟩
    by_cases h1 : opts = []
    · by_cases h2 : pos = []
      · exact ⟨[F.prog], [], 0, by rw [show wrapped E F pre tw opts pos = _ from hr.2.2 h1 h2]; simp [join], by simp [h1, h2], .inl rfl, by simp⟩
      · obtain ⟨l, r, hg⟩ := two pos
        have w := lw (pre + ((E.decolor F.prog).length : Int) + 1) pre (F.prog :: pos)
        have e := hr.2.1 _ h1 h2 w
        rw [hg] at e w
        have fl := flat _ _ _ _ w
        obtain ⟨_, ⟨x, _, hw⟩, hf, _⟩ := w
        exact ⟨l, r, _, by simpa using e, by simpa [h1] using fl, hf, fits _ _ x hw⟩
    · obtain ⟨l, r, hg⟩ := two opts
      have w := lw (pre + ((E.decolor F.prog).length : Int) + 1) pre (F.prog :: opts)
      obtain ⟨b2, w2⟩ : ∃ b, Wraps E tw (pre + ((E.decolor F.prog).length : Int) + 1) (pre + ((E.decolor F.prog).length : Int) + 1) pos b := ⟨_, lw _ _ pos⟩
      have e := hr.1 _ _ h1 w w2
      rw [hg] at e w
      have fl := flat _ _ _ _ w
      have fl2 := flat _ _ _ _ w2
      obtain ⟨_, ⟨x, _, hw⟩, hf, _⟩ := w
      refine ⟨l, r ++ b2, _, by simpa using e, ?_, hf, fun m hm => ?_⟩
      · rw [List.flatten_append, fl2, ← List.append_assoc, ← List.flatten_cons, fl]; simp
      · rcases List.mem_append.1 hm with hm | hm
        · exact fits _ _ x hw m hm
        · exact fits _ _ pos w2 m hm
  · have w := lw pre pre (opts ++ pos)
    have hr := (wrapped_row E F pre tw opts pos hp).2 (by omega) _ w
    by_cases h1 : 1 < (getLines E tw pre (opts ++ pos) (pre - 1) []).length
    · have w1 := lw pre pre opts
      have w2 := lw pre pre pos
      have e := hr.2 h1 _ _ w1 w2
      refine ⟨[F.prog], _ ++ _, pre, by rw [List.map_append]; exact e, by rw [List.flatten_append, flat _ _ _ _ w1, flat _ _ _ _ w2]; rfl, .inl rfl, fun m hm => ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact fits _ _ _ w1 m hm
      · exact fits _ _ _ w2 m hm
    · exact ⟨[F.prog], _, pre, hr.1 (by omega), by rw [flat _ _ _ _ w]; rfl, .inl rfl, fits _ _ _ w⟩
end

/-! ### Wrong functions -/

def EW : Env Nat := { E0 with decolor := id }
theorem part_wrong :
    ¬ PartRow (fun E F _ req a => usagePart E F false req a) ∧ ¬ PartRow (fun E F big req a => usagePart E F big req { a with required := false }) ∧ ¬ PartRow (fun E F big req a => usagePart E F big req { a with nargs := .num 0 }) ∧
    ¬ PartRow (fun E F big req a => usagePart E F big req { a with opts := a.opts.drop 1 }) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((((h E0 F0 true false { AT with opts := [], nargs := .opt }).1 rfl).2 _ rfl).2 _ rfl |>.2 rfl |>.2.1 (cs "M") (by decide +kernel)) (by decide +kernel)
  · exact absurd (((h E0 F0 false false { AT with required := true }).2 _ _ rfl).2 (by decide) |>.2 _ rfl |>.2 _ rfl |>.1 (.inl rfl)) (by decide +kernel)
  · exact absurd (((h E0 F0 false false { AT with required := true }).2 _ _ rfl).2 (by decide) |>.2 _ rfl |>.2 _ rfl |>.1 (.inl rfl)) (by decide +kernel)
  · exact absurd (((h E0 F0 false false { AT with required := true }).2 _ _ rfl).2 (by decide) |>.2 _ rfl |>.2 _ rfl |>.1 (.inl rfl)) (by decide +kernel)
theorem grouped_wrong : ¬ GroupedRow (fun _ => grouped false) ∧ ¬ GroupedRow (fun _ l => l) ∧ ¬ GroupedRow (fun r l => [join [32] (grouped r l)]) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd (h true [1] [] [2]) (by decide +kernel)
theorem parts_wrong :
    ¬ PartsRow (fun E F a g => usageParts E F (a.map fun x => { x with help := none }) g) ∧ ¬ PartsRow (fun E F a _ => usageParts E F a []) ∧ ¬ PartsRow (fun E F a g => (usageParts E F a g).map fun p => (p.2, p.1)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((h E0 F0 [{ AT with help := some SUPPRESS }] []).2 _ rfl |>.2 _ rfl) (by decide +kernel)
  · exact absurd ((h E0 F0 [AT, { AT with id := 1 }] [⟨true, [AT, { AT with id := 1 }]⟩]).2 _ rfl |>.2 _ rfl) (by decide +kernel)
  · exact absurd ((h E0 F0 [AT] []).2 _ rfl |>.2 _ rfl) (by decide +kernel)
theorem wrapped_wrong :
    ¬ WrappedRow (fun E F pre _ o q => wrapped E F pre 1000 o q) ∧ ¬ WrappedRow (fun E F pre tw o q => wrapped E F pre tw (o ++ q) []) ∧ ¬ WrappedRow (fun E F pre tw o q => wrapped E F (pre + 1) tw o q) := by
  have w := fun n s l => lines_wrap EW 8 n s l
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (((h EW F0 1 8 [[1, 1, 1], [2, 2, 2]] [] (by decide)).1 (by decide +kernel)).1 _ _ (by decide) (w _ _ _) (w _ _ _)) (by decide +kernel)
  · exact absurd (((h EW F0 1 8 [[1]] [[2]] (by decide)).1 (by decide +kernel)).1 _ _ (by decide) (w _ _ _) (w _ _ _)) (by decide +kernel)
  · exact absurd (((h EW F0 1 8 [[1, 1, 1], [2, 2, 2]] [] (by decide)).1 (by decide +kernel)).1 _ _ (by decide) (w _ _ _) (w _ _ _)) (by decide +kernel)
theorem usage_wrong :
    ¬ UsageRow (fun E F i u a g _ => formatUsage E F i u a g none) ∧ ¬ UsageRow (fun E F _ u a g p => formatUsage E F 0 u a g p) ∧ ¬ UsageRow (fun E F i u a g p => formatUsage E { F with width := 1000 } i u a g p) ∧
    ¬ UsageRow (fun E F i u a g p => (formatUsage E F i u a g p).map fun s => s.dropLast) := by
  let F : Fmt := { prog := cs "p", width := 20 }
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((h EW F 0 none [] [] (some [])).2.1 rfl rfl) (by decide +kernel)
  · exact absurd (((h EW F 9 none [AT, { AT with id := 1 }] [] none).2.2 rfl (by simp)).2 _ _ rfl |>.2 (by decide +kernel)) (by decide +kernel)
  · exact absurd (((h EW F 9 none [AT, { AT with id := 1 }] [] none).2.2 rfl (by simp)).2 _ _ rfl |>.2 (by decide +kernel)) (by decide +kernel)
  · exact absurd ((h EW F 0 none [] [] none).2.1 rfl rfl) (by decide +kernel)
end PyLean.CoreLibs.ArgMod.Help
