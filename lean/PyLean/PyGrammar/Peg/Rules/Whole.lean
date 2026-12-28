import PyLean.PyGrammar.Peg.Rules.SpecStr

/-! Whole-rule statements, for every kind of generated rule function
(`Tools/peg_generator/pegen/c_generator.py`): what the function returns and in which state it
leaves the parser, by the alternatives of the rule's text (`SAlt`, `Spec.lean`), and what happens
when parts are missing.

Each `XOf call ...` is a statement about an arbitrary function `call` (fuel, rule number, state);
the entries take `callRule`, and `WholeWrong.lean` shows for rule functions a person could write by
mistake (an optional part that is required, one alternative too many, another order, another
separator, a loop that stops after one round) that they do not satisfy it.

`Miss` and `AllMiss` say what a missing part is, item by item: an alternative is left at the first
item that is not there (a call that returns `NULL`, a lookahead that does not hold), an optional item
is never missing, and when all alternatives are left that way the rule returns `NULL` with the mark
where it was. -/

namespace PyLean.PyGrammar.Peg

open Lexer

/-- The items of an alternative stop at a part that is not there. `Miss f items p q`: from `p` the
items before it are read, the part itself is missing, and `q` is the state then. Constructors: the
part is missing (`call`, `ahead`, and `optErr`: an error while reading an optional part); the part is
there and a later one is missing (`callThen`, `optThen`, `aheadThen`, `cutThen`). -/
inductive Miss : Nat → List Item → PS → PS → Prop
  | call {f c rest p q} : runCall f c p = (.null, q) → Miss (f + 1) (.call c :: rest) p q
  | ahead {f b c rest p v q} : runCall f c p = (v, q) → nonNull v ≠ b →
      Miss (f + 1) (.look b c :: rest) p { q with mark := p.mark }
  | optErr {f c rest p v q} : runCall f c p = (v, q) → q.errorIndicator = true →
      Miss (f + 1) (.opt c :: rest) p q
  | callThen {f c rest p v q r} : runCall f c p = (v, q) → v ≠ .null → Miss f rest q r →
      Miss (f + 1) (.call c :: rest) p r
  | optThen {f c rest p v q r} : runCall f c p = (v, q) → q.errorIndicator = false → Miss f rest q r →
      Miss (f + 1) (.opt c :: rest) p r
  | aheadThen {f b c rest p v q r} : runCall f c p = (v, q) → nonNull v = b →
      Miss f rest { q with mark := p.mark } r → Miss (f + 1) (.look b c :: rest) p r
  | cutThen {f rest p r} : Miss f rest p r → Miss (f + 1) (.cut :: rest) p r

/-- Every alternative stops at a missing part, one after the other, each from the mark `m`; an
`invalid_` alternative is passed over in the first pass; an error or a cut ends the search. -/
inductive AllMiss : Nat → List SAlt → Nat → PS → PS → Prop
  | nil {f m p} : AllMiss (f + 1) [] m p p
  | skip {f x xs m p r} : x.inv = true → p.callInvalidRules = false → AllMiss f xs m p r →
      AllMiss (f + 1) (x :: xs) m p r
  | err {f x xs m p} : (x.inv = true → p.callInvalidRules = true) → p.errorIndicator = true → AllMiss (f + 1) (x :: xs) m p p
  | next {f x xs m p q r} : (x.inv = true → p.callInvalidRules = true) → p.errorIndicator = false →
      .cut ∉ x.items → Miss f x.items p q → AllMiss f xs m { q with mark := m } r →
      AllMiss (f + 1) (x :: xs) m p r
  | cut {f x xs m p q} : (x.inv = true → p.callInvalidRules = true) → p.errorIndicator = false →
      (runItems f x.items #[] false p).1.2 = true → Miss f x.items p q →
      AllMiss (f + 1) (x :: xs) m p { q with mark := m }

theorem nonNull_iff (v : Ast) : nonNull v = true ↔ v ≠ .null := by cases v <;> simp [nonNull]

theorem miss_items {f : Nat} {l : List Item} {p q : PS} (h : Miss f l p q) :
    ∀ env cut, ∃ c, runItems f l env cut p = ((none, c), q) ∧ (.cut ∉ l → c = cut) := by
  induction h with
  | call h => intro env cut; exact ⟨cut, by simp [runItems, h, nonNull], fun _ => rfl⟩
  | ahead h hv => intro env cut; exact ⟨cut, by simp [runItems, h, hv], fun _ => rfl⟩
  | optErr h he => intro env cut; exact ⟨cut, by simp [runItems, h, he], fun _ => rfl⟩
  | @callThen _ _ _ _ v _ _ h hv _ ih =>
    intro env cut
    obtain ⟨c, h1, h2⟩ := ih (env.push v) cut
    exact ⟨c, by simp only [runItems, h, (nonNull_iff _).2 hv, ↓reduceIte, h1],
      fun hc => h2 (fun hm => hc (List.mem_cons_of_mem _ hm))⟩
  | @optThen _ _ _ _ v _ _ h he _ ih =>
    intro env cut
    obtain ⟨c, h1, h2⟩ := ih (env.push v) cut
    exact ⟨c, by simp only [runItems, h, he, Bool.false_eq_true, ↓reduceIte, h1],
      fun hc => h2 (fun hm => hc (List.mem_cons_of_mem _ hm))⟩
  | aheadThen h hv _ ih =>
    intro env cut
    obtain ⟨c, h1, h2⟩ := ih env cut
    exact ⟨c, by simp only [runItems, h, hv, beq_self_eq_true, ↓reduceIte, h1],
      fun hc => h2 (fun hm => hc (List.mem_cons_of_mem _ hm))⟩
  | cutThen _ ih =>
    intro env cut
    obtain ⟨c, h1, _⟩ := ih (env.push (.int 1)) true
    exact ⟨c, by simp only [runItems, h1], fun hc => absurd List.mem_cons_self hc⟩

/-- All alternatives missing: no value, and the mark back. -/
theorem allMiss_alts {f : Nat} {xs : List SAlt} {m : Nat} {p r : PS} (h : AllMiss f xs m p r) :
    p.mark = m → ∀ st, r.mark = m ∧ (specAlts f xs m st p = (some .null, r) ∨
      specAlts f xs m st p = (none, r)) := by
  induction h with
  | nil => intro hm st; exact ⟨hm, .inl rfl⟩
  | skip h1 h2 _ ih =>
    intro hm st
    obtain ⟨a, b⟩ := ih hm st
    exact ⟨a, by simpa only [specAlts, h1, h2, Bool.not_false, Bool.and_self, ↓reduceIte] using b⟩
  | err h1 h =>
    intro hm st
    refine ⟨hm, .inr ?_⟩
    rename_i f x xs m p
    have hg : (x.inv && !p.callInvalidRules) = false := by
      cases hi : x.inv
      · rfl
      · simp [h1 hi]
    simp only [specAlts, hg, h, Bool.false_eq_true, ↓reduceIte]
  | next h1 h2 hc h3 _ ih =>
    intro hm st
    obtain ⟨a, b⟩ := ih rfl st
    refine ⟨a, ?_⟩
    rename_i f x xs m p q r _
    have hg : (x.inv && !p.callInvalidRules) = false := by
      cases hi : x.inv
      · rfl
      · simp [h1 hi]
    obtain ⟨c, e1, e2⟩ := miss_items h3 #[] false
    rw [e2 hc] at e1
    simpa only [specAlts, hg, h2, e1, Bool.false_eq_true, ↓reduceIte] using b
  | cut h1 h2 h4 h3 =>
    intro hm st
    refine ⟨rfl, .inr ?_⟩
    rename_i f x xs m p q
    have hg : (x.inv && !p.callInvalidRules) = false := by
      cases hi : x.inv
      · rfl
      · simp [h1 hi]
    obtain ⟨c, e1, _⟩ := miss_items h3 #[] false
    rw [e1] at h4
    simp only at h4
    subst h4
    simp only [specAlts, hg, h2, e1, Bool.false_eq_true, ↓reduceIte]

/-! ### Rule functions that are not loops -/

/-- The type of `callRule`: fuel, rule number, state. -/
abbrev CallT := Nat → Nat → PS → Ast × PS

/-- The start location `EXTRA` takes from the token under the mark. -/
def startOf (p q : PS) : Int × Int := ((q.tokenAt p.mark).lineno, (q.tokenAt p.mark).colOffset)

/-- A rule function without `EXTRA` and `(memo)`, from any state with no error, below `MAXSTACK`: the
result is that of the alternatives `xs` in order, from the state after `p->level++`; and when every
one of them stops at a missing part (`AllMiss`) it is `NULL` with the mark back. -/
def PlainOf (call : CallT) (id : Nat) (xs : List SAlt) : Prop :=
  ∀ (f : Nat) (p : PS), p.errorIndicator = false → p.level ≠ MAXSTACK →
    call (f + 2) id p = finish (specAlts f xs p.mark (0, 0) p.enter) ∧
    ∀ r, AllMiss f xs p.mark p.enter r → call (f + 2) id p = (.null, r.leave) ∧ r.leave.mark = p.mark

/-- A rule function with `EXTRA`: the token under the mark is read first (`Entered`), and its start is
the start of the node. -/
def ExtraOf (call : CallT) (id : Nat) (xs : List SAlt) : Prop :=
  ∀ (f : Nat) (p q : PS), Entered p q →
    call (f + 2) id p = finish (specAlts f xs p.mark (startOf p q) q) ∧
    ∀ r, AllMiss f xs p.mark q r → call (f + 2) id p = (.null, r.leave) ∧ r.leave.mark = p.mark

/-- A `(memo)` rule function: at a position with a memo entry for the rule, the stored value and end,
with nothing parsed; otherwise the result of the alternatives, which is stored; and with every
alternative missing, `NULL` (stored too, unless an error or a cut ended the search) with the mark
back. `extra`: whether the rule uses `EXTRA`. -/
def MemoOf (extra : Bool) (call : CallT) (id : Nat) (xs : List SAlt) : Prop :=
  ∀ (f : Nat) (p q : PS), Entered p q →
    (∀ v e, (q.memo.getD p.mark []).find? (fun m => m.1 == 1000 + id) = some (1000 + id, v, e) →
      call (f + 2) id p = (v, { q with mark := e }.leave)) ∧
    ((q.memo.getD p.mark []).find? (fun m => m.1 == 1000 + id) = none →
      let st := if extra then startOf p q else (0, 0)
      call (f + 2) id p = memoDone p.mark id (specAlts f xs p.mark st q) ∧
      ∀ r, AllMiss f xs p.mark q r →
        (call (f + 2) id p).1 = .null ∧ (call (f + 2) id p).2.mark = p.mark)

theorem finish_miss {f : Nat} {xs : List SAlt} {m : Nat} {p r : PS} (h : AllMiss f xs m p r)
    (hm : p.mark = m) (st : Int × Int) :
    finish (specAlts f xs m st p) = (.null, r.leave) ∧ r.leave.mark = m := by
  obtain ⟨a, b | b⟩ := allMiss_alts h hm st <;> exact ⟨by rw [b]; rfl, a⟩

theorem plainOf {id : Nat} {xs : List SAlt} (h : PlainSpec id xs) : PlainOf callRule id xs := by
  intro f p he hl
  refine ⟨h f p he hl, fun r hr => ?_⟩
  rw [h f p he hl]
  exact finish_miss hr rfl _

theorem extraOf {id : Nat} {xs : List SAlt} (h : ExtraSpec id xs) : ExtraOf callRule id xs := by
  intro f p q hq
  refine ⟨h f p q hq, fun r hr => ?_⟩
  rw [h f p q hq]
  exact finish_miss hr hq.facts.2.2.2.2.1 _

theorem memo_miss {f id : Nat} {xs : List SAlt} {m : Nat} {p r : PS} (h : AllMiss f xs m p r)
    (hm : p.mark = m) (st : Int × Int) :
    (memoDone m id (specAlts f xs m st p)).1 = .null ∧
      (memoDone m id (specAlts f xs m st p)).2.mark = m := by
  obtain ⟨a, b | b⟩ := allMiss_alts h hm st <;> rw [b] <;> exact ⟨rfl, a⟩

theorem memo_hit {f id : Nat} {p q : PS} {v : Ast} {e : Nat}
    (h1 : (ruleOf id).leftRec = false) (h2 : (ruleOf id).withoutInvalid = false)
    (h3 : (ruleOf id).memo = true) (h : Entered p q)
    (hf : (q.memo.getD p.mark []).find? (fun m => m.1 == 1000 + id) = some (1000 + id, v, e)) :
    callRule (f + 2) id p = (v, { q with mark := e }.leave) := by
  obtain ⟨-, -, -, -, hm, -, -⟩ := h.facts
  have he' : p.enter.errorIndicator = false := h.ei
  have hp : rulePrologue id (ruleOf id) p = (.inl v, { q with mark := e }) := by
    simp only [rulePrologue, addLevel_ok p h.level, he', h3, Bool.false_eq_true, ↓reduceIte,
      isMemoized, h.read, memoLookup, hm, hf]
  simp only [callRule, h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ruleBody, hp,
    retLevel_eq]

theorem memoOf {id : Nat} {xs : List SAlt} (h : MemoSpec id xs)
    (h1 : (ruleOf id).leftRec = false) (h2 : (ruleOf id).withoutInvalid = false)
    (h3 : (ruleOf id).memo = true) : MemoOf false callRule id xs := by
  intro f p q hq
  refine ⟨fun v e he => memo_hit h1 h2 h3 hq he, fun hn => ⟨h f p q hq hn, fun r hr => ?_⟩⟩
  rw [h f p q hq hn]
  exact memo_miss hr hq.facts.2.2.2.2.1 _

theorem memoExtraOf {id : Nat} {xs : List SAlt} (h : MemoExtraSpec id xs)
    (h1 : (ruleOf id).leftRec = false) (h2 : (ruleOf id).withoutInvalid = false)
    (h3 : (ruleOf id).memo = true) : MemoOf true callRule id xs := by
  intro f p q hq
  refine ⟨fun v e he => memo_hit h1 h2 h3 hq he, fun hn => ⟨h f p q hq hn, fun r hr => ?_⟩⟩
  rw [h f p q hq hn]
  exact memo_miss hr hq.facts.2.2.2.2.1 _

/-! ### Left-recursive rules -/

/-- The type of `growSeed` without its rule data: fuel, rule number, start mark, end of the seed,
seed, state. -/
abbrev GrowT := Nat → Nat → Nat → Nat → Ast → PS → Ast × PS

/-- A left-recursive rule: `raw` is its `name_raw`, `grow` the `while (1)` of `name_rule`.
(1) `raw`: the alternatives, with the node's start at the token under the mark, and `NULL` with the
mark back when all are missing. (2) At a position with a memo entry the stored value and end: this is
what the recursive call inside `raw` finds. (3) Otherwise the seed starts as `NULL` at the start mark.
(4) A round stores the seed, runs `raw` from the start mark, and: an error is `NULL`; no value, or one
that does not end further on, ends the loop with the last seed and its end; any other is the next
seed. -/
def LeftOf (call raw : CallT) (grow : GrowT) (id : Nat) (xs : List SAlt) : Prop :=
  (∀ (f : Nat) (p q : PS), Entered p q →
    raw (f + 1) id p = finish (specAlts f xs p.mark (startOf p q) q) ∧
    ∀ r, AllMiss f xs p.mark q r → raw (f + 1) id p = (.null, r.leave) ∧ r.leave.mark = p.mark) ∧
  (∀ (f : Nat) (p q : PS), Entered p q →
    (∀ v e, (q.memo.getD p.mark []).find? (fun m => m.1 == 1000 + id) = some (1000 + id, v, e) →
      call (f + 1) id p = (v, { q with mark := e }.leave)) ∧
    ((q.memo.getD p.mark []).find? (fun m => m.1 == 1000 + id) = none →
      call (f + 1) id p = grow f id p.mark p.mark .null q)) ∧
  (∀ (f mark resmark : Nat) (res : Ast) (p : PS),
    let b := raw f id { (updateMemo mark (1000 + id) res p).2 with mark := mark }
    grow (f + 1) id mark resmark res p =
      if b.2.errorIndicator then (.null, b.2.leave)
      else if nonNull b.1 = false ∨ b.2.mark ≤ resmark then (res, { b.2 with mark := resmark }.leave)
      else grow f id mark b.2.mark b.1 b.2)

/-- `name_raw` of a left-recursive rule. -/
def rawRule : CallT := fun f id => ruleBody f id (ruleOf id)
/-- The seed loop of `name_rule`. -/
def growRule : GrowT := fun f id => growSeed f id (ruleOf id)

theorem leftOf {id : Nat} {xs : List SAlt}
    (h1 : (ruleOf id).leftRec = true) (h2 : (ruleOf id).leader = true)
    (h3 : (ruleOf id).memo = false) (h4 : (ruleOf id).kind = .normal) (h5 : (ruleOf id).extra = true)
    (ha : AltsAre (ruleOf id).alts xs) : LeftOf callRule rawRule growRule id xs := by
  refine ⟨fun f p q h => ?_, fun f p q h => ⟨fun v e he => ?_, fun hn => callRule_leader h1 h2 h hn⟩,
    fun f mark resmark res p => ?_⟩
  · have he' : p.enter.errorIndicator = false := h.ei
    have hp : rulePrologue id (ruleOf id) p = (.inr (p.mark, startOf p q), q) := by
      simp only [rulePrologue, addLevel_ok p h.level, he', h3, Bool.false_eq_true, ↓reduceIte,
        ruleStart, h5, startLocation, h.read, Bool.not_true]
      rfl
    have e : rawRule (f + 1) id p = finish (specAlts f xs p.mark (startOf p q) q) := by
      have hg : (RuleKind.normal == RuleKind.gather) = false := rfl
      simp only [rawRule, ruleBody, hp, h4, retLevel_eq, hg, h3, Bool.false_eq_true, ↓reduceIte,
        runAlts_spec f _ _ ha, finish]
      split <;> simp_all
    refine ⟨e, fun r hr => ?_⟩
    rw [e]
    exact finish_miss hr h.facts.2.2.2.2.1 _
  · obtain ⟨-, -, -, -, hm, -, -⟩ := h.facts
    have hiso : isMemoized (1000 + id) p.enter = (some v, { q with mark := e }) := by
      simp only [isMemoized, h.read, ↓reduceIte, memoLookup, hm, he]
    simp only [callRule, h1, h2, Bool.and_self, ↓reduceIte, addLevel_ok p h.level, hiso, retLevel_eq]
  · intro b
    have hb : ruleBody f id (ruleOf id) { (updateMemo mark (1000 + id) res p).2 with mark := mark } = b := rfl
    simp only [growRule, growSeed, hb, retLevel_eq]
    cases nonNull b.1 <;> simp

/-! ### Loops and gathers -/

/-- The rounds of a loop over `items`: each reads all the items and gives the value its action
takes, `val` of what they bound; the first that stops at a missing part ends them, with the mark
where that round began. `Rounds f items val p vs q`: from `p`, the values `vs` in order, and `q`. -/
inductive Rounds (items : List Item) (val : Array Ast → Ast) : Nat → PS → List Ast → PS → Prop
  | stop {f p q} : Miss f items p q → .cut ∉ items → Rounds items val (f + 1) p [] { q with mark := p.mark }
  | more {f p env q vs r} : runItems f items #[] false p = ((some env, false), q) →
      val env ≠ .null → q.errorIndicator = false → Rounds items val f q vs r →
      Rounds items val (f + 1) p (val env :: vs) r

/-- `_loop0_n` (`one = false`, `*`) and `_loop1_n` (`one = true`, `+`): the values of the rounds, in
order, as one sequence, the mark after the last complete round; with no round, `*` gives the empty
sequence and `+` gives `NULL`, the mark where it was. (`+` also gives `NULL` on an error.) -/
def LoopOf (one : Bool) (call : CallT) (id : Nat) (items : List Item) (val : Array Ast → Ast) : Prop :=
  ∀ (f : Nat) (p : PS), p.errorIndicator = false → p.level ≠ MAXSTACK →
    ∀ vs q, Rounds items val f p.enter vs q →
      call (f + 2) id p =
        if one = true ∧ (vs = [] ∨ q.errorIndicator = true) then (.null, q.leave) else (.seq vs, q.leave)

/-- `_gather_n`, `sep.item+`: `item`, then its loop `lp` over `sep item`: no first `item`, or no
answer from the loop, is `NULL` with the mark back; otherwise the first value followed by those of the
loop, where the loop ended. -/
def GatherOf (call : CallT) (id : Nat) (c : Call) (lp : Nat) : Prop :=
  ∀ (f : Nat) (p : PS), p.errorIndicator = false → p.level ≠ MAXSTACK →
    call (f + 6) id p = match runCall (f + 2) c p.enter with
      | (.null, s1) => (.null, { s1 with mark := p.mark }.leave)
      | (v, s1) => match call f lp s1 with
        | (.null, s2) => (.null, { s2 with mark := p.mark }.leave)
        | (r, s2) => (.seq (v :: seqOf r), s2.leave)

/-- The two forms of a loop's alternative: the default action over one item, and `{ v }` with `v`
one of the values. -/
def LoopAlt (a : Alt) (items : List Item) (val : Array Ast → Ast) : Prop :=
  a.items = items ∧ ((a.action = none ∧ a.nvars = 1 ∧ val = fun env => env.getD 0 .null) ∨
    ∃ i, a.action = some (.var i) ∧ val = fun env => env.getD i .null)

theorem rounds_loop {a : Alt} {items : List Item} {val : Array Ast → Ast} (ha : LoopAlt a items val) :
    ∀ {f : Nat} {p : PS} {vs : List Ast} {q : PS}, Rounds items val f p vs q →
    ∀ st acc, runLoop f a p.mark st acc p = ((vs.reverse ++ acc, q.mark, false, true), { q with mark := (runLoop f a p.mark st acc p).2.mark }) := by
  intro f p vs q h
  induction h with
  | stop h hc =>
    intro st acc
    obtain ⟨c, e1, e2⟩ := miss_items h #[] false
    rw [e2 hc] at e1
    simp only [runLoop, ha.1, e1, List.reverse_nil, List.nil_append]
  | more h hv he _ ih =>
    intro st acc
    rename_i f p env q vs r _
    have hr : altResult a false env st q = (some (val env), q) := by
      rcases ha.2 with ⟨h1, h2, h3⟩ | ⟨i, h1, h3⟩
      · rw [altResult_none1 h1 h2, h3]
      · rw [altResult_var h1, h3]
        unfold oVar pureRes
        subst h3
        have : nonNull (env.getD i .null) = true := (nonNull_iff _).2 hv
        dsimp only
        rw [if_neg (by rw [this, he]; simp)]
    have := ih st (val env :: acc)
    simp only [runLoop, ha.1, h, hr]
    rw [this]
    simp

theorem loopOf {id : Nat} {one : Bool} {a : Alt} {items : List Item} {val : Array Ast → Ast}
    (hl : ruleOf id = Rule.mk (ruleOf id).name (if one then .loop1 else .loop0) false false false false false [a])
    (ha : LoopAlt a items val) : LoopOf one callRule id items val := by
  intro f p he hlv vs q h
  have he' : p.enter.errorIndicator = false := he
  have hloop := rounds_loop ha h (0, 0) []
  have hp : rulePrologue id (ruleOf id) p = (.inr (p.mark, (0, 0)), p.enter) := by
    simp only [rulePrologue, addLevel_ok p hlv, he', show (ruleOf id).memo = false by rw [hl],
      Bool.false_eq_true, ↓reduceIte, ruleStart, show (ruleOf id).extra = false by rw [hl]]
    rfl
  have ha' : (ruleOf id).alts.headD default = a := by rw [hl]; rfl
  have e1 : callRule (f + 2) id p = ruleBody (f + 1) id (ruleOf id) p := by
    simp only [callRule, show (ruleOf id).leftRec = false by rw [hl],
      show (ruleOf id).withoutInvalid = false by rw [hl], Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hq : ∀ m, ({ ({ q with mark := m } : PS) with mark := q.mark } : PS) = q := fun _ => rfl
  rw [e1]
  have hloop' : runLoop f a p.mark (0, 0) [] p.enter = _ := hloop
  cases one with
  | false =>
    have hk : (ruleOf id).kind = .loop0 := by rw [hl]; rfl
    simp only [ruleBody, hp, hk, he', Bool.false_eq_true, ↓reduceIte, ha']
    rw [hloop']
    simp [loopFinish, hk, retLevel_eq]
  | true =>
    have hk : (ruleOf id).kind = .loop1 := by rw [hl]; rfl
    simp only [ruleBody, hp, hk, he', Bool.false_eq_true, ↓reduceIte, ha']
    rw [hloop']
    cases hv : vs with
    | nil => simp [loopFinish, hk, retLevel_eq]
    | cons v vs =>
      have hne : ((v :: vs).reverse ++ []).isEmpty = false := by simp
      cases hqe : q.errorIndicator <;>
        simp only [loopFinish, hk, retLevel_eq, hne, hqe] <;> simp [hqe] <;>
        (cases q; simp only at hqe; subst hqe; rfl)

theorem gatherOf {id lp : Nat} {c : Call}
    (hg : ruleOf id = Rule.mk (ruleOf id).name .gather false false false false false
      [Alt.mk [.call c, .call (.rule lp)] none 2 false false]) : GatherOf callRule id c lp := by
  intro f p he hlv
  have he' : p.enter.errorIndicator = false := he
  rw [show f + 6 = (f + 4) + 2 from rfl,
    callRule_gather (by rw [hg]) (by rw [hg]) (by rw [hg]) (by rw [hg]) (by rw [hg]) he hlv, hg]
  dsimp only
  rcases h1 : runCall (f + 2) c p.enter with ⟨v, s1⟩
  by_cases hv : v = .null
  · subst hv
    rw [alts_fail (by rfl) he' (by dsimp only; rw [items_call_null h1]), alts_nil]
    rfl
  · rcases h2 : callRule f lp s1 with ⟨r, s2⟩
    have h2' : runCall (f + 1) (.rule lp) s1 = (r, s2) := by rw [call_rule, h2]
    by_cases hr : r = .null
    · subst hr
      rw [alts_fail (by rfl) he' (by dsimp only; rw [items_call h1 hv, items_call_null h2']), alts_nil]
      cases v <;> first | contradiction | (dsimp only; rw [h2]; rfl)
    · rw [alts_ok (by rfl) he' (by dsimp only; rw [items_call h1 hv, items_call h2' hr, items_nil])]
      cases v <;> first | contradiction | (dsimp only; rw [h2]; cases r <;> first | contradiction | rfl)

/-! ### Actions not in `Spec.lean` -/

/-- The value `i` that the items bound, oldest first. -/
abbrev v (env : Array Ast) (i : Nat) : Ast := env.getD i .null

/-- `a->kind`: the operator an `augassign` recorded, otherwise the constructor. -/
def kindOf : Ast → Ast
  | .node .PAugOperator [k] _ => k
  | .node c _ _ => .node c [] none
  | _ => .null

/-- `CHECK_VERSION(type, v, "<m>", node)` with `EXTRA`: the node; below feature version `v`,
`error_indicator` and the `SyntaxError` `m`. -/
@[irreducible] def oVer (v : Int) (m : String) (node : Array Ast → Loc → PS → Ast × PS) :
    Array Ast → Int × Int → PS → Option Ast × PS := fun env st s =>
  let r := node env (locFrom st s) s
  if (r.2.featureVersion : Int) < v then
    (none, { (raiseError0 "SyntaxError" m { r.2 with errorIndicator := true }).2 with errorIndicator := true })
  else pureRes r.1 r.2

/-- `CHECK(expr_ty, _PyPegen_set_expr_context(p, a, Store))` inside a node: the target with its context
set, and `error_indicator` when that fails. -/
def withStore (a : Ast) (node : Ast → Ast) (s : PS) : Ast × PS :=
  let c := setExprContext (opNode .Store) 100000 a
  (node c, if nonNull c then s else { s with errorIndicator := true })

theorem altResult_ver {a : Alt} {env : Array Ast} {st : Int × Int} {s : PS} {ver : Int} {w m : String}
    {node : AE} {n : Array Ast → Loc → PS → Ast × PS}
    (h1 : a.action = some (.checkVersion (.int ver) (.str w) node)) (hx : a.extra = true)
    (hm : s!"{cpsStr (w.toList.map Char.toNat)} only supported in Python 3.{ver} and greater" = m)
    (h : ∀ (el ec : Int), evalA env ⟨st.1, st.2, el, ec⟩ node s = n env ⟨st.1, st.2, el, ec⟩ s)
    (hnn : ∀ l, (n env l s).1 ≠ .null) :
    altResult a false env st s = oVer ver m n env st s := by
  unfold oVer
  rw [altResult_extra h1 hx]
  dsimp only
  have hnode := h (lastNonWhitespaceToken s).endLineno (lastNonWhitespaceToken s).endColOffset
  have hn' := hnn ⟨st.1, st.2, (lastNonWhitespaceToken s).endLineno, (lastNonWhitespaceToken s).endColOffset⟩
  rcases hr : n env ⟨st.1, st.2, (lastNonWhitespaceToken s).endLineno, (lastNonWhitespaceToken s).endColOffset⟩ s
    with ⟨x, s1⟩
  rw [hr] at hnode hn'
  by_cases hv : (s1.featureVersion : Int) < ver
  · rw [show mkExtra st (lastNonWhitespaceToken s) = ⟨st.1, st.2, (lastNonWhitespaceToken s).endLineno,
      (lastNonWhitespaceToken s).endColOffset⟩ from rfl, evalA_cv_low' hnode hn' hv, hm]
    simp only [locFrom, hr, hv, ↓reduceIte]
    have he := (raises_raiseError0 "SyntaxError" m).2 { s1 with errorIndicator := true }
    generalize raiseError0 "SyntaxError" m { s1 with errorIndicator := true } = r at he
    obtain ⟨u, r⟩ := r
    simp only at he
    simp [nonNull, he]
  · rw [show mkExtra st (lastNonWhitespaceToken s) = ⟨st.1, st.2, (lastNonWhitespaceToken s).endLineno,
      (lastNonWhitespaceToken s).endColOffset⟩ from rfl, evalA_cv_ok' hnode hn' hv]
    simp only [locFrom, hr, hv, ↓reduceIte, pureRes]

theorem altResult_ctx {a : Alt} {env : Array Ast} {st : Int × Int} {s : PS}
    {act : AE} {n : Array Ast → Loc → PS → Ast × PS} (h1 : a.action = some act) (hx : a.extra = true)
    (h : ∀ (el ec : Int), evalA env ⟨st.1, st.2, el, ec⟩ act s = n env ⟨st.1, st.2, el, ec⟩ s) :
    altResult a false env st s = oStateX n env st s := altResult_sx h1 hx h

theorem evalA_kind_var (env : Array Ast) (ex : Extra) (i : Nat) (s : PS) :
    evalA env ex (.kind (.var i)) s = (kindOf (env.getD i .null), s) := by
  simp only [evalA, bind, StateT.bind, pure, StateT.pure]
  generalize env.getD i .null = a
  unfold kindOf
  split <;> first
    | rfl
    | (split <;> first | rfl | (simp_all; done) | (simp_all; rfl))

/-- `asdl_seq_LEN(a) == 1 ? asdl_seq_GET(a, 0) : b`. -/
theorem evalA_one (env : Array Ast) (ex : Extra) (b : AE) (s : PS) :
    evalA env ex (.ite (.eq (.call .asdl_seq_LEN [.var 0]) (.int 1))
      (.call .asdl_seq_GET [.var 0, .int 0]) b) s =
      if (seqOf (env.getD 0 .null)).length = 1 then ((seqOf (env.getD 0 .null)).getD 0 .null, s)
      else evalA env ex b s := by
  have h : evalA env ex (.eq (.call .asdl_seq_LEN [.var 0]) (.int 1)) s =
      (.int (if (Ast.int ((seqOf (env.getD 0 .null)).length : Int)) == .int 1 then 1 else 0), s) := rfl
  have e : (Ast.int ((seqOf (env.getD 0 .null)).length : Int) == .int 1) =
      decide ((seqOf (env.getD 0 .null)).length = 1) := by
    have h1 : ∀ a b : Int, (Ast.int a == .int b) = (a == b) := fun a b => by first | rfl | simp
    rw [h1, Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    omega
  rw [evalA_ite, h, e]
  by_cases hl : (seqOf (env.getD 0 .null)).length = 1 <;> simp only [hl, decide_true, decide_false] <;> rfl

/-- Evaluate an action with `?:` or a `CHECK` on both sides. -/
macro "act_ite" i:num : tactic => `(tactic| (
  rename_i env _ s _ _
  cases h : truth (env.getD $i .null) <;>
    simp only [evalA, evalA.evalList, bind, StateT.bind, pure, StateT.pure, callHelper, v, h,
      Bool.false_eq_true, ↓reduceIte] <;> rfl))
macro "act_eval" : tactic => `(tactic| first
    | (simp only [↓evalA_kind_var, evalA, evalA.evalList, bind, StateT.bind, pure, StateT.pure]; rfl)
    | act_ite 0 | act_ite 1 | act_ite 2 | act_ite 3 | act_ite 4 | act_ite 5
    | (rename_i env _ s _ _
       refine (evalA_one _ _ _ _).trans ?_
       by_cases h : (seqOf (env.getD 0 .null)).length = 1 <;> simp only [v, h, ↓reduceIte] <;> rfl)
    | (simp only [evalA, evalA.evalList, bind, StateT.bind, pure, StateT.pure, callHelper, withStore,
        List.getD_cons_zero, List.getD_cons_succ, v]
       generalize setExprContext _ 100000 _ = c
       cases c <;> rfl))

/-- `spec_alts`, and the actions of this file. -/
macro "whole_alts" : tactic => `(tactic| (
  spec_alts
  all_goals first
    | (intro _ _ _; exact altResult_x rfl rfl (fun _ _ => by act_eval))
    | (intro _ _ _; exact altResult_ver rfl rfl (by decide +kernel) (fun _ _ => by act_eval) (fun _ => by simp [mkAt, mkAst, withStore]))
    | (intro _ _ _; exact altResult_ctx rfl rfl (fun _ _ => by act_eval))
    | skip))

macro "whole_plain" : tactic => `(tactic| (
  refine plainOf ?_
  intro f p he hl
  rw [callRule_plain rfl rfl rfl rfl rfl he hl]
  refine congrArg finish (runAlts_spec f _ _ ?_ _ _ _)
  whole_alts))
macro "whole_extra" : tactic => `(tactic| (
  refine extraOf ?_
  intro f p q h
  rw [callRule_extra rfl rfl rfl rfl rfl h]
  refine congrArg finish (runAlts_spec f _ _ ?_ _ _ _)
  whole_alts))
macro "whole_memo" : tactic => `(tactic| (
  refine memoOf ?_ rfl rfl rfl
  intro f p q h hn
  rw [callRule_memo_plain rfl rfl rfl rfl rfl h hn]
  refine congrArg (memoDone p.mark _) (runAlts_spec f _ _ ?_ _ _ _)
  whole_alts))
macro "whole_memo_extra" : tactic => `(tactic| (
  refine memoExtraOf ?_ rfl rfl rfl
  intro f p q h hn
  rw [callRule_memo_extra rfl rfl rfl rfl rfl h hn]
  refine congrArg (memoDone p.mark _) (runAlts_spec f _ _ ?_ _ _ _)
  whole_alts))
macro "whole_left" : tactic => `(tactic| (
  refine leftOf rfl rfl rfl rfl rfl ?_
  whole_alts))
macro "whole_loop" : tactic => `(tactic| first
  | exact loopOf rfl ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | exact loopOf rfl ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩)

end PyLean.PyGrammar.Peg
