import PyLean.TextLibs.Pdb.Chain
import PyLean.TextLibs.Bd.StepLaw

/-! The laws of Pdb/Chain.lean -/

set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset ddel strip)

/-! ### Convenience variables -/
def Dollar (t : Tok) : Prop := t.op = true ∧ t.text = cs "$"
/-- The token at the place j is a name that starts where the last '$' before it ends. x is the column at which this '$' starts, the column at which the name ends, and the name. -/
def NameAt (l : List Tok) (j : Nat) (x : Nat × Nat × T) : Prop := ∃ q D m t r, l = q ++ D :: (m ++ t :: r) ∧ j = q.length + 1 + m.length ∧
  Dollar D ∧ (∀ y ∈ m, ¬Dollar y) ∧ ¬Dollar t ∧ t.name = true ∧ t.start = D.stop ∧ x = (D.start.2, t.stop.2, t.text)
/-- v is what NameAt says of all places, in their order. -/
def Listed (l : List Tok) (v : List (Nat × Nat × T)) : Prop := ∃ u : List (Nat × (Nat × Nat × T)), v = u.map Prod.snd ∧ u.Pairwise (·.1 < ·.1) ∧ ∀ j x, (j, x) ∈ u ↔ NameAt l j x
/-- d is the last '$' of q. -/
def Pend (q : List Tok) : Option ((Nat × Nat) × (Nat × Nat)) → Prop
  | none => ∀ y ∈ q, ¬Dollar y
  | some (a, b) => ∃ q1 D m, q = q1 ++ D :: m ∧ Dollar D ∧ (∀ y ∈ m, ¬Dollar y) ∧ D.start = a ∧ D.stop = b
theorem last_unique {q1 q2 m1 m2 : List Tok} {D1 D2 : Tok} (e : q1 ++ D1 :: m1 = q2 ++ D2 :: m2) (h1 : Dollar D1) (h2 : Dollar D2) (n1 : ∀ y ∈ m1, ¬Dollar y) (n2 : ∀ y ∈ m2, ¬Dollar y) : D1 = D2 := by
  rcases List.append_eq_append_iff.1 e with ⟨a, _, e⟩ | ⟨a, _, e⟩
  · cases a with
    | nil => cases e; rfl
    | cons c a => cases e; exact absurd h2 (n1 _ (by simp))
  · cases a with
    | nil => cases e; rfl
    | cons c a => cases e; exact absurd h1 (n2 _ (by simp))
theorem nameAt_iff {q r : List Tok} {t : Tok} {d x} (P : Pend q d) : NameAt (q ++ t :: r) q.length x ↔ ∃ a b, d = some (a, b) ∧ ¬Dollar t ∧ t.start = b ∧ t.name = true ∧ x = (a.2, t.stop.2, t.text) := by
  constructor
  · rintro ⟨q1, D, m, t', r', e, hj, hD, hm, ht, hn, hs, hx⟩
    have e' : q ++ t :: r = (q1 ++ D :: m) ++ t' :: r' := by rw [e]; simp
    obtain ⟨e1, e2⟩ := List.append_inj e' (by simp [hj]; omega)
    cases e2
    cases d with
    | none => exact absurd hD (P D (by rw [e1]; simp))
    | some d =>
      obtain ⟨a, b⟩ := d
      obtain ⟨q2, D2, m2, e3, hD2, hm2, ha, hb⟩ := P
      have := last_unique (e1.symm.trans e3) hD hD2 hm hm2
      subst this
      exact ⟨a, b, rfl, ht, by rw [hs, hb], hn, by rw [hx, ha]⟩
  · rintro ⟨a, b, hd, ht, hs, hn, hx⟩
    subst hd
    obtain ⟨q2, D, m, e, hD, hm, ha, hb⟩ := P
    exact ⟨q2, D, m, t, r, by rw [e]; simp, by rw [e]; simp; omega, hD, hm, ht, hn, by rw [hs, hb], by rw [hx, ha]⟩
theorem nameAt_lt {l j x} (h : NameAt l j x) : j < l.length := by
  obtain ⟨q, D, m, t, r, e, hj, _⟩ := h
  rw [e, hj]; simp; omega
theorem listed_from : ∀ (r q : List Tok) d, Pend q d → ∃ u : List (Nat × (Nat × Nat × T)), dollars d r = u.map Prod.snd ∧ u.Pairwise (·.1 < ·.1) ∧ ∀ j x, (j, x) ∈ u ↔ q.length ≤ j ∧ NameAt (q ++ r) j x
  | [], q, d, _ => ⟨[], by cases d <;> rfl, .nil, fun j x => ⟨fun h => by simp at h, fun ⟨h, k⟩ => by have := nameAt_lt k; simp at this; omega⟩⟩
  | t :: r, q, d, P => by
    have eq : (q ++ [t]) ++ r = q ++ t :: r := by simp
    have here := fun x => nameAt_iff (r := r) (t := t) (x := x) P
    -- what is said of the later places, when this one is no name
    have on : ∀ d', Pend (q ++ [t]) d' → dollars d (t :: r) = dollars d' r → (∀ x, ¬NameAt (q ++ t :: r) q.length x) → ∃ u : List (Nat × (Nat × Nat × T)), dollars d (t :: r) = u.map Prod.snd ∧ u.Pairwise (·.1 < ·.1) ∧ ∀ j x, (j, x) ∈ u ↔ q.length ≤ j ∧ NameAt (q ++ t :: r) j x := by
      intro d' P' e no
      obtain ⟨u, h1, h2, h3⟩ := listed_from r (q ++ [t]) d' P'
      refine ⟨u, e.trans h1, h2, fun j x => ?_⟩
      rw [h3, eq, List.length_append, List.length_singleton]
      refine ⟨fun ⟨a, b⟩ => ⟨by omega, b⟩, fun ⟨a, b⟩ => ⟨?_, b⟩⟩
      rcases Nat.lt_or_ge q.length j with c | c
      · exact c
      · have : j = q.length := by omega
        subst this; exact absurd b (no x)
    by_cases h : Dollar t
    · refine on (some (t.start, t.stop)) ⟨q, t, [], rfl, h, by simp, rfl, rfl⟩ ?_ fun x k => ?_
      · conv => lhs; unfold dollars
        rw [if_pos (show t.op = true ∧ t.text = cs "$" from h)]
      · obtain ⟨_, _, _, k, _⟩ := (here x).1 k; exact k h
    · have keep : Pend (q ++ [t]) d := by
        cases d with
        | none => intro y hy; rcases List.mem_append.1 hy with hy | hy; exact P y hy; rw [List.mem_singleton.1 hy]; exact h
        | some d =>
          obtain ⟨q2, D, m, e, hD, hm, ha, hb⟩ := P
          exact ⟨q2, D, m ++ [t], by rw [e]; simp, hD, fun y hy => by rcases List.mem_append.1 hy with hy | hy; exact hm y hy; rw [List.mem_singleton.1 hy]; exact h, ha, hb⟩
      cases d with
      | none =>
        refine on none keep ?_ fun x k => ?_
        · conv => lhs; unfold dollars
          rw [if_neg (show ¬(t.op = true ∧ t.text = cs "$") from h)]
        · obtain ⟨_, _, k, _⟩ := (here x).1 k; cases k
      | some d =>
        obtain ⟨a, b⟩ := d
        by_cases k : t.start = b ∧ t.name = true
        · obtain ⟨u, h1, h2, h3⟩ := listed_from r (q ++ [t]) (some (a, b)) keep
          rw [List.length_append, List.length_singleton] at h3
          refine ⟨(q.length, (a.2, t.stop.2, t.text)) :: u, ?_, List.pairwise_cons.2 ⟨fun y hy => ((h3 y.1 y.2).1 hy).1, h2⟩, fun j x => ?_⟩
          · unfold dollars; rw [if_neg (show ¬(t.op = true ∧ t.text = cs "$") from h)]; simp only [if_pos k]; rw [h1]; rfl
          · rw [List.mem_cons, h3, eq]
            constructor
            · rintro (e | ⟨c, c'⟩)
              · cases e; exact ⟨Nat.le_refl _, (here _).2 ⟨a, b, rfl, h, k.1, k.2, rfl⟩⟩
              · exact ⟨by omega, c'⟩
            · rintro ⟨c, c'⟩
              rcases Nat.lt_or_ge q.length j with o | o
              · exact .inr ⟨o, c'⟩
              · have : j = q.length := by omega
                subst this
                obtain ⟨a', b', e, _, _, _, hx⟩ := (here x).1 c'
                cases e; exact .inl (by rw [hx])
        · refine on (some (a, b)) keep ?_ fun x k' => ?_
          · conv => lhs; unfold dollars
            rw [if_neg (show ¬(t.op = true ∧ t.text = cs "$") from h)]; simp only [if_neg k]
          · obtain ⟨_, _, e, _, k1, k2, _⟩ := (here x).1 k'; cases e; exact k ⟨k1, k2⟩
theorem listed_ok (l : List Tok) : Listed l (dollars none l) := by
  obtain ⟨u, h1, h2, h3⟩ := listed_from l [] none (fun _ h => by simp at h)
  exact ⟨u, h1, h2, fun j x => by rw [h3]; simp⟩
theorem sorted_ext {α : Type} : ∀ {a b : List (Nat × α)}, a.Pairwise (·.1 < ·.1) → b.Pairwise (·.1 < ·.1) → (∀ y, y ∈ a ↔ y ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => by have := (h y).2 (by simp); simp at this
  | x :: a, [], _, _, h => by have := (h x).1 (by simp); simp at this
  | x :: a, y :: b, h1, h2, h => by
    obtain ⟨k1, i1⟩ := List.pairwise_cons.1 h1; obtain ⟨k2, i2⟩ := List.pairwise_cons.1 h2
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 (by simp)) with e | m
      · exact e
      · rcases List.mem_cons.1 ((h y).2 (by simp)) with e | m'
        · exact e.symm
        · have := k1 y m'; have := k2 x m; omega
    subst e
    have key : ∀ z, z ∈ a ↔ z ∈ b := fun z => by
      constructor <;> intro m
      · rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem _ m)) with e | m'
        · subst e; exact absurd (k1 z m) (Nat.lt_irrefl _)
        · exact m'
      · rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem _ m)) with e | m'
        · subst e; exact absurd (k2 z m) (Nat.lt_irrefl _)
        · exact m'
    rw [sorted_ext i1 i2 key]
theorem listed_eq {l v} (h : Listed l v) : dollars none l = v := by
  obtain ⟨u, h1, h2, h3⟩ := listed_ok l; obtain ⟨u', k1, k2, k3⟩ := h
  rw [h1, k1, sorted_ext h2 k2 fun y => (h3 y.1 y.2).trans (k3 y.1 y.2).symm]
def entryFor (name : T) : T := cs "__pdb_convenience_variables[\"" ++ name ++ cs "\"]"
/-- `line[a:b]`: what is before the column b without what is before a, nothing when b is before a; columns behind the end are the end. -/
inductive Part (line : T) (a b : Nat) : T → Prop
  | text {u g v} : line = u ++ g ++ v → a ≤ b → u.length = min a line.length → (u ++ g).length = min b line.length → Part line a b g
  | none : b < a → Part line a b []
theorem part_iff {line : T} {a b : Nat} {g} : Part line a b g ↔ (line.take b).drop a = g := by
  constructor
  · intro h
    cases h with
    | none h => exact List.drop_of_length_le (by rw [List.length_take]; omega)
    | @text u _ v e h h1 h2 =>
      have e1 : line.take b = u ++ g := by
        by_cases k : b ≤ line.length
        · rw [show b = (u ++ g).length by omega]; conv => lhs; rw [e]
          exact List.take_left ..
        · rw [List.take_of_length_le (by omega)]
          have hv : v = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length e; simp at this h2; omega)
          rw [e, hv, List.append_nil]
      rw [e1]
      by_cases k : a ≤ line.length
      · rw [show a = u.length by omega, List.drop_left]
      · have : (u ++ g).length ≤ a := by omega
        rw [List.drop_of_length_le this]
        simp only [List.length_append] at h2
        exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  · intro h
    by_cases k : a ≤ b
    · refine .text (u := line.take a) (v := line.drop b) ?_ k (List.length_take ..) ?_ <;>
        have e : line.take a ++ g = line.take b := by
          have := List.take_append_drop a (line.take b)
          rwa [List.take_take, Nat.min_eq_left k, h] at this
      · rw [e, List.take_append_drop]
      · rw [e, List.length_take]
    · rw [List.drop_of_length_le (by rw [List.length_take]; omega)] at h
      subst h; exact .none (by omega)
/-- The result from the column n on, for the names that are left: up to the next '$' the line as it is, then the entry of the name; behind the last name the rest of the line. -/
inductive Filled (line : T) : Nat → List (Nat × Nat × T) → T → Prop
  | rest {n u g} : line = u ++ g → u.length = min n line.length → Filled line n [] g
  | name {n a b x l g out} : Part line n a g → Filled line b l out → Filled line n ((a, b, x) :: l) (g ++ entryFor x ++ out)
theorem filled_ok (line : T) : ∀ l n, Filled line n l (pieces line n l)
  | [], n => .rest (List.take_append_drop n line).symm (List.length_take ..)
  | (a, b, x) :: l, n => by
    have := Filled.name (x := x) (part_iff.2 rfl : Part line n a _) (filled_ok line l b)
    simpa only [pieces, entryFor, List.append_assoc] using this
theorem filled_eq {line n l out} (h : Filled line n l out) : pieces line n l = out := by
  induction h with
  | @rest n u g e h =>
    show line.drop n = g
    by_cases k : n ≤ line.length
    · rw [show n = u.length by omega]; conv => lhs; rw [e]
      exact List.drop_left ..
    · rw [List.drop_of_length_le (by omega)]
      have := congrArg List.length e; simp at this
      exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | @name n a b x l g out h _ ih => unfold pieces; rw [part_iff.1 h, ih]; simp only [entryFor, List.append_assoc]
/-- `_replace_convenience_variables`: from each '$' to the end of its name stands the entry of the dict instead; the rest of the line stays as it is. -/
def VarsLaw (p : Env → T → C T) : Prop := ∀ env line s,
  (36 ∉ line → p env line s = (.ok line, s)) ∧
  (36 ∈ line → (∀ l e, env.tokens line = (l, some e) → (e.cls = "TokenError" → p env line s = (.ok line, s)) ∧ (e.cls ≠ "TokenError" → p env line s = (.error e, s))) ∧
    ∀ l v out, env.tokens line = (l, none) → Listed l v → Filled line 0 v out → p env line s = (.ok out, s))
theorem vars_proven : VarsLaw convVars := fun env line s => by
  refine ⟨fun h => ?_, fun h => ⟨fun l e h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩, fun l v out h1 h2 h3 => ?_⟩⟩ <;> unfold convVars
  · rw [if_pos h]
  · rw [if_neg (by simpa using h), h1]; simp only [if_pos h2]
  · rw [if_neg (by simpa using h), h1]; simp only [if_neg h2]
  · rw [if_neg (by simpa using h), h1, ← filled_eq h3, ← listed_eq h2]; simp only
    cases dollars none l <;> rfl
theorem vars_only {p : Env → T → C T} (L : VarsLaw p) : p = convVars := by
  funext env line s
  have l := L env line s; have m := vars_proven env line s
  by_cases h : 36 ∈ line
  · rcases h1 : env.tokens line with ⟨a, _ | e⟩
    · rw [(l.2 h).2 a _ _ h1 (listed_ok _) (filled_ok ..), (m.2 h).2 a _ _ h1 (listed_ok _) (filled_ok ..)]
    · by_cases h2 : e.cls = "TokenError"
      · rw [((l.2 h).1 a e h1).1 h2, ((m.2 h).1 a e h1).1 h2]
      · rw [((l.2 h).1 a e h1).2 h2, ((m.2 h).1 a e h1).2 h2]
  · rw [l.1 h, m.1 h]
/-- The line is g0 m1 g1 m2 ..., where m1, m2 ... are the pieces from a '$' to the end of its name, at the columns that the tokens say: the result is g0, the entry of the first name, g1, and so on. -/
inductive Woven : Nat → List (Nat × Nat × T) → T → T → Prop
  | rest {n g} : Woven n [] g g
  | name {n g m r x l out} : Woven (n + g.length + m.length) l r out → Woven n ((n + g.length, n + g.length + m.length, x) :: l) (g ++ m ++ r) (g ++ entryFor x ++ out)
def VarsWoven (p : Env → T → C T) : Prop := ∀ env line s l v out, 36 ∈ line → env.tokens line = (l, none) → Listed l v → Woven 0 v line out → p env line s = (.ok out, s)
theorem woven_filled {n l r out} (h : Woven n l r out) : ∀ {u : T}, u.length = n → Filled (u ++ r) n l out := by
  induction h with
  | rest => intro u e; exact .rest rfl (by simp; omega)
  | @name n g m r x l out _ ih =>
    intro u e
    refine .name (.text (u := u) (v := m ++ r) (by simp) (by omega) (by simp; omega) (by simp; omega)) ?_
    have := ih (u := u ++ g ++ m) (by simp; omega)
    simpa only [List.append_assoc] using this
theorem vars_woven : VarsWoven convVars := fun env line s l v out h h1 h2 h3 => ((vars_proven env line s).2 h).2 l v out h1 h2 (by simpa using woven_filled h3 (u := []) rfl)

/-! ### precmd -/
/-- The parameters in a body, one number after the other; args begins with the name of the alias. What one number puts in is looked through for the next ones. -/
inductive Fills (args : List T) : List Nat → T → Except T T → Prop
  | done {line} : Fills args [] line (.ok line)
  | few {i r line} : (cutSub [37, 48 + i] line).isSome = true → args[i]? = none → Fills args (i :: r) line (.error (cs "Not enough arguments for alias '" ++ args.headD [] ++ cs "'"))
  | put {i r line a y} : (cutSub [37, 48 + i] line).isSome = true → args[i]? = some a → Fills args r (replace [37, 48 + i] a line) y → Fills args (i :: r) line y
  | many {i r line} : cutSub [37, 48 + i] line = none → cutSub (cs "%*") line = none → i < args.length → Fills args (i :: r) line (.error (cs "Too many arguments for alias '" ++ args.headD [] ++ cs "'"))
  | ends {i r line} : cutSub [37, 48 + i] line = none → cutSub (cs "%*") line = none → args.length ≤ i → Fills args (i :: r) line (.ok line)
  | pass {i r line y} : cutSub [37, 48 + i] line = none → (cutSub (cs "%*") line).isSome = true → Fills args r line y → Fills args (i :: r) line y
theorem fills_ok (args : List T) : ∀ l line, Fills args l line (fillIn args l line)
  | [], _ => .done
  | i :: r, line => by
    unfold fillIn
    cases h : cutSub [37, 48 + i] line with
    | some x =>
      simp only [Option.isSome_some, if_true]
      cases h1 : args[i]? with
      | none => exact .few (by rw [h]; rfl) h1
      | some a => exact .put (by rw [h]; rfl) h1 (fills_ok args r _)
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      cases h1 : cutSub (cs "%*") line with
      | some x => simp only [Option.isSome_some, Bool.true_eq_false, if_false]; exact .pass h (by rw [h1]; rfl) (fills_ok args r _)
      | none =>
        simp only [Option.isSome_none, if_true]
        by_cases h2 : i < args.length
        · rw [if_pos h2]; exact .many h h1 h2
        · rw [if_neg h2]; exact .ends h h1 (Nat.le_of_not_lt h2)
theorem fills_unique {args l line a} (h : Fills args l line a) : fillIn args l line = a := by
  induction h with
  | done => rfl
  | few h1 h2 => simp only [fillIn, h1, h2, if_true]
  | put h1 h2 _ ih => simp only [fillIn, h1, h2, if_true]; exact ih
  | many h1 h2 h3 => simp [fillIn, h1, h2, h3]
  | ends h1 h2 h3 => simp [fillIn, h1, h2, Nat.not_lt.2 h3]
  | pass h1 h2 _ ih => simp only [fillIn, h1, h2, Option.isSome_none, Bool.false_eq_true, Bool.true_eq_false, if_false]; exact ih
/-- What k aliases, one after the other, make of a line -/
inductive Expands (aliases : List (T × T)) : Nat → T → Expanded → Prop
  | empty {line} : words line = [] → Expands aliases 0 line .empty
  | line {line a r} : words line = a :: r → dget a aliases = none → Expands aliases 0 line (.line line a)
  | told {line a r body m} : words line = a :: r → dget a aliases = some body → Fills (a :: r) [1, 2, 3, 4, 5, 6, 7, 8, 9] body (.error m) → Expands aliases 1 line (.told m)
  | on {line a r body l k y} : words line = a :: r → dget a aliases = some body → Fills (a :: r) [1, 2, 3, 4, 5, 6, 7, 8, 9] body (.ok l) →
      Expands aliases k (replace (cs "%*") (spaced r) l) y → Expands aliases (k + 1) line y
theorem expands_get {aliases k line y} (h : Expands aliases k line y) : ∀ {n}, k ≤ n → expand aliases n line = some y := by
  induction h with
  | empty h => intro n _; unfold expand; rw [h]
  | line h h1 => intro n _; unfold expand; rw [h]; simp only [h1]
  | told h h1 h2 => intro n hn; cases n with
    | zero => omega
    | succ n => unfold expand; rw [h]; simp only [h1, fills_unique h2]
  | on h h1 h2 _ ih => intro n hn; cases n with
    | zero => omega
    | succ n => unfold expand; rw [h]; simp only [h1, fills_unique h2]; exact ih (Nat.le_of_succ_le_succ hn)
theorem get_expands {aliases} : ∀ {n line y}, expand aliases n line = some y → ∃ k, k ≤ n ∧ Expands aliases k line y := by
  intro n
  induction n with
  | zero =>
    intro line y h; unfold expand at h
    cases h1 : words line with
    | nil => rw [h1] at h; cases h; exact ⟨0, Nat.le_refl _, .empty h1⟩
    | cons a r => rw [h1] at h; simp only at h; cases h2 : dget a aliases with
      | none => rw [h2] at h; cases h; exact ⟨0, Nat.le_refl _, .line h1 h2⟩
      | some b => rw [h2] at h; cases h
  | succ n ih =>
    intro line y h; unfold expand at h
    cases h1 : words line with
    | nil => rw [h1] at h; cases h; exact ⟨0, Nat.zero_le _, .empty h1⟩
    | cons a r => rw [h1] at h; simp only at h; cases h2 : dget a aliases with
      | none => rw [h2] at h; cases h; exact ⟨0, Nat.zero_le _, .line h1 h2⟩
      | some b =>
        rw [h2] at h; simp only at h
        have F := fills_ok (a :: r) [1, 2, 3, 4, 5, 6, 7, 8, 9] b
        cases h3 : fillIn (a :: r) [1, 2, 3, 4, 5, 6, 7, 8, 9] b with
        | error m => rw [h3] at h F; cases h; exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), .told h1 h2 F⟩
        | ok l => rw [h3] at h F; obtain ⟨k, hk, H⟩ := ih h; exact ⟨k + 1, Nat.succ_le_succ hk, .on h1 h2 F H⟩
/-- `precmd`: a line of blanks stays. With no word behind an alias there is an IndexError; what is told ends in the line '!'. But for the command alias, what stands behind the first ';;' comes before the other lines that wait. n bounds the number of aliases one after the other: pdb goes on for ever where the model says modelFuel for all n. -/
def PrecmdLaw (p : Env → Nat → T → C T) : Prop := ∀ env n line s,
  (strip line = [] → p env n line s = (.ok line, s)) ∧
  (strip line ≠ [] →
    ((∀ k y, k ≤ n → ¬Expands s.aliases k line y) → p env n line s = (.error fuelOut, s)) ∧
    ∀ k, k ≤ n →
      (Expands s.aliases k line .empty → p env n line s = (.error (err "IndexError" (cs "list index out of range")), s)) ∧
      (∀ m, Expands s.aliases k line (.told m) → p env n line s = (.ok (cs "!"), complain m s)) ∧
      ∀ l first, Expands s.aliases k line (.line l first) →
        ((first = cs "alias" ∨ cutSub (cs ";;") l = none) → p env n line s = convVars env l s) ∧
        ∀ a b, first ≠ cs "alias" → cutSub (cs ";;") l = some (a, b) → p env n line s = convVars env (rstrip a) { s with queue := lstrip b :: s.queue })
theorem precmd_proven : PrecmdLaw precmd := fun env n line s => by
  refine ⟨fun h => by unfold precmd; rw [if_pos h], fun h => ⟨fun h1 => ?_, fun k hk => ⟨fun h1 => ?_, fun m h1 => ?_, fun l f h1 => ⟨fun h2 => ?_, fun a b h2 h3 => ?_⟩⟩⟩⟩ <;> unfold precmd <;> rw [if_neg h]
  · cases h2 : expand s.aliases n line with
    | none => rfl
    | some y => obtain ⟨k, hk, H⟩ := get_expands h2; exact absurd H (h1 k y hk)
  · rw [expands_get h1 hk]
  · rw [expands_get h1 hk]; simp only [bind_eq, error_eq]; rfl
  · rw [expands_get h1 hk]; simp only
    by_cases h3 : f = cs "alias"
    · rw [if_pos h3]
    · rw [if_neg h3, h2.resolve_left h3]
  · rw [expands_get h1 hk]; simp only [if_neg h2, h3]
theorem precmd_only {p : Env → Nat → T → C T} (L : PrecmdLaw p) : p = precmd := by
  funext env n line s
  have l := L env n line s; have m := precmd_proven env n line s
  by_cases h : strip line = []
  · rw [l.1 h, m.1 h]
  · have l := l.2 h; have m := m.2 h
    cases h1 : expand s.aliases n line with
    | none =>
      have k : ∀ k y, k ≤ n → ¬Expands s.aliases k line y := fun k y hk H => by rw [expands_get H hk] at h1; cases h1
      rw [l.1 k, m.1 k]
    | some y =>
      obtain ⟨k, hk, H⟩ := get_expands h1
      have l := l.2 k hk; have m := m.2 k hk
      cases y with
      | empty => rw [l.1 H, m.1 H]
      | told t => rw [l.2.1 t H, m.2.1 t H]
      | line t f =>
        by_cases h2 : f = cs "alias"
        · rw [(l.2.2 t f H).1 (.inl h2), (m.2.2 t f H).1 (.inl h2)]
        · cases h3 : cutSub (cs ";;") t with
          | none => rw [(l.2.2 t f H).1 (.inr h3), (m.2.2 t f H).1 (.inr h3)]
          | some x => rw [(l.2.2 t f H).2 x.1 x.2 h2 h3, (m.2.2 t f H).2 x.1 x.2 h2 h3]

/-! ### The chain of exceptions -/
/-- `x in l`: no question for the object itself; the first == that says yes, or raises, ends it. -/
inductive Looks (env : Env) (x : Nat) : List Nat → P → Except E Bool × P → Prop
  | no {s} : Looks env x [] s (.ok false, s)
  | same {r s} : Looks env x (x :: r) s (.ok true, s)
  | yes {y r s} : y ≠ x → env.sameX s.tick y x = .ok true → Looks env x (y :: r) s (.ok true, tock s)
  | raised {y r s e} : y ≠ x → env.sameX s.tick y x = .error e → Looks env x (y :: r) s (.error e.e, tock s)
  | on {y r s z} : y ≠ x → env.sameX s.tick y x = .ok false → Looks env x r (tock s) z → Looks env x (y :: r) s z
theorem isIn_cons (env : Env) (x y : Nat) (r s) (h : y ≠ x) : isIn env x (y :: r) s = match env.sameX s.tick y x with | .error e => (.error e.e, tock s) | .ok true => (.ok true, tock s) | .ok false => isIn env x r (tock s) := by
  rw [show isIn env x (y :: r) = (if y = x then (pure true : C Bool) else do if (← orRaise (← ask (env.sameX · y x))) = true then return true else isIn env x r) from rfl, if_neg h]
  show Then (orRaise (env.sameX s.tick y x) (tock s)) (fun b => if b = true then (pure true : C Bool) else isIn env x r) = _
  rcases env.sameX s.tick y x with e | _ | _ <;> rfl
theorem looks_ok (env : Env) (x : Nat) : ∀ l s, Looks env x l s (isIn env x l s)
  | [], _ => .no
  | y :: r, s => by
    by_cases h : y = x
    · subst h; unfold isIn; rw [if_pos rfl]; exact .same
    · rw [isIn_cons env x y r s h]
      rcases k : env.sameX s.tick y x with e | _ | _
      · exact .raised h k
      · exact .on h k (looks_ok env x r _)
      · exact .yes h k
theorem looks_get {env x l s y} (h : Looks env x l s y) : isIn env x l s = y := by
  induction h with
  | no => rfl
  | same => unfold isIn; rw [if_pos rfl]; rfl
  | yes h k => rw [isIn_cons _ _ _ _ _ h, k]
  | raised h k => rw [isIn_cons _ _ _ _ _ h, k]
  | on h k _ ih => rw [isIn_cons _ _ _ _ _ h, k]; exact ih
/-- What comes behind an exception: its cause; else its context, when that is not suppressed; else itself. -/
def Behind (env : Env) (x y : Nat) : Prop := env.cause x = some y ∨ (env.cause x = none ∧ ((env.suppress x = false ∧ env.context x = some y) ∨ ((env.suppress x = true ∨ env.context x = none) ∧ y = x)))
theorem behind_next (env : Env) (x) : Behind env x (nextX env x) := by
  unfold Behind nextX
  cases env.cause x with
  | some a => exact .inl rfl
  | none => refine .inr ⟨rfl, ?_⟩; cases env.context x with
    | none => exact .inr ⟨.inr rfl, rfl⟩
    | some b => cases h : env.suppress x with
      | false => exact .inl ⟨rfl, by simp⟩
      | true => exact .inr ⟨.inl rfl, by simp⟩
theorem behind_iff {env x y} : Behind env x y ↔ nextX env x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ behind_next env x⟩
  unfold nextX
  rcases h with h | ⟨h, ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩⟩
  · rw [h]
  · rw [h, h2]; simp only [h1, if_true]
  · rw [h, h2]; cases env.context x with
    | none => rfl
    | some b => simp only [h1, Bool.true_eq_false, if_false]
  · rw [h, h1, h2]
/-- The exceptions from x on, behind those of l, up to one that is there already or to the greatest number, which is told -/
inductive Climbs (env : Env) : List Nat → Nat → P → Except E (List Nat) × P → Prop
  | known {l x s s1} : Looks env x l s (.ok true, s1) → Climbs env l x s (.ok l, s1)
  | raised {l x s e s1} : Looks env x l s (.error e, s1) → Climbs env l x s (.error e, s1)
  | deep {l x s s1} : Looks env x l s (.ok false, s1) → env.maxDepth ≤ l.length + 1 → Climbs env l x s (.ok (l ++ [x]), say (tooDeep env) s1)
  | on {l x s s1 y z} : Looks env x l s (.ok false, s1) → l.length + 1 < env.maxDepth → Behind env x y → Climbs env (l ++ [x]) y s1 z → Climbs env l x s z
theorem chain_step (env : Env) (n l x s) : chain env (n + 1) l x s = Then (isIn env x l s) fun b => if b = true then (pure l : C (List Nat)) else if env.maxDepth ≤ (l ++ [x]).length then (do message (tooDeep env); return (l ++ [x]) : C (List Nat)) else chain env n (l ++ [x]) (nextX env x) := by
  show Then (isIn env x l s) _ = _
  congr 1
theorem climbs_ok (env : Env) : ∀ n l x s, env.maxDepth + 1 ≤ n + l.length → 0 < n → Climbs env l x s (chain env n l x s)
  | 0, _, _, _, _, h => absurd h (Nat.lt_irrefl _)
  | n + 1, l, x, s, h, _ => by
    rw [chain_step]
    have H := looks_ok env x l s
    rcases k : isIn env x l s with ⟨e | b, s1⟩
    · rw [k] at H; exact .raised H
    · rw [k] at H
      cases b with
      | true => exact .known H
      | false =>
        simp only [Then, Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
        by_cases h1 : env.maxDepth ≤ l.length + 1
        · rw [if_pos h1]; exact .deep H h1
        · rw [if_neg h1]; exact .on H (Nat.lt_of_not_le h1) (behind_iff.2 rfl) (climbs_ok env n _ _ _ (by simp; omega) (by omega))
theorem climbs_unique {env l x s y} (h : Climbs env l x s y) : ∀ {z}, Climbs env l x s z → y = z := by
  induction h with
  | known h => intro z k; have h := looks_get h; cases k with
    | known k => have k := looks_get k; rw [h] at k; cases k; rfl
    | raised k => have k := looks_get k; rw [h] at k; cases k
    | deep k => have k := looks_get k; rw [h] at k; cases k
    | on k => have k := looks_get k; rw [h] at k; cases k
  | raised h => intro z k; have h := looks_get h; cases k with
    | known k => have k := looks_get k; rw [h] at k; cases k
    | raised k => have k := looks_get k; rw [h] at k; cases k; rfl
    | deep k => have k := looks_get k; rw [h] at k; cases k
    | on k => have k := looks_get k; rw [h] at k; cases k
  | deep h d => intro z k; have h := looks_get h; cases k with
    | known k => have k := looks_get k; rw [h] at k; cases k
    | raised k => have k := looks_get k; rw [h] at k; cases k
    | deep k => have k := looks_get k; rw [h] at k; cases k; rfl
    | on _ d' => omega
  | on h d b _ ih => intro z k; have h := looks_get h; cases k with
    | known k => have k := looks_get k; rw [h] at k; cases k
    | raised k => have k := looks_get k; rw [h] at k; cases k
    | deep _ d' => omega
    | on k _ b' r => have k := looks_get k; rw [h] at k; cases k; rw [← behind_iff.1 b] at ih; rw [← behind_iff.1 b'] at r; exact ih r
/-- `_get_tb_and_exceptions`: the oldest exception first, and the traceback of the one that was given -/
def TbLaw (p : Env → Option (List TbE) ⊕ Nat → C (List Nat × Option (List TbE))) : Prop := ∀ env s,
  (∀ t, p env (.inl t) s = (.ok ([], t), s)) ∧
  ∀ x, (∀ l s1, Climbs env [] x s (.ok l, s1) → p env (.inr x) s = (.ok (l.reverse, env.tb x), s1)) ∧ ∀ e s1, Climbs env [] x s (.error e, s1) → p env (.inr x) s = (.error e, s1)
theorem tb_eq (env : Env) (x s) : tbAndExceptions env (.inr x) s = Then (chain env (env.maxDepth + 1) [] x s) fun l s => (.ok (l.reverse, env.tb x), s) := rfl
theorem tb_climbs (env : Env) (x s) : Climbs env [] x s (chain env (env.maxDepth + 1) [] x s) := climbs_ok env _ _ _ _ (by simp) (Nat.succ_pos _)
theorem tb_proven : TbLaw tbAndExceptions := fun env s =>
  ⟨fun _ => rfl, fun x => ⟨fun l s1 h => by rw [tb_eq, climbs_unique (tb_climbs env x s) h]; rfl, fun e s1 h => by rw [tb_eq, climbs_unique (tb_climbs env x s) h]; rfl⟩⟩
theorem tb_only {p} (L : TbLaw p) : p = tbAndExceptions := by
  funext env x s
  cases x with
  | inl t => exact (L env s).1 t
  | inr x =>
    have H := tb_climbs env x s
    rcases k : chain env (env.maxDepth + 1) [] x s with ⟨e | l, s1⟩ <;> rw [k] at H
    · rw [((L env s).2 x).2 e s1 H, ((tb_proven env s).2 x).2 e s1 H]
    · rw [((L env s).2 x).1 l s1 H, ((tb_proven env s).2 x).1 l s1 H]
/-- `_hold_exceptions` around a body: the last exception is the current one; behind the body, also when it raises, there is none. -/
def HoldLaw (p : List Nat → C Unit → C Unit) : Prop := ∀ l (body : C Unit) s r s1, body { s with chained := l, chainIx := (l.length : Int) - 1 } = (r, s1) → p l body s = (r, { s1 with chained := [], chainIx := 0 })
theorem hold_proven : HoldLaw hold := fun l body s r s1 h => by unfold hold; rw [h]
theorem hold_only {p} (L : HoldLaw p) : p = hold := by funext l b s; rw [L l b s _ _ rfl]; rfl

/-! ### The state of a stop -/
/-- `forget`: the convenience variables of the globals of the current frame are gone too. -/
def ForgetLaw (p : Env → C Unit) : Prop := ∀ env s,
  (s.cur = none → p env s = (.ok (), { s with lineno := none, stack := [], index := 0, tbLines := [] })) ∧
  ∀ f, s.cur = some f → p env s = (.ok (), { s with lineno := none, stack := [], index := 0, tbLines := [], cur := none, conv := ddel (env.globals f) s.conv })
theorem forget_proven : ForgetLaw forget := fun env s => by
  refine ⟨fun h => ?_, fun f h => ?_⟩ <;> unfold forget modify <;> cases s <;> simp only at h <;> subst h <;> rfl
theorem forget_only {p} (L : ForgetLaw p) : p = forget := by
  funext env s
  cases h : s.cur with
  | none => rw [(L env s).1 h, (forget_proven env s).1 h]
  | some f => rw [(L env s).2 f h, (forget_proven env s).2 f h]
/-- `reset`: that of the Bdb, then forget -/
def ResetLaw (p : Env → C Unit) : Prop := ∀ env s s1, forget env { s with w := Bd.reset s.w } = (.ok (), s1) → p env s = (.ok (), s1)
theorem forget_ok (env s) : ∃ s1, forget env s = (.ok (), s1) := ⟨_, rfl⟩
theorem reset_proven : ResetLaw reset := fun env s s1 h => h
theorem reset_only {p} (L : ResetLaw p) : p = reset := by
  funext env s; obtain ⟨s1, h⟩ := forget_ok env { s with w := Bd.reset s.w }; rw [L env s s1 h, reset_proven env s s1 h]
/-- The frames from o on, along f_back -/
inductive Backs (w : W) : Option Nat → List Nat → Prop
  | out : Backs w none []
  | up {f l} : Backs w (w.fr f).back l → Backs w (some f) (f :: l)
/-- The file of one frame: a time that is there stays; an Exception of os.path.getmtime is passed over, another one goes on. -/
def mtimeStep (env : Env) (f : Nat) (s : P) : Res :=
  let file := (s.w.fr f).code.file
  match dget file s.mtimes with
  | some _ => (.ok (), s)
  | none => match env.mtime s.tick file with
    | .ok m => (.ok (), { tock s with mtimes := dset file m s.mtimes })
    | .error r => if r.exc = true then (.ok (), tock s) else (.error r.e, tock s)
/-- `_save_initial_file_mtime`, for frames of which the older ones have smaller numbers: the files of all frames from the given one on, in order -/
def SaveLaw (p : Env → Nat → Option Nat → C Unit) : Prop := ∀ env o s l y, Bd.Older s.w → Backs s.w o l → Goes (mtimeStep env) l s y → p env (Bd.fuel o) o s = y
theorem save_more (env : Env) {w o l} (h : Backs w o l) : ∀ {n s y}, s.w = w → Bd.fuel o ≤ n → Bd.Older w → Goes (mtimeStep env) l s y → saveMtimes env n o s = y := by
  induction h with
  | out => intro n s y _ _ _ g; cases g; cases n <;> rfl
  | @up f l _ ih =>
    intro n s y e hn O g
    subst e
    cases n with
    | zero => simp [Bd.fuel] at hn
    | succ n =>
      have k : Bd.fuel (s.w.fr f).back ≤ n := Bd.fuel_back O hn
      unfold saveMtimes
      cases h : dget (s.w.fr f).code.file s.mtimes with
      | some m =>
        have e : mtimeStep env f s = (.ok (), s) := by unfold mtimeStep; simp only [h]
        cases g with
        | on a b => rw [e] at a; cases a; simp only [h]; exact ih rfl k O b
        | stop a => rw [e] at a; cases a
      | none => cases h1 : env.mtime s.tick (s.w.fr f).code.file with
        | ok m =>
          have e : mtimeStep env f s = (.ok (), { tock s with mtimes := dset (s.w.fr f).code.file m s.mtimes }) := by unfold mtimeStep; simp only [h, h1]
          cases g with
          | on a b => rw [e] at a; cases a; simp only [h, h1]; exact ih rfl k O b
          | stop a => rw [e] at a; cases a
        | error r =>
          cases h2 : r.exc with
          | true =>
            have e : mtimeStep env f s = (.ok (), tock s) := by unfold mtimeStep; simp only [h, h1, h2, if_true]
            cases g with
            | on a b => rw [e] at a; cases a; simp only [h, h1, h2, if_true]; exact ih rfl k O b
            | stop a => rw [e] at a; cases a
          | false =>
            have e : mtimeStep env f s = (.error r.e, tock s) := by unfold mtimeStep; simp [h, h1, h2]
            cases g with
            | on a b => rw [e] at a; cases a
            | stop a => rw [e] at a; cases a; simp [h, h1, h2]
theorem save_proven : SaveLaw saveMtimes := fun env _ _ _ _ O h g => save_more env h rfl (Nat.le_refl _) O g
/-- A convenience variable of the globals of a frame -/
def putConv (env : Env) (f : Nat) (k : T) (v : Nat) (c : List (Nat × List (T × Nat))) : List (Nat × List (T × Nat)) := dset (env.globals f) (dset k v ((dget (env.globals f) c).getD [])) c
/-- tb_lineno: for each frame of the traceback the line that dis has for tb_lasti; the last entry of a frame counts. -/
def tbDict (t : List TbE) : List (Nat × Option Int) := t.foldl (fun d t => dset t.frame (lasti t.starts t.lasti) d) []
/-- The state of a new stop before the times of the files are asked: s1 is the forgotten one -/
def placed (env : Env) (g : Nat) (s : P) : P := { s with cur := some g, conv := let c := putConv env g (cs "_frame") g s.conv; match s.task with | some t => putConv env g (cs "_asynctask") t c | none => c }
/-- The lines of the .pdbrc files that wait are taken once, in place of the queue, without blank ones and comments. -/
def rcTaken (s : P) : P := if s.rc = [] then s else { s with queue := s.rc.filter rcKeeps, rc := [] }
/-- `setup` -/
def SetupLaw (p : Env → Option Nat → Option (List TbE) → C Unit) : Prop := ∀ env f tb s s1 l i, forget env s = (.ok (), s1) →
  Bd.getStack f ((tb.getD []).map fun t => (t.frame, t.line)) s.w = (l, i) →
  let s2 := { s1 with stack := l.map (fun x => (x.1, some x.2)), index := i, tbLines := tbDict (tb.getD []) }
  (l[i]? = none → p env f tb s = (.error (err "IndexError" (cs "list index out of range")), s2)) ∧
  ∀ g n, l[i]? = some (g, n) →
    (∀ e s3, saveMtimes env (Bd.fuel (some g)) (some g) (placed env g s2) = (.error e, s3) → p env f tb s = (.error e, s3)) ∧
    ∀ s3, saveMtimes env (Bd.fuel (some g)) (some g) (placed env g s2) = (.ok (), s3) →
      (s3.chained = [] → p env f tb s = (.ok (), rcTaken s3)) ∧
      (s3.chained ≠ [] → (∀ x, s3.chained[s3.chainIx.toNat]? = some x → p env f tb s = (.ok (), rcTaken { s3 with conv := putConv env g (cs "_exception") x s3.conv })) ∧
        (s3.chained[s3.chainIx.toNat]? = none → p env f tb s = (.error (err "IndexError" (cs "tuple index out of range")), s3)))
def settled (env : Env) (g : Nat) (s3 : P) : Res := if s3.chained ≠ [] then match s3.chained[s3.chainIx.toNat]? with
    | some x => (.ok (), rcTaken { s3 with conv := putConv env g (cs "_exception") x s3.conv })
    | none => (.error (err "IndexError" (cs "tuple index out of range")), s3)
  else (.ok (), rcTaken s3)
theorem place_eq (env g s) : takeFrame env g s = (.ok (), placed env g s) := by
  unfold placed takeFrame
  cases h : s.task <;> simp only [then_eq, modify, setConv, get, Then, h] <;> rfl
theorem settle_eq (env g s) : settle env g s = settled env g s := by
  unfold settle settled
  rw [then_eq]
  show (ite _ _ _ : C Unit) s = _
  by_cases k : s.chained = []
  · rw [if_neg (fun h => h k), if_neg (fun h => h k)]; rfl
  · rw [if_pos k, if_pos k]; cases s.chained[s.chainIx.toNat]? <;> rfl
theorem map_get {l : List (Nat × Int)} {i : Nat} : (l.map (fun x => (x.1, some x.2)))[i]? = (l[i]?).map (fun x => (x.1, some x.2)) := List.getElem?_map ..
theorem setup_proven : SetupLaw setup := fun env f tb s s1 l i h h1 => by
  have e : setup env f tb s = match (l.map (fun x => (x.1, some x.2)))[i]? with
      | none => (.error (err "IndexError" (cs "list index out of range")), { s1 with stack := l.map (fun x => (x.1, some x.2)), index := i, tbLines := tbDict (tb.getD []) })
      | some (g, _) => Then (saveMtimes env (Bd.fuel (some g)) (some g) (placed env g { s1 with stack := l.map (fun x => (x.1, some x.2)), index := i, tbLines := tbDict (tb.getD []) })) fun _ => settled env g := by
    cases h
    unfold setup
    simp only [then_eq, forget, modify, get, Then, h1]
    cases h2 : (l.map (fun x => (x.1, some x.2)))[i]? with
    | none => simp only [h2]; rfl
    | some x => simp only [h2, then_eq, place_eq, Then, settle_eq]; rfl
  rw [map_get] at e
  refine ⟨fun h2 => ?_, fun g n h2 => ⟨fun x s3 h3 => ?_, fun s3 h3 => ⟨fun h4 => ?_, fun h4 => ⟨fun x h5 => ?_, fun h5 => ?_⟩⟩⟩⟩ <;> rw [e, h2] <;> simp only [Option.map]
  · rw [h3]; rfl
  all_goals rw [h3]; simp only [Then, settled]
  · rw [if_neg (fun h => h h4)]
  · rw [if_pos h4, h5]
  · rw [if_pos h4, h5]
theorem setup_only {p} (L : SetupLaw p) : p = setup := by
  funext env f tb s
  obtain ⟨s1, h⟩ := forget_ok env s
  rcases h1 : Bd.getStack f ((tb.getD []).map fun t => (t.frame, t.line)) s.w with ⟨l, i⟩
  have a := L env f tb s s1 l i h h1; have b := setup_proven env f tb s s1 l i h h1
  cases h2 : l[i]? with
  | none => rw [a.1 h2, b.1 h2]
  | some x =>
    obtain ⟨g, n⟩ := x
    have a := a.2 g n h2; have b := b.2 g n h2
    rcases h3 : saveMtimes env (Bd.fuel (some g)) (some g) (placed env g { s1 with stack := l.map (fun x => (x.1, some x.2)), index := i, tbLines := tbDict (tb.getD []) }) with ⟨e | _, s3⟩
    · rw [a.1 e s3 h3, b.1 e s3 h3]
    · have a := a.2 s3 h3; have b := b.2 s3 h3
      by_cases h4 : s3.chained = []
      · rw [a.1 h4, b.1 h4]
      · cases h5 : s3.chained[s3.chainIx.toNat]? with
        | none => rw [(a.2 h4).2 h5, (b.2 h4).2 h5]
        | some x => rw [(a.2 h4).1 x h5, (b.2 h4).1 x h5]

/-! ### do_exceptions -/
/-- What a line of the list says: '>' for the current exception, the number in three places, or a stroke for one without a traceback; and the repr, of which 77 code points and '...' stay when it has more than 80. -/
def chainText (env : Env) (ix x : Nat) (cur : Int) (rep : T) : T :=
  (if (ix : Int) = cur then cs "> " else cs "  ") ++ (if env.tb x = none then cs "  -" else List.replicate (3 - (Bd.num ix).length) 32 ++ Bd.num ix) ++ cs " " ++ (if rep.length ≤ 80 then rep else rep.take 77 ++ cs "...")
def lineStep (env : Env) (x : Nat × Nat) (s : P) : Res := match env.reprV s.tick x.2 with
  | .ok rep => (.ok (), say (chainText env x.1 x.2 s.chainIx rep) (tock s))
  | .error r => (.error r.e, tock s)
theorem chainLine_eq (env : Env) (x s) : chainLine env x s = lineStep env x s := by
  unfold lineStep
  show Then (orRaise (env.reprV s.tick x.2) (tock s)) _ = _
  cases env.reprV s.tick x.2 with
  | error r => rfl
  | ok rep =>
    show message _ _ (tock s) = _
    rw [message_eq]
    congr 2
    unfold chainText
    have e1 : (if (x.1 : Int) = s.chainIx then cs ">" else cs " ") ++ cs " " = if (x.1 : Int) = s.chainIx then cs "> " else cs "  " := by split <;> rfl
    have e2 : (if 80 < rep.length then rep.take 77 ++ cs "..." else rep) = if rep.length ≤ 80 then rep else rep.take 77 ++ cs "..." := by
      by_cases h : rep.length ≤ 80
      · rw [if_pos h, if_neg (Nat.not_lt.2 h)]
      · rw [if_neg h, if_pos (Nat.lt_of_not_le h)]
    rw [← e1, ← e2]
    cases env.tb x.2 <;> rfl
/-- `do_exceptions`. The number is kept before setup looks at the times of the files. -/
def ExceptionsLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (s.chained = [] → p env arg s = (.ok (), say (cs "Did not find chained exceptions. To move between exceptions, pdb/post_mortem must be given an exception object rather than a traceback.") s)) ∧
  (s.chained ≠ [] →
    (arg = [] → ∀ y, Goes (lineStep env) (countFrom 0 s.chained) s y → p env arg s = y) ∧
    (arg ≠ [] → (int arg = none → p env arg s = (.ok (), complain (cs "Argument must be an integer") s)) ∧
      ∀ n, int arg = some n →
        ((n < 0 ∨ (s.chained.length : Int) ≤ n) → p env arg s = (.ok (), complain (cs "No exception with that number") s)) ∧
        ∀ x, 0 ≤ n → s.chained[n.toNat]? = some x →
          (env.tb x = none → p env arg s = (.ok (), complain (cs "This exception does not have a traceback, cannot jump to it") s)) ∧
          ∀ t, env.tb x = some t →
            (∀ e s1, setup env none (some t) { s with chainIx := n } = (.error e, s1) → p env arg s = (.error e, s1)) ∧
            ∀ s1, setup env none (some t) { s with chainIx := n } = (.ok (), s1) →
              (∀ y, s1.stack[s1.index]? = some y → p env arg s = printEntry env y none s1) ∧
              (s1.stack[s1.index]? = none → p env arg s = (.error (err "IndexError" (cs "list index out of range")), s1))))
theorem exceptions_proven : ExceptionsLaw doExceptions := fun env arg s => by
  refine ⟨fun h => ?_, fun h => ⟨fun h1 y hy => ?_, fun h1 => ⟨fun h2 => ?_, fun n h2 => ⟨fun h3 => ?_, fun x h3 h4 => ⟨fun h5 => ?_, fun t h5 => ⟨fun e s1 h6 => ?_, fun s1 h6 => ⟨fun y h7 => ?_, fun h7 => ?_⟩⟩⟩⟩⟩⟩⟩
  · unfold doExceptions; rw [if_pos h]; exact message_eq _ _
  · unfold doExceptions; rw [if_neg h, if_pos h1, show chainLine env = lineStep env from funext fun x => funext fun s => chainLine_eq env x s]; exact goes_eq hy
  all_goals unfold doExceptions; rw [if_neg h, if_neg h1, h2]; simp only
  · exact error_eq _ _
  · by_cases h4 : 0 ≤ n
    · rw [if_pos h4, List.getElem?_eq_none (by omega)]; exact error_eq _ _
    · rw [if_neg h4]; exact error_eq _ _
  · rw [if_pos h3, h4]; simp only [h5]; exact error_eq _ _
  · rw [if_pos h3, h4]; simp only [h5]; rw [then_eq, h6]; rfl
  · rw [if_pos h3, h4]; simp only [h5]; rw [then_eq, h6]; simp only [Then, then_eq, get, h7]
  · rw [if_pos h3, h4]; simp only [h5]; rw [then_eq, h6]; simp only [Then, then_eq, get, h7]; rfl
theorem exceptions_only {p} (L : ExceptionsLaw p) : p = doExceptions := by
  funext env arg s
  have l := L env arg s; have m := exceptions_proven env arg s
  by_cases h : s.chained = []
  · rw [l.1 h, m.1 h]
  have l := l.2 h; have m := m.2 h
  by_cases h1 : arg = []
  · rw [l.1 h1 _ (goes_each _ _ _), m.1 h1 _ (goes_each _ _ _)]
  have l := l.2 h1; have m := m.2 h1
  cases h2 : int arg with
  | none => rw [l.1 h2, m.1 h2]
  | some n =>
    have l := l.2 n h2; have m := m.2 n h2
    by_cases h3 : n < 0 ∨ (s.chained.length : Int) ≤ n
    · rw [l.1 h3, m.1 h3]
    have h4 : 0 ≤ n := by omega
    have h5 : n.toNat < s.chained.length := by omega
    have l := l.2 _ h4 (List.getElem?_eq_getElem h5); have m := m.2 _ h4 (List.getElem?_eq_getElem h5)
    cases h6 : env.tb s.chained[n.toNat] with
    | none => rw [l.1 h6, m.1 h6]
    | some t =>
      have l := l.2 t h6; have m := m.2 t h6
      rcases h7 : setup env none (some t) { s with chainIx := n } with ⟨e | _, s1⟩
      · rw [l.1 e s1 h7, m.1 e s1 h7]
      · have l := l.2 s1 h7; have m := m.2 s1 h7
        cases h8 : s1.stack[s1.index]? with
        | none => rw [l.2 h8, m.2 h8]
        | some y => rw [l.1 y h8, m.1 y h8]
end PyLean.TextLibs.Pdb
