import PyLean.CoreLibs.PstatsMod.Base

/-! Lib/pstats.py: what the functions on names, callers and entries give. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.PstatsMod
open PyLean.Binary64

/-! ### Names -/

/-- `func_std_string`: a built-in function has the file `~` and the line 0; its name shows `{x}` for `<x>`. A line of more than 4300 digits is a ValueError. -/
structure StdStringLaw (f : Func → R Txt) : Prop where
  builtin : ∀ x, f ⟨tx "~", 0, 60 :: (x ++ [62])⟩ = .ok (123 :: (x ++ [125]))
  builtinOther : ∀ n, (∀ x, n ≠ 60 :: (x ++ [62])) → f ⟨tx "~", 0, n⟩ = .ok n
  other : ∀ g, ¬(g.file = tx "~" ∧ g.line = 0) → ¬Long g.line → f g = .ok (g.file ++ tx ":" ++ dec g.line ++ tx "(" ++ g.name ++ tx ")")
  long : ∀ g, Long g.line → f g = .error tooLong
/-- `func_strip_path`: the file is what follows the last slash. -/
def StripPathLaw (f : Func → Func) : Prop := ∀ g, (f g).line = g.line ∧ (f g).name = g.name ∧ 47 ∉ (f g).file ∧
  ((f g).file = g.file ∨ ∃ p, g.file = p ++ 47 :: (f g).file)

/-- The text `t`, in which these ints stand: a ValueError if one of them has more than 4300 digits -/
def shown (l : List Int) (t : Txt) : R Txt := if ∃ n ∈ l, Long n then .error tooLong else .ok t
theorem not_long_zero : ¬Long 0 := by decide +kernel
theorem decR_eq (n : Int) : decR n = shown [n] (dec n) := by simp [decR, shown]
theorem stdR_eq (f : Func) : stdR f = shown [f.line] (stdString f) := by
  unfold stdR shown stdString
  by_cases h : f.file = tx "~" ∧ f.line = 0
  · have := not_long_zero; simp [h, h.2, this]
  · by_cases hl : Long f.line <;> simp [h, decR, hl]
theorem stdR_long {f : Func} (h : Long f.line) : stdR f = .error tooLong := by rw [stdR_eq]; simp [shown, h]
theorem stdR_ok {f : Func} (h : ¬Long f.line) : stdR f = .ok (stdString f) := by rw [stdR_eq]; simp [shown, h]
theorem callsR_eq (nc cc : Int) : callsR nc cc = shown [nc, cc] (if nc = cc then dec nc else dec nc ++ tx "/" ++ dec cc) := by
  unfold callsR shown decR
  by_cases h1 : Long nc <;> by_cases h2 : nc = cc <;> by_cases h3 : Long cc <;> simp_all [tx]
theorem std_law : StdStringLaw stdR where
  builtin x := by
    have h1 : (60 :: (x ++ [62])).getLast? = some 62 := by rw [← List.cons_append, List.getLast?_append]; rfl
    simp [stdR, h1]
  builtinOther n h := by
    have : ¬(n.head? = some 60 ∧ n.getLast? = some 62) := by
      rintro ⟨h1, h2⟩
      cases n with
      | nil => cases h1
      | cons a n =>
        cases h1
        rcases List.eq_nil_or_concat n with rfl | ⟨m, b, rfl⟩
        · cases h2
        · rw [List.concat_eq_append, ← List.cons_append, List.getLast?_append] at h2; cases h2; exact h m (by simp)
    simp only [stdR]; simp [this]
  other g h hl := by rw [stdR_ok hl, stdString, if_neg h]; simp [tx]
  long g h := stdR_long h
theorem strip_law : StripPathLaw stripPath := by
  intro g
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro h
    simp only [stripPath, basename, List.mem_reverse] at h
    have h1 := List.all_eq_true.1 (List.all_takeWhile (p := (· != 47)) (l := g.file.reverse)) 47 h
    simp at h1
  · have h := List.takeWhile_append_dropWhile (p := (· != 47)) (l := g.file.reverse)
    have h2 : g.file = (g.file.reverse.dropWhile (· != 47)).reverse ++ (g.file.reverse.takeWhile (· != 47)).reverse := by
      rw [← List.reverse_append, h, List.reverse_reverse]
    show basename g.file = _ ∨ ∃ p, g.file = p ++ 47 :: basename g.file
    unfold basename
    rcases hd : g.file.reverse.dropWhile (· != 47) with _ | ⟨a, l⟩
    · rw [hd] at h2; left; simpa using h2.symm
    · right
      have ha : a = 47 := by
        have := List.head?_dropWhile_not (· != 47) g.file.reverse
        rw [hd] at this; simpa using this
      rw [hd, ha] at h2
      exact ⟨l.reverse, by simpa using h2⟩

/-! ### Dicts -/

section
variable {K V : Type} [DecidableEq K]
theorem get_set (d : Dict K V) (k a : K) (v : V) : (d.set k v).get a = if k = a then some v else d.get a := by
  induction d with
  | nil => simp [Dict.set, Dict.get]
  | cons p d ih =>
    obtain ⟨b, x⟩ := p
    by_cases h : b = k
    · subst h; by_cases ha : b = a <;> simp [Dict.set, Dict.get, ha]
    · by_cases ha : b = a
      · subst ha; simp [Dict.set, Dict.get, h, Ne.symm h]
      · simp [Dict.set, Dict.get, h, ha, ih]
theorem keys_set (d : Dict K V) (k : K) (v : V) : (d.set k v).keys = addTo d.keys k := by
  induction d with
  | nil => simp [Dict.set, Dict.keys, addTo]
  | cons p d ih =>
    obtain ⟨b, x⟩ := p
    unfold Dict.keys addTo at ih ⊢
    by_cases h : b = k
    · subst h; simp [Dict.set]
    · simp only [Dict.set, h, ite_false, List.map_cons, ih, List.mem_cons, Ne.symm h, false_or]
      split <;> simp
theorem get_none {d : Dict K V} {k : K} : d.get k = none ↔ k ∉ d.keys := by
  induction d with
  | nil => simp [Dict.get, Dict.keys]
  | cons p d ih =>
    obtain ⟨b, x⟩ := p
    unfold Dict.keys at ih ⊢
    by_cases h : b = k
    · simp [Dict.get, h]
    · simp [Dict.get, h, ih, Ne.symm h]
theorem get_mem {d : Dict K V} (hd : d.keys.Nodup) {k : K} {v : V} : d.get k = some v ↔ (k, v) ∈ d := by
  induction d with
  | nil => simp [Dict.get]
  | cons p d ih =>
    obtain ⟨b, x⟩ := p
    have h1 : b ∉ Dict.keys d ∧ (Dict.keys d).Nodup := by simpa [Dict.keys] using hd
    by_cases h : b = k
    · subst h
      have : (b, v) ∉ d := fun hm => h1.1 (List.mem_map.2 ⟨_, hm, rfl⟩)
      simp [Dict.get, this, eq_comm]
    · simp [Dict.get, h, ih h1.2, Ne.symm h]
theorem mem_addTo (s : List K) (k a : K) : a ∈ addTo s k ↔ a = k ∨ a ∈ s := by
  unfold addTo; split
  · constructor
    · exact .inr
    · rintro (h | h)
      · subst h; assumption
      · exact h
  · simp [or_comm]
theorem nodup_addTo {s : List K} (h : s.Nodup) (k : K) : (addTo s k).Nodup := by
  unfold addTo; split
  · exact h
  · rename_i hk; exact List.nodup_append.2 ⟨h, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun e => hk (e ▸ ha)⟩
theorem nodup_set {d : Dict K V} (h : d.keys.Nodup) (k : K) (v : V) : (d.set k v).keys.Nodup := by rw [keys_set]; exact nodup_addTo h k
/-- The elements of `l` that are new, each once, after those of `s` -/
theorem addTo_new {s l : List K} (h : (s ++ l).Nodup) : l.foldl addTo s = s ++ l := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    have ha : a ∉ s := by have := (List.nodup_append.1 h).2.2; exact fun hm => this a hm a (by simp) rfl
    rw [List.foldl_cons, addTo, if_neg ha, ih (by simpa using h)]; simp
theorem copy_eq {d : Dict K V} (h : d.keys.Nodup) : (d.foldl (fun e p => Dict.set e p.1 p.2) [] : Dict K V) = d := by
  have key : ∀ (d e : Dict K V), (e ++ d).keys.Nodup → d.foldl (fun e p => Dict.set e p.1 p.2) e = e ++ d := by
    intro d; induction d with
    | nil => intro e _; simp
    | cons p d ih =>
      intro e h
      have hp : p.1 ∉ e.keys := by
        have h : (e.keys ++ p.1 :: Dict.keys d).Nodup := by simpa [Dict.keys] using h
        have := (List.nodup_append.1 h).2.2; exact fun hm => this _ hm _ (by simp) rfl
      have hs : ∀ (e : Dict K V), p.1 ∉ e.keys → Dict.set e p.1 p.2 = e ++ [p] := by
        intro e; induction e with
        | nil => intro _; rfl
        | cons q e ih =>
          intro h
          have h : ¬p.1 = q.1 ∧ p.1 ∉ Dict.keys e := by simpa [Dict.keys] using h
          simp only [Dict.set, Ne.symm h.1, ite_false]; rw [ih h.2]; rfl
      rw [List.foldl_cons, hs e hp, ih _ (by simpa using h)]; simp
  exact key d [] (by simpa using h)
end

/-! ### Callers and entries -/

/-- The sum for a function that both have: the counts, or the four numbers place by place -/
inductive Both : Caller → Caller → Caller → Prop
  | calls (m n) : Both (.calls m) (.calls n) (.calls (m + n))
  | prof (a b c d a' b' c' d') : Both (.prof a b c d) (.prof a' b' c' d') (.prof (a' + a) (b' + b) (c'.add c) (d'.add d))
/-- A count and a tuple -/
inductive Clash : Caller → Caller → Txt → Prop
  | tuple (n a b c d) : Clash (.calls n) (.prof a b c d) (tx "'int' object is not iterable")
  | count (n a b c d) : Clash (.prof a b c d) (.calls n) (tx "can only concatenate tuple (not \"int\") to tuple")
/-- The dict after adding, for one function -/
def At (x y : Option Caller) (z : Option Caller) : Prop := match x, y with
  | none, y => z = y
  | x, none => z = x
  | some x, some y => ∃ w, z = some w ∧ Both x y w
/-- The first function of the source with a count in one and a tuple in the other -/
def FirstClash (t s : Callers) (e : Exc) : Prop := ∃ a k y b x m, s = a ++ (k, y) :: b ∧ (∀ p ∈ a, ∀ x, t.get p.1 = some x → ∃ z, Both x p.2 z) ∧
    t.get k = some x ∧ Clash x y m ∧ e = .typeError m
/-- `f(target, source)` for two dicts -/
structure AddCallersLaw (f : Callers → Callers → R Callers) : Prop where
  /-- The functions of `target` in their order, and then the others of `source` in theirs -/
  ok : ∀ t s r, t.keys.Nodup → s.keys.Nodup → f t s = .ok r →
    r.keys = t.keys ++ s.keys.filter (fun k => decide (k ∉ t.keys)) ∧ ∀ k, At (t.get k) (s.get k) (r.get k)
  /-- It fails exactly if a function has a count in one and a tuple in the other; the first one of `source` decides. -/
  fails : ∀ t s e, t.keys.Nodup → s.keys.Nodup → (f t s = .error e ↔ FirstClash t s e)

theorem addCaller_cases (x y : Caller) : (∃ z, addCaller y x = .ok z ∧ Both x y z) ∨ ∃ m, addCaller y x = .error (.typeError m) ∧ Clash x y m := by
  cases x <;> cases y
  · exact .inl ⟨_, rfl, .calls ..⟩
  · exact .inr ⟨_, rfl, .tuple ..⟩
  · exact .inr ⟨_, rfl, .count ..⟩
  · exact .inl ⟨_, rfl, .prof ..⟩
theorem both_clash {x y z m} (h : Both x y z) (h' : Clash x y m) : False := by cases h <;> cases h'
theorem clash_fun {x y m n} (h : Clash x y m) (h' : Clash x y n) : m = n := by cases h <;> cases h' <;> rfl

theorem set_there {K V : Type} [DecidableEq K] {d : Dict K V} {k : K} {x : V} (h : d.get k = some x) (v : V) : (d.set k v).keys = d.keys := by
  rw [keys_set, addTo, if_pos]
  by_cases hm : k ∈ d.keys
  · exact hm
  · rw [get_none.2 hm] at h; cases h
theorem get_some_mem {K V : Type} [DecidableEq K] {d : Dict K V} {k : K} {x : V} (h : d.get k = some x) : k ∈ d.keys := by
  by_cases hm : k ∈ d.keys
  · exact hm
  · rw [get_none.2 hm] at h; cases h
theorem at_none (x : Option Caller) : At x none x := by cases x <;> rfl
theorem loop_ok {t s r : Callers} (hs : s.keys.Nodup) (h : addCallersLoop t s = .ok r) :
    r.keys = t.keys ++ s.keys.filter (fun k => decide (k ∉ t.keys)) ∧ ∀ k, At (t.get k) (s.get k) (r.get k) := by
  induction s generalizing t with
  | nil => cases h; exact ⟨by simp [Dict.keys], fun k => at_none _⟩
  | cons p s ih =>
    obtain ⟨a, y⟩ := p
    have hs' : a ∉ Dict.keys s ∧ (Dict.keys s).Nodup := by simpa [Dict.keys] using hs
    have hk : (Dict.keys ((a, y) :: s)) = a :: Dict.keys s := rfl
    unfold addCallersLoop at h
    rcases ha : t.get a with _ | x <;> rw [ha] at h <;> dsimp only at h
    · have hat : a ∉ t.keys := get_none.1 ha
      obtain ⟨h1, h2⟩ := ih hs'.2 h
      constructor
      · rw [h1, keys_set, addTo, if_neg hat, hk, List.filter_cons, if_pos (by simpa using hat), List.append_assoc, List.singleton_append]
        congr 2
        apply List.filter_congr; intro b hb
        have : b ≠ a := fun e => hs'.1 (e ▸ hb)
        simp [this]
      · intro k
        have := h2 k
        rw [get_set] at this
        by_cases hk : a = k
        · subst hk; rw [if_pos rfl, get_none.2 hs'.1] at this; rw [ha]; simpa [Dict.get, At] using this
        · rw [if_neg hk] at this; simpa [Dict.get, hk] using this
    · rcases addCaller_cases x y with ⟨z, hz, hb⟩ | ⟨m, hz, _⟩ <;> rw [hz] at h <;> dsimp only at h
      · obtain ⟨h1, h2⟩ := ih hs'.2 h
        constructor
        · rw [h1, set_there ha, hk, List.filter_cons, if_neg (by simpa using get_some_mem ha)]
        · intro k
          have := h2 k
          rw [get_set] at this
          by_cases hk : a = k
          · subst hk; rw [if_pos rfl, get_none.2 hs'.1] at this; rw [ha]; simp only [Dict.get, ite_true]; exact ⟨z, this, hb⟩
          · rw [if_neg hk] at this; simpa [Dict.get, hk] using this
      · cases h
theorem loop_err {t s : Callers} {e : Exc} (hs : s.keys.Nodup) : addCallersLoop t s = .error e ↔ FirstClash t s e := by
  induction s generalizing t with
  | nil => constructor
           · intro h; cases h
           · rintro ⟨a, k, y, b, x, m, h, _⟩; simp at h
  | cons p s ih =>
    obtain ⟨a, y⟩ := p
    have hs' : a ∉ Dict.keys s ∧ (Dict.keys s).Nodup := by simpa [Dict.keys] using hs
    have step : ∀ v, FirstClash (t.set a v) s e ↔ FirstClash t s e := by
      intro v
      have key : ∀ k ∈ Dict.keys s, Dict.get (t.set a v) k = t.get k := fun k hk => by rw [get_set, if_neg (fun h : a = k => hs'.1 (h ▸ hk))]
      have hm : ∀ {l : Callers} {a' k y b}, l = a' ++ (k, y) :: b → k ∈ l.keys ∧ ∀ p ∈ a', p.1 ∈ l.keys := by
        rintro l a' k y b rfl
        exact ⟨List.mem_map.2 ⟨(k, y), by simp, rfl⟩, fun p hp => List.mem_map.2 ⟨p, by simp [hp], rfl⟩⟩
      constructor
      · rintro ⟨a', k, y', b, x, m, h1, h2, h3, h4⟩
        refine ⟨a', k, y', b, x, m, h1, fun p hp x hx => h2 p hp x (by rw [key _ ((hm h1).2 p hp)]; exact hx), ?_, h4⟩
        rw [key _ (hm h1).1] at h3; exact h3
      · rintro ⟨a', k, y', b, x, m, h1, h2, h3, h4⟩
        exact ⟨a', k, y', b, x, m, h1, fun p hp x hx => h2 p hp x (by rw [key _ ((hm h1).2 p hp)] at hx; exact hx), by rw [key _ (hm h1).1]; exact h3, h4⟩
    have cons : (∀ x, t.get a = some x → ∃ z, Both x y z) → (FirstClash t ((a, y) :: s) e ↔ FirstClash t s e) := by
      intro hb
      constructor
      · rintro ⟨a', k, y', b, x, m, h1, h2, h3, h4, h5⟩
        cases a' with
        | nil => cases h1; obtain ⟨z, hz⟩ := hb _ h3; exact (both_clash hz h4).elim
        | cons q a' => cases h1; exact ⟨a', k, y', b, x, m, rfl, fun p hp => h2 p (by simp [hp]), h3, h4, h5⟩
      · rintro ⟨a', k, y', b, x, m, h1, h2, h3, h4⟩
        refine ⟨(a, y) :: a', k, y', b, x, m, by rw [h1]; rfl, fun p hp => ?_, h3, h4⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hb
        · exact h2 p hp
    unfold addCallersLoop
    rcases ha : t.get a with _ | x <;> dsimp only
    · rw [ih hs'.2, step, cons (by intro x hx; rw [ha] at hx; cases hx)]
    · rcases addCaller_cases x y with ⟨z, hz, hb⟩ | ⟨m, hz, hc⟩ <;> rw [hz] <;> dsimp only
      · rw [ih hs'.2, step, cons (by intro x' hx; rw [ha] at hx; cases hx; exact ⟨z, hb⟩)]
      · constructor
        · intro h; cases h; exact ⟨[], a, y, s, x, m, rfl, by simp, ha, hc, rfl⟩
        · rintro ⟨a', k, y', b, x', m', h1, h2, h3, h4, rfl⟩
          cases a' with
          | nil => cases h1; rw [ha] at h3; cases h3; rw [clash_fun hc h4]
          | cons q a' => cases h1; obtain ⟨z, hz'⟩ := h2 _ (List.mem_cons_self ..) _ ha; exact (both_clash hz' hc).elim
theorem addCallers_eq {t : Callers} (h : t.keys.Nodup) (s : Callers) : addCallers t s = addCallersLoop t s := by rw [addCallers, copy_eq h]
theorem addCallers_law : AddCallersLaw addCallers where
  ok t s r ht hs h := by rw [addCallers_eq ht] at h; exact loop_ok hs h
  fails t s e ht hs := by rw [addCallers_eq ht]; exact loop_err hs

/-- `add_func_stats`: each number is the sum, the callers are those of `add_callers`, whose exception goes out. -/
def AddFuncLaw (f : Entry → Entry → R Entry) : Prop := ∀ t s,
  (∀ c, addCallers t.callers s.callers = .ok c → ∃ r, f t s = .ok r ∧ r.cc = t.cc + s.cc ∧ r.nc = t.nc + s.nc ∧ r.tt = s.tt.add t.tt ∧ r.ct = s.ct.add t.ct ∧ r.callers = c) ∧
  ∀ e, addCallers t.callers s.callers = .error e → f t s = .error e
theorem addFunc_law : AddFuncLaw addFuncStats := fun t s =>
  ⟨fun c h => ⟨_, by rw [addFuncStats, h], Int.add_comm .., Int.add_comm .., rfl, rfl, rfl⟩, fun e h => by rw [addFuncStats, h]⟩

/-- `count_calls`: the sum of the counts; it fails exactly if a caller has a tuple. -/
def CountLaw (f : Callers → R Int) : Prop := ∀ d,
  (∀ l : List Int, d.map (·.2) = l.map .calls → f d = .ok l.sum) ∧
  ((∃ p ∈ d, ∀ n, p.2 ≠ .calls n) → f d = .error (.typeError (tx "unsupported operand type(s) for +=: 'int' and 'tuple'")))
theorem count_law : CountLaw countCalls := by
  have h1 : ∀ (d : Callers) (l : List Int) n, d.map (·.2) = l.map .calls → countCalls.go n d = .ok (n + l.sum) := by
    intro d; induction d with
    | nil => intro l n h; cases l with | nil => simp [countCalls.go] | cons => simp at h
    | cons p d ih =>
      intro l n h
      cases l with
      | nil => simp at h
      | cons m l =>
        obtain ⟨a, c⟩ := p
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        rw [countCalls.go, ih l _ h, List.sum_cons, Int.add_assoc]
  have h2 : ∀ (d : Callers) n, (∃ p ∈ d, ∀ n, p.2 ≠ .calls n) → countCalls.go n d = .error (.typeError (tx "unsupported operand type(s) for +=: 'int' and 'tuple'")) := by
    intro d; induction d with
    | nil => rintro n ⟨p, h, _⟩; cases h
    | cons q d ih =>
      rintro n ⟨p, h, hp⟩
      obtain ⟨a, c⟩ := q
      cases c with
      | prof => rfl
      | calls m =>
        rw [countCalls.go]
        apply ih; rcases List.mem_cons.1 h with rfl | h
        · exact absurd rfl (hp m)
        · exact ⟨p, h, hp⟩
  exact fun d => ⟨fun l h => by rw [countCalls, h1 d l 0 h]; simp, h2 d 0⟩
end PyLean.CoreLibs.PstatsMod
