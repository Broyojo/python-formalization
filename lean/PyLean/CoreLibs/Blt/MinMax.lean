import PyLean.CoreLibs.Blt.Zip

/-! Python/bltinmodule.c, CPython 3.15.2: min_max (:2046-2161), min (:2165-2168), max (:2182-2185) and sorted (:2745-2773) -/

namespace PyLean.CoreLibs.Blt

variable {O E S α β : Type}

/-- _PyArg_ParseStackAndKeywords() with `|$OO:min` and the names key and default (Python/getargs.c:2280-2492): no more than two names; both values as they are; the first name that is none of the two. -/
def parseKeyDefault (W : World O E S) (name : String) (kw : List (String × O)) : L E S (Option O × Option O) :=
  if 2 < kw.length then fail "TypeError" (manyKeywords name 2 kw.length) else
    match kw.find? fun p => p.1 ≠ "key" ∧ p.1 ≠ "default" with
    | some (k, _) => fail "TypeError" (badKeyword W name ["key", "default"] k)
    | none => return (kw.lookup "key", kw.lookup "default")
/-- PyObject_RichCompareBool() with Py_LT (op true) or Py_GT: what `<` or `>` gives is asked for its truth; there is no look at the identity. -/
def compareBool (W : World O E S) (less : Bool) (a b : O) : L E S Bool := do let r ← op (if less = true then W.lt a b else W.gt a b); op (W.truth r)
/-- The next item: from the iterator, or the next argument -/
def nextItem (W : World O E S) (it : Option O) (args : List O) : L E S (Option (O × List O)) :=
  match it with
  | some it => do match ← pyIterNext W it with | none => return none | some x => return some (x, args)
  | none => match args with | [] => return none | x :: l => return some (x, l)
/-- The value of an item (:2105-2113) -/
def valOf (W : World O E S) (key : Option O) (item : O) : L E S O := match key with | some k => op (W.call k [item] []) | none => return item
/-- What is behind the next item (:2104-2138): its value, and maxitem and maxval when they are set -/
def putStep (W : World O E S) (less : Bool) (key : Option O) (best : Option (O × O)) (item : O) : L E S (O × O) := do
  let val ← valOf W key item
  match best with
  | none => return (item, val)
  | some (maxitem, maxval) => do
    let cmp ← compareBool W less val maxval
    if cmp = true then return (item, val) else return (maxitem, maxval)
/-- One turn of the loop (:2089-2139); the state is the arguments that are left, and maxitem with maxval when they are set. -/
def minMaxStep (W : World O E S) (less : Bool) (key it : Option O) (a : List O × Option (O × O)) : L E S ((List O × Option (O × O)) ⊕ Option (O × O)) := do
  match ← nextItem W it a.1 with
  | none => return .inr a.2
  | some (item, args) => do let best ← putStep W less key a.2 item; return .inl (args, some best)
/-- The iterator of a single argument (:2075-2080) -/
def iterOf (W : World O E S) : List O → L E S (Option O)
  | [x] => do let it ← op (W.iter x); return some it
  | _ => return none
/-- min_max; kwnames is none for NULL. -/
def minMax [DecidableEq O] (W : World O E S) (args : List O) (kwnames : Option (List (String × O))) (less : Bool) : L E S O := do
  let name := if less = true then "min" else "max"
  if args.length = 0 then fail "TypeError" s!"{name} expected at least 1 argument, got 0" else do
    let (keyfunc, defaultval) ← parseKeyDefault W name (kwnames.getD [])
    if 1 < args.length ∧ defaultval ≠ none then fail "TypeError" s!"Cannot specify a default for {name}() with multiple positional arguments" else do
      let it ← iterOf W args
      let r ← loop (minMaxStep W less (if keyfunc = some W.none then none else keyfunc) it) (args, none)
      match r with
      | some (maxitem, _) => return maxitem
      | none => match defaultval with
        | some d => return d
        | none => fail "ValueError" s!"{name}() iterable argument is empty"
def builtinMin [DecidableEq O] (W : World O E S) (args : List O) (kwnames : Option (List (String × O))) : L E S O := minMax W args kwnames true
def builtinMax [DecidableEq O] (W : World O E S) (args : List O) (kwnames : Option (List (String × O))) : L E S O := minMax W args kwnames false

/-- The names key and default: K gets the two values; a third name, and one that is none of the two, are refused. -/
def NamesOf (W : World O E S) (name : String) (kw : List (String × O)) (s : S) (y : Res E S β) (K : Option O → Option O → S → Prop) : Prop :=
  (2 < kw.length → y = (.error (.new "TypeError" s!"{name}() takes at most 2 keyword arguments ({kw.length} given)"), s)) ∧
  (kw.length ≤ 2 → (∀ l k v r, kw = l ++ (k, v) :: r → (∀ p ∈ l, p.1 = "key" ∨ p.1 = "default") → k ≠ "key" → k ≠ "default" →
      (∀ g, W.suggest ["key", "default"] k = some g → y = (.error (.new "TypeError" s!"{name}() got an unexpected keyword argument '{k}'. Did you mean '{g}'?"), s)) ∧
      (W.suggest ["key", "default"] k = none → y = (.error (.new "TypeError" s!"{name}() got an unexpected keyword argument '{k}'"), s))) ∧
    ((∀ p ∈ kw, p.1 = "key" ∨ p.1 = "default") → K (kw.lookup "key") (kw.lookup "default") s))
/-- What stands for an item: the item, or what the key function gives for it. key=None is as no key. -/
def ValOf (W : World O E S) (key : Option O) (x : O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop :=
  (key = none ∨ key = some W.none → K x s) ∧ ∀ k, key = some k → k ≠ W.none → Ask (W.call k [x] [] s) y K
/-- An item x behind the best one so far, best with its value: x takes its place only when `value(x) < value(best)` (c is `<` or `>`) is true. -/
def Better (W : World O E S) (c : O → O → Op E S O) (key : Option O) (best : Option (O × O)) (x : O) (s : S) (y : Res E S β) (K : O × O → S → Prop) : Prop :=
  ValOf W key x s y fun v s => (best = none → K (x, v) s) ∧ ∀ b, best = some b → Ask (c v b.2 s) y fun r s => Ask (W.truth r s) y fun t s => (t = true → K (x, v) s) ∧ (¬t = true → K b s)
/-- The other arguments, one after the other; b is the best one so far, with its value. -/
def OverArgs (W : World O E S) (c : O → O → Op E S O) (key : Option O) (y : Res E S β) (K : O × O → S → Prop) : List O → O × O → S → Prop
  | [], b, s => K b s
  | x :: l, b, s => Better W c key (some b) x s y fun b s => OverArgs W c key y K l b s
/-- The items of an iterator, up to its end -/
def IterTurn (W : World O E S) (c : O → O → Op E S O) (key : Option O) (it : O) (b : Option (O × O)) (s : S) (r : Res E S (Option (O × O) ⊕ Option (O × O))) : Prop :=
  NextOf W it s r (fun s => r = (.ok (.inr b), s)) fun x s => Better W c key b x s r fun b s => r = (.ok (.inl (some b)), s)
/-- min and max with the name and the comparison of one of them -/
def MinMaxAt (W : World O E S) (name : String) (c : O → O → Op E S O) (args : List O) (kw : Option (List (String × O))) (s : S) (y : Res E S O) : Prop :=
  (args = [] → y = (.error (.new "TypeError" s!"{name} expected at least 1 argument, got 0"), s)) ∧
  (args ≠ [] → NamesOf W name (kw.getD []) s y fun key d s =>
    (1 < args.length → (∀ v, d = some v → y = (.error (.new "TypeError" s!"Cannot specify a default for {name}() with multiple positional arguments"), s)) ∧
      (d = none → ∀ x l, args = x :: l → Better W c key none x s y fun b s => OverArgs W c key y (fun b s => y = (.ok b.1, s)) l b s)) ∧
    (∀ x, args = [x] → Ask (W.iter x s) y fun it s => Behind (Runs (IterTurn W c key it) none s) y fun b s =>
      (∀ m, b = some m → y = (.ok m.1, s)) ∧ (b = none → (∀ v, d = some v → y = (.ok v, s)) ∧ (d = none → y = (.error (.new "ValueError" s!"{name}() iterable argument is empty"), s)))))

/-! ### sorted -/
/-- The names go to list.sort() as they are. -/
def builtinSorted (W : World O E S) (args : List O) (kwnames : Option (List (String × O))) : L E S O := do
  let _ ← checkArgs "sorted" args.length 1 1
  match args with
  | [seq] => do let newlist ← op (W.toList seq); let _ ← op (W.sort newlist (kwnames.getD [])); return newlist
  | _ => fail "SystemError" "NOT REACHED"
def SortedAt (W : World O E S) (args : List O) (kw : Option (List (String × O))) (s : S) (y : Res E S O) : Prop :=
  (args.length ≠ 1 → y = (.error (.new "TypeError" s!"sorted expected 1 argument, got {args.length}"), s)) ∧
  ∀ x, args = [x] → Ask (W.toList x s) y fun l s => Ask (W.sort l (kw.getD []) s) y fun _ s => y = (.ok l, s)
theorem sorted_iff {W : World O E S} {args kw s y} : SortedAt W args kw s y ↔ Gives (builtinSorted W args kw) s y := by
  unfold SortedAt builtinSorted
  match args with
  | [x] => rw [check_ok (by simp)]; refine Iff.trans ⟨fun l => l.2 x rfl, fun l => ⟨fun q => absurd rfl q, fun _ e => by cases e; exact l⟩⟩ ?_; bl
  | [] => rw [← check_bad (by simp), text11]; exact ⟨fun l => l.1 (by simp), fun l => ⟨fun _ => l, nofun⟩⟩
  | _ :: _ :: _ => rw [← check_bad (by simp), text11]; exact ⟨fun l => l.1 (by simp), fun l => ⟨fun _ => l, nofun⟩⟩

/-- PySequence_List() gives an object that was not there before; `there` tells what is there in a state. -/
def NewLists (W : World O E S) (there : S → O → Prop) : Prop := ∀ x s l s', W.toList x s = (.ok l, s') → ¬there s l
theorem sorted_new {W : World O E S} {there args kw s r s'} (n : NewLists W there) (g : Gives (builtinSorted W args kw) s (.ok r, s')) : ¬there s r := by
  have l := sorted_iff.2 g
  by_cases h : args.length = 1
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h
    have l := l.2 x rfl
    rcases hl : W.toList x s with ⟨e | a, s1⟩ <;> rw [hl] at l
    · cases l
    · unfold Ask at l; dsimp only at l
      rcases hs : W.sort a (kw.getD []) s1 with ⟨e | _, s2⟩ <;> rw [hs] at l
      · cases l
      · cases l; exact n _ _ _ _ hl
  · cases l.1 h

theorem many2 {name : String} {n : Nat} : manyKeywords name 2 n = s!"{name}() takes at most 2 keyword arguments ({n} given)" := by
  have h : "() takes at most 2 keyword arguments (" = "() takes at most " ++ ("2" ++ (" keyword argument" ++ ("s" ++ " ("))) := by decide
  have h2 : Nat.repr 2 = "2" := by decide
  simp [manyKeywords, toStr, h, h2, String.append_assoc]
theorem names_iff {W : World O E S} {name kw} {k : Option O × Option O → L E S β} {K : Option O → Option O → S → Prop} {s y} (h : ∀ a b s, K a b s ↔ Gives (k (a, b)) s y) :
    NamesOf W name kw s y K ↔ Gives (parseKeyDefault W name kw >>= k) s y := by
  unfold NamesOf parseKeyDefault; rw [ite_bind]
  by_cases hl : 2 < kw.length
  · rw [ite_eq_left hl, ← fail_bind, many2]; exact ⟨fun l => l.1 hl, fun l => ⟨fun _ => l, fun q => by omega⟩⟩
  · rw [ite_eq_right hl]
    refine Iff.trans (b := _) ⟨fun l => l.2 (by omega), fun l => ⟨fun q => absurd q hl, fun _ => l⟩⟩ ?_
    cases hf : kw.find? fun p => p.1 ≠ "key" ∧ p.1 ≠ "default" with
    | none =>
      dsimp only; rw [pure_bind_iff, ← h]
      have hk : ∀ p ∈ kw, p.1 = "key" ∨ p.1 = "default" := fun p hp => by
        have := List.find?_eq_none.1 hf p hp; simp only [decide_eq_true_eq] at this
        by_cases e : p.1 = "key"; exact .inl e; exact .inr (Classical.byContradiction fun g => this ⟨e, g⟩)
      refine ⟨fun l => l.2 hk, fun l => ⟨fun a b v r e _ h1 h2 => ?_, fun _ => l⟩⟩
      rcases hk (b, v) (by rw [e]; simp) with g | g; exact absurd g h1; exact absurd g h2
    | some p =>
      obtain ⟨a, v⟩ := p; dsimp only; rw [← fail_bind]
      obtain ⟨hp, l0, r0, he, hb⟩ := List.find?_eq_some_iff_append.1 hf
      simp only [decide_eq_true_eq] at hp
      have hb' : ∀ p ∈ l0, p.1 = "key" ∨ p.1 = "default" := fun p hp => by
        have := hb p hp; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
        by_cases e : p.1 = "key"; exact .inl e; exact .inr (Classical.byContradiction fun g => this ⟨e, g⟩)
      have uniq : ∀ l k w r, kw = l ++ (k, w) :: r → (∀ p ∈ l, p.1 = "key" ∨ p.1 = "default") → k ≠ "key" → k ≠ "default" → k = a := fun l k w r e hl h1 h2 => by
        have : kw.find? (fun p => p.1 ≠ "key" ∧ p.1 ≠ "default") = some (k, w) := List.find?_eq_some_iff_append.2 ⟨by simp [h1, h2], l, r, e, fun p hp => by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]; rcases hl p hp with g | g <;> simp [g]⟩
        rw [hf] at this; cases this; rfl
      unfold badKeyword
      cases hs : W.suggest ["key", "default"] a with
      | none => exact ⟨fun l => (l.1 l0 a v r0 he hb' hp.1 hp.2).2 hs, fun l => ⟨fun l' k w r e hl h1 h2 => (by cases uniq l' k w r e hl h1 h2; exact ⟨fun _ q => (by rw [hs] at q; cases q), fun _ => l⟩), fun q => by rcases q (a, v) (by rw [he]; simp) with g | g; exact absurd g hp.1; exact absurd g hp.2⟩⟩
      | some g => exact ⟨fun l => (l.1 l0 a v r0 he hb' hp.1 hp.2).1 g hs, fun l => ⟨fun l' k w r e hl h1 h2 => (by cases uniq l' k w r e hl h1 h2; exact ⟨fun _ q => (by rw [hs] at q; cases q; exact l), fun q => (by rw [hs] at q; cases q)⟩), fun q => by rcases q (a, v) (by rw [he]; simp) with g | g; exact absurd g hp.1; exact absurd g hp.2⟩⟩
theorem val_iff [DecidableEq O] {W : World O E S} {key : Option O} {x} {k : O → L E S β} {K : O → S → Prop} {s y} (h : ∀ v s, K v s ↔ Gives (k v) s y) :
    ValOf W key x s y K ↔ Gives (valOf W (if key = some W.none then none else key) x >>= k) s y := by
  unfold ValOf valOf
  cases key with
  | none => simp only [reduceCtorEq, ite_false]; rw [pure_bind_iff, ← h]; simp
  | some f => by_cases e : f = W.none
              · subst e; simp only [ite_true]; rw [pure_bind_iff, ← h]; simp
              · rw [ite_eq_right (by simpa using e)]; dsimp only; rw [← ask_iff h]
                exact ⟨fun l => l.2 f rfl e, fun l => ⟨fun q => by rcases q with q | q <;> cases q; exact absurd rfl e, fun _ q _ => by cases q; exact l⟩⟩
theorem better_iff [DecidableEq O] {W : World O E S} {less : Bool} {key best x} {k : O × O → L E S β} {K : O × O → S → Prop} {s y} (h : ∀ v s, K v s ↔ Gives (k v) s y) :
    Better W (if less = true then W.lt else W.gt) key best x s y K ↔ Gives (putStep W less (if key = some W.none then none else key) best x >>= k) s y := by
  unfold Better putStep; rw [bind_bind]; refine val_iff fun v s => ?_
  cases best with
  | none => dsimp only; rw [pure_bind_iff, ← h]; simp
  | some b =>
    obtain ⟨m, w⟩ := b; dsimp only; rw [bind_bind]; unfold compareBool; rw [bind_bind]
    refine Iff.trans ⟨fun l => l.2 _ rfl, fun l => ⟨nofun, fun _ e => by cases e; exact l⟩⟩ ?_
    have e : (if less = true then W.lt else W.gt) v w = if less = true then W.lt v w else W.gt v w := by cases less <;> rfl
    rw [e]; refine ask_iff fun r s => ask_iff fun t s => ?_
    rw [ite_bind]; exact if_iff (by rw [pure_bind_iff, ← h]) (by rw [pure_bind_iff, ← h])
theorem behind_ex {A : Res E S α → Prop} {y : Res E S β} {K K' : α → S → Prop} (h : ∀ a s, K a s ↔ K' a s) : Behind A y K ↔ Behind A y K' := by
  refine exists_congr fun r => and_congr Iff.rfl ?_; rcases r with ⟨_ | a, s⟩; exact Iff.rfl; exact h a s
/-- One turn of a loop, and what is behind it -/
theorem loop_bind {σ : Type} {step : σ → L E S (σ ⊕ α)} {a} {k : α → L E S β} {s y} :
    Gives (loop step a >>= k) s y ↔ Gives (step a >>= fun r => match r with | .inl b => loop step b >>= k | .inr v => k v) s y := by
  rw [gives_bind, gives_bind]
  constructor
  · rintro ⟨r, h, q⟩; cases (loop_iff (At := fun a s x => Gives (step a) s x) fun _ _ _ => Iff.rfl).2 h with
    | fails g => exact ⟨_, g, q⟩
    | ends g => exact ⟨_, g, q⟩
    | goes g h => exact ⟨_, g, gives_bind.2 ⟨r, (loop_iff (At := fun a s x => Gives (step a) s x) fun _ _ _ => Iff.rfl).1 h, q⟩⟩
  · rintro ⟨⟨e | (b | v), s'⟩, h, q⟩
    · exact ⟨_, (loop_iff (At := fun a s x => Gives (step a) s x) fun _ _ _ => Iff.rfl).1 (.fails h), q⟩
    · obtain ⟨r, g, q⟩ := gives_bind.1 q
      exact ⟨r, (loop_iff (At := fun a s x => Gives (step a) s x) fun _ _ _ => Iff.rfl).1 (.goes h ((loop_iff fun _ _ _ => Iff.rfl).2 g)), q⟩
    · exact ⟨_, (loop_iff (At := fun a s x => Gives (step a) s x) fun _ _ _ => Iff.rfl).1 (.ends h), q⟩
abbrev noNone [DecidableEq O] (W : World O E S) (key : Option O) : Option O := if key = some W.none then none else key
theorem step_args [DecidableEq O] {W : World O E S} {less : Bool} {key} {x l b} {k : Option (O × O) → L E S β} {s y} :
    Gives (loop (minMaxStep W less (noNone W key) none) (x :: l, b) >>= k) s y ↔ Gives (putStep W less (noNone W key) b x >>= fun b => loop (minMaxStep W less (noNone W key) none) (l, some b) >>= k) s y := by
  rw [loop_bind]; unfold minMaxStep nextItem; dsimp only; rw [bind_bind, pure_bind_iff]; dsimp only; rw [bind_bind]
  simp only [gives_bind (m := putStep W less (noNone W key) b x)]; refine behind_ex fun v s => ?_; rw [pure_bind_iff]
theorem over_iff [DecidableEq O] {W : World O E S} {less : Bool} {key} {y : Res E S β} {K : O × O → S → Prop} {k : Option (O × O) → L E S β} (h : ∀ b s, K b s ↔ Gives (k (some b)) s y) :
    ∀ {l b s}, OverArgs W (if less = true then W.lt else W.gt) key y K l b s ↔ Gives (loop (minMaxStep W less (noNone W key) none) (l, some b) >>= k) s y
  | [], b, s => by
    unfold OverArgs; rw [loop_bind]; unfold minMaxStep nextItem; dsimp only; rw [bind_bind, pure_bind_iff]; dsimp only; rw [pure_bind_iff]; exact h _ _
  | x :: l, b, s => by
    unfold OverArgs; rw [step_args]; exact better_iff fun v s => over_iff h
/-- A loop whose states are images of those of a law -/
def mapR {σ τ : Type} (f : σ → τ) : Res E S (σ ⊕ α) → Res E S (τ ⊕ α) | (.error e, s) => (.error e, s) | (.ok (.inl a), s) => (.ok (.inl (f a)), s) | (.ok (.inr v), s) => (.ok (.inr v), s)
theorem loop_map {σ τ : Type} {At : σ → S → Res E S (σ ⊕ α) → Prop} {step : τ → L E S (τ ⊕ α)} {f : σ → τ} (h : ∀ a s z, Gives (step (f a)) s z ↔ ∃ x, z = mapR f x ∧ At a s x) {a s y} :
    Runs At a s y ↔ Gives (loop step (f a)) s y := by
  rw [← loop_iff (At := fun a s x => Gives (step a) s x) fun _ _ _ => Iff.rfl]
  constructor
  · intro r; induction r with
    | fails q => exact .fails ((h _ _ _).2 ⟨_, rfl, q⟩)
    | ends q => exact .ends ((h _ _ _).2 ⟨_, rfl, q⟩)
    | goes q _ ih => exact .goes ((h _ _ _).2 ⟨_, rfl, q⟩) ih
  · intro r; generalize hb : f a = b at r
    induction r generalizing a with
    | fails q => subst hb; obtain ⟨⟨e | (b | v), s'⟩, e, q⟩ := (h _ _ _).1 q <;> cases e; exact .fails q
    | ends q => subst hb; obtain ⟨⟨e | (b | v), s'⟩, e, q⟩ := (h _ _ _).1 q <;> cases e; exact .ends q
    | goes q _ ih => subst hb; obtain ⟨⟨e | (b | v), s'⟩, e, q⟩ := (h _ _ _).1 q <;> cases e; exact .goes q (ih rfl)
/-- The turn over an iterator with only the best one so far as its state -/
def iterStep (W : World O E S) (less : Bool) (key : Option O) (it : O) (b : Option (O × O)) : L E S (Option (O × O) ⊕ Option (O × O)) := do
  match ← pyIterNext W it with
  | none => return .inr b
  | some item => do let best ← putStep W less key b item; return .inl (some best)
theorem gives_map {σ τ : Type} {f : σ → τ} {m : L E S (σ ⊕ α)} {s z} : Gives (m >>= fun r => pure (match r with | .inl b => .inl (f b) | .inr v => .inr v)) s z ↔ ∃ x : Res E S (σ ⊕ α), z = mapR f x ∧ Gives m s x := by
  rw [gives_bind]; refine exists_congr fun r => ?_
  rcases r with ⟨e | (b | v), s⟩ <;> (rw [and_comm]; refine and_congr ?_ Iff.rfl)
  · exact Iff.rfl
  · exact gives_pure.symm
  · exact gives_pure.symm
theorem iterTurn_iff [DecidableEq O] {W : World O E S} {less : Bool} {key it} {k : Option (O × O) → L E S β} {l : List O} {b s y} :
    Behind (Runs (IterTurn W (if less = true then W.lt else W.gt) key it) b s) y (fun b s => Gives (k b) s y) ↔ Gives (loop (minMaxStep W less (noNone W key) (some it)) (l, b) >>= k) s y := by
  refine behind_iff (fun r => loop_map (f := fun b => (l, b)) fun b s z => ?_) fun _ _ => Iff.rfl
  have h1 : ∀ x, IterTurn W (if less = true then W.lt else W.gt) key it b s x ↔ Gives (iterStep W less (noNone W key) it b) s x := fun x => by
    unfold IterTurn iterStep; exact next_iff (fun _ => gives_pure) fun _ _ => better_iff fun _ _ => gives_pure
  simp only [h1]; rw [← gives_map]; unfold minMaxStep nextItem iterStep; dsimp only; rw [bind_bind, bind_bind]
  simp only [gives_bind (m := pyIterNext W it)]; refine behind_ex fun v s => ?_
  cases v with
  | none => dsimp only; rw [pure_bind_iff, pure_bind_iff]
  | some x => dsimp only; rw [pure_bind_iff, bind_bind]; dsimp only; simp only [gives_bind (m := putStep W less (noNone W key) b x)]; refine behind_ex fun v s => ?_; rw [pure_bind_iff]
theorem minMax_iff [DecidableEq O] {W : World O E S} {less : Bool} {args kw s y} : MinMaxAt W (if less = true then "min" else "max") (if less = true then W.lt else W.gt) args kw s y ↔ Gives (minMax W args kw less) s y := by
  unfold MinMaxAt minMax
  match args with
  | [] => dsimp only [List.length_nil]; rw [ite_eq_left (show 0 = 0 from rfl), ← gives_fail]; simp
  | x :: l =>
    rw [ite_eq_right (show ¬(x :: l).length = 0 by simp)]
    refine Iff.trans ⟨fun h => h.2 nofun, fun h => ⟨nofun, fun _ => h⟩⟩ (names_iff fun key d s => ?_)
    dsimp only
    match l with
    | [] =>
      rw [ite_eq_right (show ¬(1 < [x].length ∧ d ≠ none) by simp)]; unfold iterOf; rw [bind_bind]
      refine Iff.trans ⟨fun h => h.2 x rfl, fun h => ⟨fun q => absurd q (by simp), fun _ e => by cases e; exact h⟩⟩ (ask_iff fun it s => ?_)
      rw [pure_bind_iff]; refine Iff.trans (behind_ex fun b s => ?_) iterTurn_iff
      cases b with
      | none => cases d with
        | none => rw [← gives_fail]; simp
        | some v => rw [← gives_pure]; simp
      | some m => rw [← gives_pure]; simp
    | z :: l =>
      refine Iff.trans ⟨fun h => h.1 (by simp), fun h => ⟨fun _ => h, nofun⟩⟩ ?_
      cases d with
      | some v => rw [ite_eq_left (show 1 < (x :: z :: l).length ∧ some v ≠ none by simp), ← gives_fail]; simp
      | none =>
        rw [ite_eq_right (show ¬(1 < (x :: z :: l).length ∧ (none : Option O) ≠ none) by simp)]; unfold iterOf; rw [pure_bind_iff]
        refine Iff.trans ⟨fun h => h.2 rfl _ _ rfl, fun h => ⟨nofun, fun _ _ _ e => by cases e; exact h⟩⟩ ?_
        refine Iff.trans ?_ step_args.symm; refine better_iff fun b s => ?_; refine over_iff fun _ _ => ?_; exact gives_pure
end PyLean.CoreLibs.Blt
