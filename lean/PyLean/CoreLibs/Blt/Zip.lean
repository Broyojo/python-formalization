import PyLean.CoreLibs.Blt.Loops

/-! Python/bltinmodule.c, CPython 3.15.2: map (:1440-1694) and zip (:3170-3378): the functions as they are written, and their laws -/

namespace PyLean.CoreLibs.Blt

variable {O E S α β : Type}

/-! ### The constructors -/
structure MapO (O : Type) where
  func : O
  iters : List O
  strict : Bool
  deriving DecidableEq
/-- PyArg_ParseTupleAndKeywords() with no argument by place and the format `|$p:map` or `|$p:zip`: the only name is strict, whose value is asked for its truth. -/
def parseStrict (W : World O E S) (name : String) (kw : Option (List (String × O))) : L E S Bool :=
  match kw with
  | none => return false
  | some [] => return false
  | some [(k, v)] => if k = "strict" then op (W.truth v) else fail "TypeError" (badKeyword W name ["strict"] k)
  | some l => fail "TypeError" (manyKeywords name 1 l.length)
/-- PyObject_GetIter() of each argument, from the left -/
def getIters (W : World O E S) : List O → L E S (List O)
  | [] => return []
  | x :: l => do let it ← op (W.iter x); let r ← getIters W l; return it :: r
/-- map_new (:1450-1504) -/
def mapNew (W : World O E S) (args : List O) (kw : Option (List (String × O))) : L E S (MapO O) := do
  let strict ← parseStrict W "map" kw
  match args with
  | func :: a :: l => do let iters ← getIters W (a :: l); return ⟨func, iters, strict⟩
  | _ => fail "TypeError" "map() must have at least two arguments."
/-- map_vectorcall (:1507-1549): with names it is a call of the type through tp_new, which gets the names as a dict. -/
def mapVectorcall (W : World O E S) (args : List O) (kwnames : Option (List (String × O))) : L E S (MapO O) :=
  if kwnames.getD [] ≠ [] then mapNew W args (some (kwnames.getD [])) else if args.length < 2 then fail "TypeError" "map() must have at least two arguments." else do
    let iters ← getIters W (args.drop 1)
    match args[0]? with
    | some f => return ⟨f, iters, false⟩
    | none => fail "SystemError" "NOT REACHED"

/-- What strict is for the keywords of a call: False without one; more than one is refused before their names are looked at. -/
def StrictOf (W : World O E S) (name : String) (kw : Option (List (String × O))) (s : S) (y : Res E S β) (K : Bool → S → Prop) : Prop :=
  (kw.getD [] = [] → K false s) ∧ (∀ v, kw = some [("strict", v)] → Ask (W.truth v s) y K) ∧
  (∀ k v, kw = some [(k, v)] → k ≠ "strict" → (∀ g, W.suggest ["strict"] k = some g → y = (.error (.new "TypeError" s!"{name}() got an unexpected keyword argument '{k}'. Did you mean '{g}'?"), s)) ∧ (W.suggest ["strict"] k = none → y = (.error (.new "TypeError" s!"{name}() got an unexpected keyword argument '{k}'"), s))) ∧
  (1 < (kw.getD []).length → y = (.error (.new "TypeError" s!"{name}() takes at most 1 keyword argument ({(kw.getD []).length} given)"), s))
/-- The iterators of the arguments, taken from the left; the first exception ends it. -/
def ItersOf (W : World O E S) (y : Res E S β) (K : List O → S → Prop) : List O → List O → S → Prop
  | done, [], s => K done s
  | done, x :: l, s => Ask (W.iter x s) y fun it s => ItersOf W y K (done ++ [it]) l s
def MapNewAt (W : World O E S) (args : List O) (kw : Option (List (String × O))) (s : S) (y : Res E S (MapO O)) : Prop :=
  StrictOf W "map" kw s y fun b s => (args.length < 2 → y = (.error (.new "TypeError" "map() must have at least two arguments."), s)) ∧ ∀ f l, args = f :: l → l ≠ [] → ItersOf W y (fun its s => y = (.ok ⟨f, its, b⟩, s)) [] l s

theorem many_text {name : String} {n : Nat} : manyKeywords name 1 n = s!"{name}() takes at most 1 keyword argument ({n} given)" := by
  have h : "() takes at most 1 keyword argument (" = "() takes at most " ++ ("1" ++ (" keyword argument" ++ ("" ++ " ("))) := by decide
  have h2 : Nat.repr 1 = "1" := by decide
  simp [manyKeywords, toStr, h, h2, String.append_assoc]
theorem strict_iff {W : World O E S} {name kw} {k : Bool → L E S β} {K : Bool → S → Prop} {s y} (h : ∀ b s, K b s ↔ Gives (k b) s y) : StrictOf W name kw s y K ↔ Gives (parseStrict W name kw >>= k) s y := by
  unfold StrictOf parseStrict
  match kw with
  | none => rw [pure_bind_iff, ← h]; simp
  | some [] => rw [pure_bind_iff, ← h]; simp
  | some [(a, v)] =>
    dsimp only; rw [ite_bind]
    by_cases e : a = "strict"
    · subst e; rw [ite_eq_left rfl, ← ask_iff h]; exact ⟨fun l => l.2.1 v rfl, fun l => ⟨nofun, fun _ q => (by cases q; exact l), fun _ _ q r => (by cases q; exact absurd rfl r), fun q => absurd q (by simp)⟩⟩
    · rw [ite_eq_right e, ← fail_bind]; unfold badKeyword
      cases hs : W.suggest ["strict"] a with
      | none => exact ⟨fun l => (l.2.2.1 a v rfl e).2 hs, fun l => ⟨nofun, fun _ q => (by cases q; exact absurd rfl e), fun _ _ q _ => (by cases q; exact ⟨fun _ r => (by rw [hs] at r; cases r), fun _ => l⟩), fun q => absurd q (by simp)⟩⟩
      | some g => exact ⟨fun l => (l.2.2.1 a v rfl e).1 g hs, fun l => ⟨nofun, fun _ q => (by cases q; exact absurd rfl e), fun _ _ q _ => (by cases q; exact ⟨fun _ r => (by rw [hs] at r; cases r; exact l), fun r => (by rw [hs] at r; cases r)⟩), fun q => absurd q (by simp)⟩⟩
  | some (a :: b :: l) =>
    dsimp only; rw [← fail_bind, many_text]
    exact ⟨fun l => l.2.2.2 (by simp), fun l => ⟨nofun, nofun, nofun, fun _ => l⟩⟩
theorem iters_iff {W : World O E S} {y : Res E S β} {K : List O → S → Prop} : ∀ {l d : List O} {k : List O → L E S β} {s}, (∀ r s, K (d ++ r) s ↔ Gives (k r) s y) → (ItersOf W y K d l s ↔ Gives (getIters W l >>= k) s y)
  | [], d, k, s, h => by unfold ItersOf getIters; rw [pure_bind_iff, ← h, List.append_nil]
  | x :: l, d, k, s, h => by
    unfold ItersOf getIters; rw [bind_bind]; refine ask_iff fun it s => ?_; rw [bind_bind]
    exact iters_iff fun r s => by rw [pure_bind_iff, ← h, List.append_assoc]; rfl
theorem mapNew_iff {W : World O E S} {args kw s y} : MapNewAt W args kw s y ↔ Gives (mapNew W args kw) s y := by
  unfold MapNewAt mapNew; refine strict_iff fun b s => ?_
  match args with
  | [] => exact Iff.trans ⟨fun l => l.1 (by simp), fun l => ⟨fun _ => l, nofun⟩⟩ gives_fail
  | [_] => exact Iff.trans ⟨fun l => l.1 (by simp), fun l => ⟨fun _ => l, fun _ _ e h => by cases e; exact absurd rfl h⟩⟩ gives_fail
  | f :: a :: l =>
    dsimp only; rw [← iters_iff (d := []) (K := fun its s => y = (.ok ⟨f, its, b⟩, s)) fun r s => by rw [List.nil_append]; exact gives_pure]
    exact ⟨fun l => l.2 _ _ rfl nofun, fun l => ⟨fun q => absurd q (by simp), fun _ _ e _ => by cases e; exact l⟩⟩
theorem mapVectorcall_iff {W : World O E S} {args kw s y} : MapNewAt W args kw s y ↔ Gives (mapVectorcall W args kw) s y := by
  unfold mapVectorcall
  by_cases h : kw.getD [] = []
  · rw [ite_eq_right (by simp [h])]
    have e : MapNewAt W args kw s y ↔ MapNewAt W args none s y := by
      match kw, h with
      | none, _ => exact Iff.rfl
      | some [], _ => unfold MapNewAt StrictOf; simp
    rw [e, mapNew_iff]; unfold mapNew parseStrict; dsimp only; rw [pure_bind_iff]
    match args with
    | [] => exact Iff.rfl
    | [_] => exact Iff.rfl
    | f :: a :: l => rw [ite_eq_right (by simp)]; exact Iff.rfl
  · rw [ite_eq_left h, mapNew_iff]
    match kw, h with
    | none, h => exact absurd rfl h
    | some l, _ => exact Iff.rfl

/-! ### One item of each iterator, and the checks of strict -/
def shorterText (name : String) (i : Nat) : String := s!"{name}() argument {i + 1} is shorter than argument{if i = 1 then " " else "s 1-"}{i}"
def longerText (name : String) (i : Nat) : String := s!"{name}() argument {i + 1} is longer than argument{if i = 1 then " " else "s 1-"}{i}"
/-- The loop at `for (i = 1; ...)` (:1629-1648, :3336-3352): are the iterators behind the first one at their end too? -/
def longer (W : World O E S) (name : String) : List O → Nat → L E S (Option α)
  | [], _ => return none
  | it :: l, i => do
    match ← try_ (W.next it) with
    | .ok v => match v with
      | some _ => fail "ValueError" (longerText name i)
      | none => longer W name l (i + 1)
    | .error e => if W.isStop e = true then longer W name l (i + 1) else throwX (.out e)
/-- The iterator i is at its end (:1619-1650, :3324-3354) -/
def shortOf (W : World O E S) (name : String) (iters : List O) (i : Nat) : L E S (Option α) := if i ≠ 0 then fail "ValueError" (shorterText name i) else longer W name (iters.drop 1) 1
/-- Behind `check:` (:1612-1650, :3318-3354); i is the place of the iterator that gave NULL, e the exception that is set. -/
def strictCheck (W : World O E S) (name : String) (iters : List O) (i : Nat) (e : Option E) : L E S (Option α) :=
  match e with
  | some e => if W.isStop e = true then shortOf W name iters i else throwX (.out e)
  | none => shortOf W name iters i
/-- NULL from the iterator i: without strict it is given on as it is. -/
def gotNull (W : World O E S) (name : String) (strict : Bool) (iters : List O) (i : Nat) (e : Option E) : L E S (Option α) :=
  if strict = true then strictCheck W name iters i e else match e with | some e => throwX (.out e) | none => return none

/-- The iterators behind the first one are asked, up to the first that has an item. -/
def LongerAt (W : World O E S) (name : String) (y : Res E S (Option α)) : List O → Nat → S → Prop
  | [], _, s => y = (.ok none, s)
  | it :: l, i, s => NextOf W it s y (LongerAt W name y l (i + 1)) fun _ s =>
      (i = 1 → y = (.error (.new "ValueError" s!"{name}() argument 2 is longer than argument 1"), s)) ∧ (i ≠ 1 → y = (.error (.new "ValueError" s!"{name}() argument {i + 1} is longer than arguments 1-{i}"), s))
/-- The iterator i is at its end, where the i before it were not; strict is given. -/
def ShortAt (W : World O E S) (name : String) (iters : List O) (i : Nat) (s : S) (y : Res E S (Option α)) : Prop :=
  (i = 0 → LongerAt W name y (iters.drop 1) 1 s) ∧ (i = 1 → y = (.error (.new "ValueError" s!"{name}() argument 2 is shorter than argument 1"), s)) ∧
  (1 < i → y = (.error (.new "ValueError" s!"{name}() argument {i + 1} is shorter than arguments 1-{i}"), s))
/-- A NULL of the iterator i, with the exception e or without one -/
def NullAt (W : World O E S) (name : String) (strict : Bool) (iters : List O) (i : Nat) (e : Option E) (s : S) (y : Res E S (Option α)) : Prop :=
  (strict = false → (e = none → y = (.ok none, s)) ∧ ∀ x, e = some x → y = (.error (.out x), s)) ∧
  (strict = true → (∀ x, e = some x → W.isStop x = false → y = (.error (.out x), s)) ∧ ((∀ x, e = some x → W.isStop x = true) → ShortAt W name iters i s y))
theorem shorter1 {name : String} : shorterText name 1 = s!"{name}() argument 2 is shorter than argument 1" := by
  have h : "() argument 2 is shorter than argument 1" = "() argument " ++ ("2" ++ (" is shorter than argument" ++ (" " ++ "1"))) := by decide
  have h1 : Nat.repr 1 = "1" := by decide
  have h2 : Nat.repr 2 = "2" := by decide
  simp [shorterText, toStr, h, h1, h2, String.append_assoc]
theorem shorter2 {name : String} {i : Nat} (g : i ≠ 1) : shorterText name i = s!"{name}() argument {i + 1} is shorter than arguments 1-{i}" := by
  have h : " is shorter than arguments 1-" = " is shorter than argument" ++ "s 1-" := by decide
  simp [shorterText, toStr, h, g, String.append_assoc]
theorem longer1 {name : String} : longerText name 1 = s!"{name}() argument 2 is longer than argument 1" := by
  have h : "() argument 2 is longer than argument 1" = "() argument " ++ ("2" ++ (" is longer than argument" ++ (" " ++ "1"))) := by decide
  have h1 : Nat.repr 1 = "1" := by decide
  have h2 : Nat.repr 2 = "2" := by decide
  simp [longerText, toStr, h, h1, h2, String.append_assoc]
theorem longer2 {name : String} {i : Nat} (g : i ≠ 1) : longerText name i = s!"{name}() argument {i + 1} is longer than arguments 1-{i}" := by
  have h : " is longer than arguments 1-" = " is longer than argument" ++ "s 1-" := by decide
  simp [longerText, toStr, h, g, String.append_assoc]
theorem longer_iff {W : World O E S} {name} {y : Res E S (Option α)} : ∀ {l i s}, LongerAt W name y l i s ↔ Gives (longer W name l i) s y
  | [], _, _ => gives_pure
  | it :: l, i, s => by
    unfold LongerAt NextOf longer; refine try_iff (fun e s => ?_) fun v s => ?_ <;> dsimp only
    · exact if_iff longer_iff gives_throw
    · refine opt_two longer_iff fun _ => ?_
      rw [← gives_fail]; by_cases h : i = 1
      · subst h; rw [longer1]; simp
      · rw [longer2 h]; simp [h]
theorem short_iff {W : World O E S} {name iters i s} {y : Res E S (Option α)} : ShortAt W name iters i s y ↔ Gives (shortOf W name iters i) s y := by
  unfold ShortAt shortOf; rcases i with _ | _ | i
  · rw [ite_eq_right (by simp), ← longer_iff]; simp
  · rw [ite_eq_left (by simp), ← gives_fail]; simp [shorter1]
  · rw [ite_eq_left (by simp), ← gives_fail, shorter2 (by omega)]; simp
theorem null_iff {W : World O E S} {name strict iters i e s} {y : Res E S (Option α)} : NullAt W name strict iters i e s y ↔ Gives (gotNull W name strict iters i e) s y := by
  unfold NullAt gotNull strictCheck; cases strict <;> cases e with
  | none => first
    | (simp only [Bool.false_eq_true, ite_false, ← gives_pure]; simp; done)
    | (simp only [ite_true, ← short_iff]; simp)
  | some x => first
    | (simp only [Bool.false_eq_true, ite_false, ← gives_throw]; simp; done)
    | (simp only [ite_true]; rw [← if_iff short_iff gives_throw]; cases h : W.isStop x <;> simp [h])

/-- The items of all iterators, or the place of the first one that gave NULL -/
def pull (W : World O E S) : List O → Nat → List O → L E S (List O ⊕ Nat × Option E)
  | [], _, vals => return .inl vals
  | it :: l, i, vals => do
    match ← try_ (W.next it) with
    | .ok v => match v with
      | some x => pull W l (i + 1) (vals ++ [x])
      | none => return .inr (i, none)
    | .error e => return .inr (i, some e)
/-- map_next (:1571-1659): the items are kept on the C stack for up to 5 iterators and in memory for more, which nobody sees. -/
def mapNext (W : World O E S) (lz : MapO O) : L E S (Option O) := do
  match ← pull W lz.iters 0 [] with
  | .inl vals => do let r ← op (W.call lz.func vals []); return some r
  | .inr (i, e) => gotNull W "map" lz.strict lz.iters i e
/-- Each iterator is asked for one item, from the left; K holds of all items, N of the first NULL. -/
def PullAt (W : World O E S) (N : Nat → Option E → S → Prop) (K : List O → S → Prop) : List O → Nat → List O → S → Prop
  | [], _, vals, s => K vals s
  | it :: l, i, vals, s => Try (W.next it s) (fun e s => N i (some e) s) fun v s => Opt v (N i none s) fun x => PullAt W N K l (i + 1) (vals ++ [x]) s
def MapNextAt (W : World O E S) (lz : MapO O) (s : S) (y : Res E S (Option O)) : Prop :=
  PullAt W (fun i e s => NullAt W "map" lz.strict lz.iters i e s y) (fun vals s => Ask (W.call lz.func vals [] s) y fun r s => y = (.ok (some r), s)) lz.iters 0 [] s
theorem pull_iff {W : World O E S} {N : Nat → Option E → S → Prop} {K : List O → S → Prop} {k : List O ⊕ Nat × Option E → L E S β} {y} (h1 : ∀ l s, K l s ↔ Gives (k (.inl l)) s y) (h2 : ∀ i e s, N i e s ↔ Gives (k (.inr (i, e))) s y) :
    ∀ {l i v s}, PullAt W N K l i v s ↔ Gives (pull W l i v >>= k) s y
  | [], _, _, _ => by unfold PullAt pull; rw [pure_bind_iff]; exact h1 _ _
  | it :: l, i, v, s => by
    unfold PullAt pull; rw [bind_bind]; refine try_iff (fun e s => ?_) fun v s => ?_ <;> dsimp only
    · rw [pure_bind_iff]; exact h2 _ _ _
    · cases v with
      | none => rw [pure_bind_iff, ← h2]; exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩
      | some x => rw [← pull_iff h1 h2]; exact ⟨fun l => l.2 x rfl, fun l => ⟨nofun, fun _ e => by cases e; exact l⟩⟩
theorem mapNext_iff {W : World O E S} {lz s y} : MapNextAt W lz s y ↔ Gives (mapNext W lz) s y := by
  unfold MapNextAt mapNext; exact pull_iff (fun _ _ => by bl) fun _ _ _ => null_iff
/-! ### zip: the tuple that is used again -/
/-- The tuples that the interpreter holds, in the state: their members, whether there is more than one reference to one (`!_PyObject_IsUniquelyReferenced`), a new tuple of a size (PyTuple_New),
PyTuple_SET_ITEM, Py_INCREF and Py_DECREF. -/
structure Tuples (O S : Type) where
  get : Nat → S → List O
  shared : Nat → S → Bool
  new : Nat → S → Nat × S
  set : Nat → Nat → O → S → S
  hold : Nat → S → S
  drop : Nat → S → S
structure ZipO (O : Type) where
  ittuple : List O
  result : Nat
  strict : Bool
  deriving DecidableEq
def act (f : S → α × S) : L E S α := ⟨fun _ s => some (.ok (f s).1, (f s).2), fun _ h => h⟩
theorem act_iff' {f : S → α × S} {k : α → L E S β} {s y} {A : Prop} (h : A ↔ Gives (k (f s).1) (f s).2 y) : A ↔ Gives (act f >>= k) s y := h.trans (gives_of_run (r := (.ok (f s).1, (f s).2)) fun _ => rfl).symm
theorem act_iff {f : S → α × S} {k : α → L E S β} {s y} : Gives (act f >>= k) s y ↔ Gives (k (f s).1) (f s).2 y := gives_of_run (r := (.ok (f s).1, (f s).2)) fun _ => rfl
/-- zip_new (:3181-3245): the iterators, then a tuple of Nones -/
def zipNew (W : World O E S) (T : Tuples O S) (args : List O) (kw : Option (List (String × O))) : L E S (ZipO O) := do
  let strict ← parseStrict W "zip" kw
  let ittuple ← getIters W args
  let result ← act fun s => T.new args.length s
  let _ ← act fun s => ((), (List.range args.length).foldl (fun s i => T.set result i W.none s) s)
  return ⟨ittuple, result, strict⟩
def ZipNewAt (W : World O E S) (T : Tuples O S) (args : List O) (kw : Option (List (String × O))) (s : S) (y : Res E S (ZipO O)) : Prop :=
  StrictOf W "zip" kw s y fun b s => ItersOf W y (fun its s => y = (.ok ⟨its, (T.new args.length s).1, b⟩, (List.range args.length).foldl (fun u i => T.set (T.new args.length s).1 i W.none u) (T.new args.length s).2)) [] args s
/-- The loop over the iterators (:3286-3298, :3307-3318): each item goes into the tuple t at once. -/
def fill (W : World O E S) (T : Tuples O S) (t : Nat) : List O → Nat → L E S (Option (Nat × Option E))
  | [], _ => return none
  | it :: l, i => do
    match ← try_ (W.next it) with
    | .ok v => match v with
      | some x => do let _ ← act fun s => ((), T.set t i x s); fill W T t l (i + 1)
      | none => do let _ ← act fun s => ((), T.drop t s); return some (i, none)
    | .error e => do let _ ← act fun s => ((), T.drop t s); return some (i, some e)
/-- zip_next (:3267-3355) -/
def zipNext (W : World O E S) (T : Tuples O S) (lz : ZipO O) : L E S (Option Nat) := do
  if lz.ittuple.length = 0 then return none else do
    let sh ← act fun s => (T.shared lz.result s, s)
    let result ← act fun s => if sh = true then T.new lz.ittuple.length s else (lz.result, T.hold lz.result s)
    match ← fill W T result lz.ittuple 0 with
    | none => return some result
    | some (i, e) => gotNull W "zip" lz.strict lz.ittuple i e
/-- One item of each iterator goes into the tuple t, at its place. -/
def FillAt (W : World O E S) (T : Tuples O S) (t : Nat) (N : Nat → Option E → S → Prop) (K : S → Prop) : List O → Nat → S → Prop
  | [], _, s => K s
  | it :: l, i, s => Try (W.next it s) (fun e s => N i (some e) (T.drop t s)) fun v s => Opt v (N i none (T.drop t s)) fun x => FillAt W T t N K l (i + 1) (T.set t i x s)
/-- zip_next: the tuple of the zip object is used when nobody else has it, and is held while it is filled; else a new one is made. -/
def ZipNextAt (W : World O E S) (T : Tuples O S) (lz : ZipO O) (s : S) (y : Res E S (Option Nat)) : Prop :=
  (lz.ittuple = [] → y = (.ok none, s)) ∧ (lz.ittuple ≠ [] →
    (T.shared lz.result s = false → FillAt W T lz.result (fun i e s => NullAt W "zip" lz.strict lz.ittuple i e s y) (fun s => y = (.ok (some lz.result), s)) lz.ittuple 0 (T.hold lz.result s)) ∧
    (T.shared lz.result s = true → FillAt W T (T.new lz.ittuple.length s).1 (fun i e s => NullAt W "zip" lz.strict lz.ittuple i e s y) (fun u => y = (.ok (some (T.new lz.ittuple.length s).1), u)) lz.ittuple 0 (T.new lz.ittuple.length s).2))
theorem fill_iff {W : World O E S} {T : Tuples O S} {t} {N : Nat → Option E → S → Prop} {K : S → Prop} {k : Option (Nat × Option E) → L E S β} {y} (h1 : ∀ s, K s ↔ Gives (k none) s y) (h2 : ∀ i e s, N i e s ↔ Gives (k (some (i, e))) s y) :
    ∀ {l i s}, FillAt W T t N K l i s ↔ Gives (fill W T t l i >>= k) s y
  | [], _, _ => by unfold FillAt fill; rw [pure_bind_iff]; exact h1 _
  | it :: l, i, s => by
    unfold FillAt fill; rw [bind_bind]; refine try_iff (fun e s => ?_) fun v s => ?_ <;> dsimp only
    · rw [bind_bind]; refine act_iff' ?_; rw [pure_bind_iff]; exact h2 _ _ _
    · cases v with
      | none => dsimp only; rw [bind_bind]; refine act_iff' ?_; rw [pure_bind_iff, ← h2]; exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩
      | some x => dsimp only; rw [bind_bind]; refine act_iff' ?_; rw [← fill_iff h1 h2]; exact ⟨fun l => l.2 x rfl, fun l => ⟨nofun, fun _ e => by cases e; exact l⟩⟩
theorem zipNext_iff {W : World O E S} {T : Tuples O S} {lz s y} : ZipNextAt W T lz s y ↔ Gives (zipNext W T lz) s y := by
  unfold ZipNextAt zipNext
  by_cases h : lz.ittuple = []
  · rw [ite_eq_left (by rw [h]; rfl), ← gives_pure]; simp [h]
  · rw [ite_eq_right (by simpa using h)]
    refine act_iff' (act_iff' ?_)
    cases hs : T.shared lz.result s with
    | true =>
      dsimp only; simp only [ite_true]
      refine Iff.trans ⟨fun l => (l.2 h).2 trivial, fun l => ⟨fun q => absurd q h, fun _ => ⟨nofun, fun _ => l⟩⟩⟩ ?_
      refine fill_iff ?_ ?_
      · intro _; dsimp only; exact gives_pure
      · intro _ _ _; dsimp only; exact null_iff
    | false =>
      dsimp only; simp only [Bool.false_eq_true, ite_false]
      refine Iff.trans ⟨fun l => (l.2 h).1 trivial, fun l => ⟨fun q => absurd q h, fun _ => ⟨fun _ => l, nofun⟩⟩⟩ ?_
      refine fill_iff ?_ ?_
      · intro _; dsimp only; exact gives_pure
      · intro _ _ _; dsimp only; exact null_iff
theorem zipNew_iff {W : World O E S} {T : Tuples O S} {args kw s y} : ZipNewAt W T args kw s y ↔ Gives (zipNew W T args kw) s y := by
  unfold ZipNewAt zipNew; refine strict_iff fun b s => iters_iff fun r s => ?_
  rw [List.nil_append]; refine act_iff' (act_iff' ?_); dsimp only; exact gives_pure

/-! ### __reduce__ and __setstate__ -/
/-- The tuple of arguments in what __reduce__() gives: a new one, or the one that the object holds -/
inductive ArgsT (O : Type) | fresh (l : List O) | own (l : List O)
  deriving DecidableEq
def ArgsT.items : ArgsT O → List O | .fresh l => l | .own l => l
/-- A new tuple of the type, the arguments and, when it is there, the state -/
structure Reduced (O : Type) where
  type : O
  args : ArgsT O
  state : Option O
  deriving DecidableEq
/-- filter_reduce (:688-692); ty is Py_TYPE(lz) -/
def filterReduce (_ : World O E S) (ty : O) (lz : FilterO O) : Reduced O := ⟨ty, .fresh [lz.func, lz.it], none⟩
/-- One place of the new tuple after the other (:1671-1674) -/
def copyArgs (l d : List O) : List O := (List.range l.length).foldl (fun a i => match l[i]? with | some it => a ++ [it] | none => a) d
/-- map_reduce (:1662-1680): a new tuple of numargs + 1 places, the function first -/
def mapReduce (W : World O E S) (ty : O) (lz : MapO O) : Reduced O :=
  let args := copyArgs lz.iters [lz.func]
  if lz.strict = true then ⟨ty, .fresh args, some (W.ofBool true)⟩ else ⟨ty, .fresh args, none⟩
/-- zip_reduce (:3358-3366) -/
def zipReduce (W : World O E S) (ty : O) (lz : ZipO O) : Reduced O := if lz.strict = true then ⟨ty, .own lz.ittuple, some (W.ofBool true)⟩ else ⟨ty, .own lz.ittuple, none⟩
/-- map_setstate (:1685-1694) and zip_setstate (:3369-3378): what they answer or raise, and the object afterwards -/
def mapSetstate (W : World O E S) (lz : MapO O) (state : O) : L E S (Except E O × MapO O) := do
  match ← try_ (W.truth state) with | .error e => return (.error e, lz) | .ok strict => return (.ok W.none, { lz with strict := strict })
def zipSetstate (W : World O E S) (lz : ZipO O) (state : O) : L E S (Except E O × ZipO O) := do
  match ← try_ (W.truth state) with | .error e => return (.error e, lz) | .ok strict => return (.ok W.none, { lz with strict := strict })
end PyLean.CoreLibs.Blt
