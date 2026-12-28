import PyLean.TextLibs.Pdb.Loop

/-! The laws of Pdb/Loop.lean. Each `x_iff` says that the law leaves one result, that of the model. -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- A call, as a step -/
def World.ask (w : World) (fn : String) (args : List V) (s : S) (kw : List (T × V) := []) : R V := w.call ⟨cs fn, args, kw⟩ s
theorem ask_run (f a k) (w : World) (s) : call f a k w s = w.ask f a s k := rfl
/-- `self.x` is read: an AttributeError without it, else K holds of the value -/
def Get {β : Type} (s : S) (n : String) (c : String) (y : R β) (K : V → Prop) : Prop := (s.attrs (cs n) = none → y = (.error (noAttr (cs n) c), s)) ∧ ∀ v, s.attrs (cs n) = some v → K v
theorem get_iff {β : Type} {s : S} {n c} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : Get s n c y K ↔ y = Then (getA (cs n) c w s) k := by
  unfold Get getA
  cases hs : s.attrs (cs n) with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some v => exact ⟨fun l => (h v).1 (l.2 v rfl), fun l => ⟨fun q => (by cases q), fun _ q => (by cases q; exact (h v).2 l)⟩⟩
/-- The value is a text; other answers are outside, and the model marks them. -/
def IsText {β : Type} (v : V) (s : S) (y : R β) (K : T → Prop) : Prop := (∀ t, v = .str t → K t) ∧ ((∀ t, v ≠ .str t) → y = (.error badShape, s))
theorem isText_iff {β : Type} {v} {s : S} {y : R β} {K} {k : T → S → R β} {w} (h : ∀ t, K t ↔ y = k t s) : IsText v s y K ↔ y = Then (text v w s) k := by
  unfold IsText
  cases v with
  | str t => exact ⟨fun l => (h t).1 (l.1 t rfl), fun l => ⟨fun _ q => (by cases q; exact (h t).2 l), fun q => absurd rfl (q t)⟩⟩
  | _ => exact ⟨fun l => l.2 (fun _ q => by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
def IsNumber {β : Type} (v : V) (s : S) (y : R β) (K : Int → Prop) : Prop := (∀ t, v = .int t → K t) ∧ ((∀ t, v ≠ .int t) → y = (.error badShape, s))
theorem isNumber_iff {β : Type} {v} {s : S} {y : R β} {K} {k : Int → S → R β} {w} (h : ∀ t, K t ↔ y = k t s) : IsNumber v s y K ↔ y = Then (number v w s) k := by
  unfold IsNumber
  cases v with
  | int t => exact ⟨fun l => (h t).1 (l.1 t rfl), fun l => ⟨fun _ q => (by cases q; exact (h t).2 l), fun q => absurd rfl (q t)⟩⟩
  | _ => exact ⟨fun l => l.2 (fun _ q => by cases q), fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
def IsTriple {β : Type} (v : V) (s : S) (y : R β) (K : V → V → V → Prop) : Prop := (∀ a b c, v = V.list [a, b, c] → K a b c) ∧ ((∀ a b c, v ≠ V.list [a, b, c]) → y = (.error badShape, s))
theorem isTriple_iff {β : Type} {v} {s : S} {y : R β} {K} {k : V × V × V → S → R β} {w} (h : ∀ a b c, K a b c ↔ y = k (a, b, c) s) : IsTriple v s y K ↔ y = Then (triple v w s) k := by
  unfold IsTriple
  by_cases e : ∃ a b c, v = V.list [a, b, c]
  · obtain ⟨a, b, c, e⟩ := e; subst e
    exact ⟨fun l => (h a b c).1 (l.1 a b c rfl), fun l => ⟨fun _ _ _ q => (by cases q; exact (h a b c).2 l), fun q => absurd rfl (q a b c)⟩⟩
  · have e' : triple v w s = (.error badShape, s) := by
      unfold triple; split
      · exact absurd ⟨_, _, _, rfl⟩ e
      · rfl
    rw [e']
    exact ⟨fun l => l.2 fun a b c q => e ⟨a, b, c, q⟩, fun l => ⟨fun a b c q => absurd ⟨a, b, c, q⟩ e, fun _ => l⟩⟩

/-! ### Attributes for the time of a with statement -/
def names (l : List (T × V)) : List T := l.map (·.1)
/-- The attributes with new values for some names -/
def over (l : List (T × V)) (a : T → Option V) : T → Option V := fun n => match l.lookup n with | some v => some v | none => a n
/-- What a with statement over l gives: when all the attributes are there, the body runs with the new values, and whatever it does or raises, these attributes, and no others, are the old ones behind it. When one is not there, it is an AttributeError, the body does not run, and those before it keep the new values. -/
def Swapped (l : List (T × V)) (body : M V) (w : World) (s : S) (y : R V) : Prop :=
  ((∀ n ∈ names l, s.attrs n ≠ none) → ∀ r s1, body w { s with attrs := over l s.attrs } = (r, s1) → y = (r, { s1 with attrs := fun n => if n ∈ names l then s.attrs n else s1.attrs n })) ∧
  ∀ a n v b, l = a ++ (n, v) :: b → (∀ m ∈ names a, s.attrs m ≠ none) → s.attrs n = none → y = (.error (noAttr n), { s with attrs := over a s.attrs })
def ReplaceLaw (p : List (T × V) → M V → M V) : Prop := ∀ l body w s, (names l).Nodup → Swapped l body w s (p l body w s)
theorem put_not {l : List (T × V)} : ∀ {s : S} {n}, n ∉ names l → (s.put l).attrs n = s.attrs n := by
  induction l with
  | nil => intro s n _; rfl
  | cons x l ih =>
    intro s n h
    have h : n ≠ x.1 ∧ n ∉ names l := by simpa [names] using h
    show ((s.put [x]).put l).attrs n = _
    rw [ih h.2]; show (if n = x.1 then some x.2 else s.attrs n) = _; rw [if_neg h.1]
theorem put_over {l : List (T × V)} : ∀ {s : S}, (names l).Nodup → s.put l = { s with attrs := over l s.attrs } := by
  induction l with
  | nil => intro s _; rfl
  | cons x l ih =>
    intro s h
    have h : x.1 ∉ names l ∧ (names l).Nodup := by simpa [names] using h
    show (s.put [x]).put l = _
    rw [ih h.2]
    show ({ log := s.log, attrs := over l (s.put [x]).attrs } : S) = _
    congr 1; funext n
    unfold over
    rw [List.lookup_cons]
    by_cases e : n = x.1
    · subst e
      have hn : l.lookup x.1 = none := List.lookup_eq_none_iff.2 fun p hp => by
        simp only [bne_iff_ne, ne_eq]; intro q; exact h.1 (by rw [q]; exact List.mem_map_of_mem hp)
      rw [hn]; simp [S.put]
    · have : (n == x.1) = false := by simpa using e
      rw [this]; simp only; cases l.lookup n <;> simp [S.put, e]
theorem swapIn_ok : ∀ (l : List (T × V)) old w s, (names l).Nodup → (∀ n ∈ names l, s.attrs n ≠ none) → swapIn l old w s = (.ok (old ++ l.map fun x => (x.1, (s.attrs x.1).getD .none)), s.put l)
  | [], old, w, s, _, _ => by simp [swapIn, pure_run, S.put]
  | (n, v) :: r, old, w, s, h, k => by
    have h : n ∉ names r ∧ (names r).Nodup := by simpa [names] using h
    have k : s.attrs n ≠ none ∧ ∀ m ∈ names r, s.attrs m ≠ none := by simpa [names] using k
    obtain ⟨u, hu⟩ : ∃ u, s.attrs n = some u := Option.ne_none_iff_exists'.1 k.1
    have g : ∀ m ∈ names r, (s.put [(n, v)]).attrs m = s.attrs m := fun m hm => put_not (by simp [names]; intro q; subst q; exact h.1 hm)
    unfold swapIn
    simp only [bind_run, getA, hu, then_ok]
    rw [swapIn_ok r _ w _ h.2 fun m hm => by rw [g m hm]; exact k.2 m hm]
    have e : (r.map fun x => (x.1, ((s.put [(n, v)]).attrs x.1).getD .none)) = r.map fun x => (x.1, (s.attrs x.1).getD .none) := List.map_congr_left fun x hx => by rw [g x.1 (List.mem_map_of_mem hx)]
    rw [e]
    simp only [List.map_cons, hu, Option.getD_some, List.append_assoc, List.singleton_append]
    rfl
theorem swapIn_no : ∀ (a : List (T × V)) n v b old w s, (names (a ++ (n, v) :: b)).Nodup → (∀ m ∈ names a, s.attrs m ≠ none) → s.attrs n = none → swapIn (a ++ (n, v) :: b) old w s = (.error (noAttr n), s.put a)
  | [], n, v, b, old, w, s, _, _, e => by simp only [List.nil_append, swapIn, bind_run, getA, e, then_error]; rfl
  | (m, u) :: a, n, v, b, old, w, s, h, k, e => by
    have h : m ∉ names (a ++ (n, v) :: b) ∧ (names (a ++ (n, v) :: b)).Nodup := by simpa [names] using h
    have k : s.attrs m ≠ none ∧ ∀ m ∈ names a, s.attrs m ≠ none := by simpa [names] using k
    obtain ⟨x, hx⟩ : ∃ x, s.attrs m = some x := Option.ne_none_iff_exists'.1 k.1
    have g : ∀ i ∈ names (a ++ (n, v) :: b), (s.put [(m, u)]).attrs i = s.attrs i := fun i hi => put_not (by simp [names]; intro q; subst q; exact h.1 hi)
    simp only [List.cons_append, swapIn, bind_run, getA, hx, then_ok]
    rw [swapIn_no a n v b _ w _ h.2 (fun i hi => by rw [g i (by simp [names] at hi ⊢; exact .inl hi)]; exact k.2 i hi) (by rw [g n (by simp [names])]; exact e)]
    rfl
theorem replace_ok (l body w s) (h : (names l).Nodup) (k : ∀ n ∈ names l, s.attrs n ≠ none) (r s1) (e : body w { s with attrs := over l s.attrs } = (r, s1)) :
    replaceAttribute l body w s = (r, { s1 with attrs := fun n => if n ∈ names l then s.attrs n else s1.attrs n }) := by
  unfold replaceAttribute
  simp only [bind_run, swapIn_ok l [] w s h k, then_ok, finally_, put_over h, e, List.nil_append]
  have hn : names (l.map fun x => (x.1, (s.attrs x.1).getD .none)) = names l := by simp [names, Function.comp_def]
  rw [put_over (by rw [hn]; exact h)]
  congr 2; funext n
  unfold over
  by_cases c : n ∈ names l
  · rw [if_pos c]
    have : (l.map fun x => (x.1, (s.attrs x.1).getD .none)).lookup n = some ((s.attrs n).getD .none) := by
      clear h k e hn
      induction l with
      | nil => simp [names] at c
      | cons x l ih =>
        rw [List.map_cons, List.lookup_cons]
        by_cases q : n = x.1
        · subst q; simp
        · have : (n == x.1) = false := by simpa using q
          rw [this]; exact ih (by simpa [names, q] using c)
    rw [this]
    cases hs : s.attrs n with | none => exact absurd hs (k n c) | some u => rfl
  · rw [if_neg c]
    have : (l.map fun x => (x.1, (s.attrs x.1).getD .none)).lookup n = none := List.lookup_eq_none_iff.2 fun p hp => by
      simp only [bne_iff_ne, ne_eq]; intro q; exact c (by rw [q, ← hn]; exact List.mem_map_of_mem hp)
    rw [this]
theorem replace_no (l body w s) (h : (names l).Nodup) (a n v b) (e : l = a ++ (n, v) :: b) (k : ∀ m ∈ names a, s.attrs m ≠ none) (e1 : s.attrs n = none) :
    replaceAttribute l body w s = (.error (noAttr n), { s with attrs := over a s.attrs }) := by
  subst e
  unfold replaceAttribute
  rw [bind_run, swapIn_no a n v b [] w s h k e1, then_error, put_over (by simp only [names, List.map_append] at h ⊢; exact (List.nodup_append.1 h).1)]
theorem replace_proven : ReplaceLaw replaceAttribute := fun l body w s h => ⟨fun k r s1 e => replace_ok l body w s h k r s1 e, fun a n v b e k e1 => replace_no l body w s h a n v b e k e1⟩
theorem swapped_one {l body w s y} (h : (names l).Nodup) (k : Swapped l body w s y) : y = replaceAttribute l body w s := by
  by_cases c : ∀ n ∈ names l, s.attrs n ≠ none
  · rw [k.1 c _ _ rfl, replace_ok l body w s h c _ _ rfl]
  · have : ∃ a x b, l = a ++ x :: b ∧ (∀ m ∈ names a, s.attrs m ≠ none) ∧ s.attrs x.1 = none := by
      clear h k
      induction l with
      | nil => exact absurd (by simp [names]) c
      | cons x l ih =>
        by_cases q : s.attrs x.1 = none
        · exact ⟨[], x, l, rfl, by simp [names], q⟩
        · obtain ⟨a, z, b, e, h1, h2⟩ := ih fun k => c (by simpa [names, q] using k)
          exact ⟨x :: a, z, b, by rw [e]; rfl, by simpa [names, q] using h1, h2⟩
    obtain ⟨a, ⟨n, v⟩, b, e, h1, h2⟩ := this
    rw [k.2 a n v b e h1 h2, replace_no l body w s h a n v b e h1 h2]
theorem replace_only {p} (L : ReplaceLaw p) (l body w s) (h : (names l).Nodup) : p l body w s = replaceAttribute l body w s := swapped_one h (L l body w s h)

/-- `_maybe_use_pyrepl_as_stdin`: without pyrepl_input the body as it is; else stdin, use_rawinput and prompt are pyrepl_input, False and '' for its time. -/
def Input (body : M V) (w : World) (s : S) (y : R V) : Prop := Get s "self.pyrepl_input" "Pdb" y fun v =>
  (v = .none → y = body w s) ∧ (¬v = .none → Swapped [(cs "self.stdin", v), (cs "self.use_rawinput", .bool false), (cs "self.prompt", .str [])] body w s y)
theorem replInput_nodup (v) : (names (replInput v)).Nodup := by show [cs "self.stdin", cs "self.use_rawinput", cs "self.prompt"].Nodup; decide +kernel
theorem input_iff {body w s y} : Input body w s y ↔ y = maybePyrepl body w s := by
  unfold maybePyrepl; rw [bind_run]
  refine get_iff fun v => ?_
  rw [ite_run]
  exact if_iff Iff.rfl ⟨swapped_one (replInput_nodup v), fun h => by rw [h]; exact replace_proven _ _ _ _ (replInput_nodup v)⟩
def MaybeLaw (p : M V → M V) : Prop := ∀ body w s, Input body w s (p body w s)
theorem maybe_proven : MaybeLaw maybePyrepl := fun _ _ _ => input_iff.2 rfl
theorem maybe_only {p} (L : MaybeLaw p) : p = maybePyrepl := by funext b w s; exact input_iff.1 (L b w s)

/-! ### The loop -/
/-- `_cmdloop`, turn by turn: allow_kbdint is True while self.cmdloop runs, with the input of `_maybe_use_pyrepl_as_stdin`. When cmdloop ends, allow_kbdint is False and the loop is over. A KeyboardInterrupt, or an exception of a class below it, is told, and there is another turn; any other exception goes on, and so does what message raises. -/
inductive Loops (w : World) : S → R V → Prop
  | ended {s v s1} : Input (call "self.cmdloop") w (s.put [(cs "self.allow_kbdint", .bool true)]) (.ok v, s1) → Loops w s (.ok .none, s1.put [(cs "self.allow_kbdint", .bool false)])
  | other {s e s1} : Input (call "self.cmdloop") w (s.put [(cs "self.allow_kbdint", .bool true)]) (.error e, s1) → e.is "KeyboardInterrupt" = false → Loops w s (.error e, s1)
  | mute {s e s1 e2 s2} : Input (call "self.cmdloop") w (s.put [(cs "self.allow_kbdint", .bool true)]) (.error e, s1) → e.is "KeyboardInterrupt" = true → w.ask "self.message" [st "--KeyboardInterrupt--"] s1 = (.error e2, s2) → Loops w s (.error e2, s2)
  | again {s e s1 v s2 y} : Input (call "self.cmdloop") w (s.put [(cs "self.allow_kbdint", .bool true)]) (.error e, s1) → e.is "KeyboardInterrupt" = true → w.ask "self.message" [st "--KeyboardInterrupt--"] s1 = (.ok v, s2) → Loops w s2 y → Loops w s y
/-- p has a bound n for the turns: the result of the loop is that for every bound that is large enough, and what p gives, but for the end of its fuel, is the result of the loop. -/
def CmdloopLaw (p : Nat → M V) : Prop := (∀ w s y, Loops w s y → ∃ n, ∀ m, n ≤ m → p m w s = y) ∧ ∀ n w s, (p n w s).1 ≠ .error fuelX → Loops w s (p n w s)
theorem turn_eq (n w s) : cmdloopP (n + 1) w s = match maybePyrepl (call "self.cmdloop") w (s.put [(cs "self.allow_kbdint", .bool true)]) with
    | (.ok _, s1) => (.ok .none, s1.put [(cs "self.allow_kbdint", .bool false)])
    | (.error e, s1) => if e.is "KeyboardInterrupt" = true then (match w.ask "self.message" [st "--KeyboardInterrupt--"] s1 with | (.ok _, s2) => cmdloopP n w s2 | (.error e2, s2) => (.error e2, s2)) else (.error e, s1) := by
  conv => lhs; unfold cmdloopP
  simp only [bind_run, try_run, set_run, then_ok, pure_run]
  rcases maybePyrepl (call "self.cmdloop") w _ with ⟨e | v, s1⟩
  · simp only [then_error, Else, List.any_cons, List.any_nil, Bool.or_false]
    by_cases h : e.is "KeyboardInterrupt" = true
    · simp only [if_pos h, ask_run]
      rcases w.ask "self.message" [st "--KeyboardInterrupt--"] s1 with ⟨e2 | v, s2⟩ <;> simp [then_ok, then_error, ite_run]
    · simp only [if_neg h, then_error]
  · simp [then_ok, Else, ite_run, pure_run]
theorem cmdloop_proven : CmdloopLaw cmdloopP := by
  constructor
  · intro w s y h
    induction h with
    | ended h => refine ⟨1, fun m hm => ?_⟩; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; rw [turn_eq, ← input_iff.1 h]
    | other h k => refine ⟨1, fun m hm => ?_⟩; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; rw [turn_eq, ← input_iff.1 h]; simp [k]
    | mute h k h1 => refine ⟨1, fun m hm => ?_⟩; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; rw [turn_eq, ← input_iff.1 h]; simp [k, h1]
    | again h k h1 _ ih =>
      obtain ⟨n, ih⟩ := ih
      refine ⟨n + 1, fun m hm => ?_⟩; obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [turn_eq, ← input_iff.1 h]; simp only [k, if_true, h1]; exact ih m (by omega)
  · intro n
    induction n with
    | zero => intro w s h; exact absurd rfl h
    | succ n ih =>
      intro w s h
      rw [turn_eq] at h ⊢
      rcases hc : maybePyrepl (call "self.cmdloop") w (s.put [(cs "self.allow_kbdint", .bool true)]) with ⟨e | v, s1⟩
      · rw [hc] at h; simp only at h ⊢
        by_cases k : e.is "KeyboardInterrupt" = true
        · rw [if_pos k] at h ⊢
          rcases h1 : w.ask "self.message" [st "--KeyboardInterrupt--"] s1 with ⟨e2 | v, s2⟩
          · exact .mute (input_iff.2 hc.symm) k h1
          · rw [h1] at h; exact .again (input_iff.2 hc.symm) k h1 (ih w s2 h)
        · rw [if_neg k]; exact .other (input_iff.2 hc.symm) (by simpa using k)
      · exact .ended (input_iff.2 hc.symm)
/-- A loop that ends has one result. -/
theorem loops_one {w s y z} (h : Loops w s y) (k : Loops w s z) : y = z := by
  obtain ⟨n, h⟩ := cmdloop_proven.1 w s y h; obtain ⟨m, k⟩ := cmdloop_proven.1 w s z k
  rw [← h (n + m) (by omega), k (n + m) (by omega)]
theorem cmdloop_only {p} (L : CmdloopLaw p) (n w s) (h : (p n w s).1 ≠ .error fuelX) : ∃ m, cmdloopP m w s = p n w s := by
  obtain ⟨m, k⟩ := cmdloop_proven.1 w s _ (L.2 n w s h); exact ⟨m, k m (Nat.le_refl _)⟩
end PyLean.TextLibs.Pdb.Out
