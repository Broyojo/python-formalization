import PyLean.TextLibs.Rt.LogErr

/-! `basicConfig` (Lib/logging/__init__.py:2017-2153) on an actual root logger and actual keyword arguments -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Bc

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Rt.Li (E get get_none Out1 out_bad once)

/-- A value: None, a bool, an int, a text, a list of handlers by their numbers, any other object (true) -/
inductive V
  | none
  | b (v : Bool)
  | i (v : Int)
  | s (v : T)
  | hs (v : List Nat)
  | o (n : Nat)
  deriving DecidableEq, Repr
def V.truth : V → Bool
  | .none => false
  | .b v => v
  | .i v => v ≠ 0
  | .s v => v ≠ []
  | .hs v => v ≠ []
  | .o _ => true
/-- A formatter: one that was there, or `Formatter(fs, dfs, style)` -/
inductive F
  | given (v : V)
  | new (fs dfs style : V)
  deriving DecidableEq, Repr
/-- What a handler is: one that was there, `FileHandler(filename, mode, encoding=, errors=)` or `StreamHandler(stream)` -/
inductive K
  | there
  | file (name mode encoding errors : V)
  | stream (v : V)
  deriving DecidableEq, Repr
structure Hn where
  kind : K := .there
  fmt : Option F := none
  closed : Bool := false
  deriving DecidableEq, Repr
/-- The root logger (its level and its handlers), all handlers by their numbers, and the number of the next one -/
structure S where
  level : Int
  hands : List Nat
  tab : Nat → Hn
  top : Nat
/-- What is outside: `'b' in mode`, `io.text_encoding`, the opening of the file, the check of the format by Formatter, `_checkLevel` -/
structure W where
  hasB : V → Except E Bool
  enc : V → V
  opens : V → V → V → V → Except E Unit
  fmt : V → V → V → Except E Unit
  level : V → Except E Int

abbrev Kw := List (T × V)
def del (k : T) (d : Kw) : Kw := d.filter fun p => p.1 ≠ k
/-- `kwargs.pop(k, d)` -/
def pop (k : T) (d : V) (kw : Kw) : V × Kw := ((get k kw).getD d, del k kw)
def has (k : T) (kw : Kw) : Bool := (get k kw).isSome
def ve (t : T) : E := ⟨"ValueError", t⟩
/-- `_STYLES[style][1]` for a style that is known -/
def styleOf : V → Option T
  | .s t => if t = cs "%" then some (cs "%(levelname)s:%(name)s:%(message)s") else if t = cs "{" then some (cs "{levelname}:{name}:{message}") else if t = cs "$" then some (cs "${levelname}:${name}:${message}") else none
  | _ => none
def S.set (s : S) (h : Nat) (f : Hn → Hn) : S := { s with tab := fun j => if j = h then f (s.tab j) else s.tab j }
def isF (x : Option F) : Bool := match x with | none => false | some (.given .none) => false | _ => true
/-- `for h in handlers: ...` (:2137-2140) -/
def hang (f : F) : List Nat → S → S
  | [], s => s
  | h :: r, s =>
    let s := if (s.tab h).fmt = none then s.set h fun x => { x with fmt := some f } else s
    hang f r (if h ∈ s.hands then s else { s with hands := s.hands ++ [h] })
def names (l : Kw) : T := (cs ", ").intercalate (l.map (·.1))
abbrev R := Except E Unit × S
/-- `level = kwargs.pop("level", None)` to the end (:2141-2146) -/
def ends (w : W) (kw : Kw) (s : S) : R :=
  let (level, kw) := pop (cs "level") .none kw
  let r : R := if level ≠ .none then (match w.level level with | .ok n => (.ok (), { s with level := n }) | .error e => (.error e, s)) else (.ok (), s)
  match r with
  | (.error e, s) => (.error e, s)
  | (.ok (), s) => if kw ≠ [] then (.error (ve (cs "Unrecognised argument(s): " ++ names kw)), s) else (.ok (), s)
/-- `fmt = kwargs.pop("formatter", None)` and on (:2121-2140) -/
def formats (w : W) (l : List Nat) (kw : Kw) (s : S) : R :=
  let (fmt, kw) := pop (cs "formatter") .none kw
  if fmt = .none then
    let (dfs, kw) := pop (cs "datefmt") .none kw
    let (style, kw) := pop (cs "style") (.s (cs "%")) kw
    match styleOf style with
    | none => (.error (ve (cs "Style must be one of: %,{,$")), s)
    | some d =>
      let (fs, kw) := pop (cs "format") (.s d) kw
      match w.fmt fs dfs style with
      | .error e => (.error e, s)
      | .ok () => ends w kw (hang (.new fs dfs style) l s)
  else
    match [cs "datefmt", cs "format", cs "style"].find? fun k => has k kw with
    | some k => (.error (ve (cs "'" ++ k ++ cs "' should not be specified together with 'formatter'")), s)
    | none => ends w kw (hang (.given fmt) l s)
def add (k : K) (s : S) : Nat × S := (s.top, { s with tab := fun j => if j = s.top then { kind := k } else s.tab j, top := s.top + 1 })
def clash1 : E := ve (cs "'stream' and 'filename' should not be specified together")
def clash2 : E := ve (cs "'stream' or 'filename' should not be specified together with 'handlers'")
def basicConfig (w : W) (kw : Kw) (s : S) : R :=
  let (force, kw) := pop (cs "force") (.b false) kw
  let (encoding, kw) := pop (cs "encoding") .none kw
  let (errors, kw) := pop (cs "errors") (.s (cs "backslashreplace")) kw
  let s := if force.truth = true then s.hands.foldl (fun s h => ({ s with hands := s.hands.erase h } : S).set h fun x => { x with closed := true }) s else s
  if s.hands.length = 0 then
    let (handlers, kw) := pop (cs "handlers") .none kw
    if handlers = .none then
      if has (cs "stream") kw = true ∧ has (cs "filename") kw = true then (.error clash1, s) else
      let (filename, kw) := pop (cs "filename") .none kw
      let (mode, kw) := pop (cs "filemode") (.s (cs "a")) kw
      if filename.truth = true then
        match w.hasB mode with
        | .error e => (.error e, s)
        | .ok b =>
          let errors := if b = true then .none else errors
          let encoding := if b = true then encoding else w.enc encoding
          match w.opens filename mode encoding errors with
          | .error e => (.error e, s)
          | .ok () => let (h, s) := add (.file filename mode encoding errors) s; formats w [h] kw s
      else
        let (stream, kw) := pop (cs "stream") .none kw
        let (h, s) := add (.stream stream) s
        formats w [h] kw s
    else
      if has (cs "stream") kw = true ∨ has (cs "filename") kw = true then (.error clash2, s) else
      formats w (match handlers with | .hs l => l | _ => []) kw s
  else (.ok (), s)

/-! ### What it does -/
/-- The argument k, or its default -/
def arg (kw : Kw) (k : String) (d : V) : V := (get (cs k) kw).getD d
def given (kw : Kw) : Prop := arg kw "handlers" .none ≠ .none
instance (kw : Kw) : Decidable (given kw) := by unfold given; infer_instance
def fname (kw : Kw) : V := arg kw "filename" .none
def fmode (kw : Kw) : V := arg kw "filemode" (.s (cs "a"))
/-- encoding and errors as the FileHandler gets them, b for a binary mode -/
def fenc (w : W) (kw : Kw) (b : Bool) : V := if b then arg kw "encoding" .none else w.enc (arg kw "encoding" .none)
def ferr (kw : Kw) (b : Bool) : V := if b then .none else arg kw "errors" (.s (cs "backslashreplace"))
def style (kw : Kw) : V := arg kw "style" (.s (cs "%"))
/-- 1. Arguments that exclude each other -/
def clashE (kw : Kw) : List E :=
  if given kw then (if has (cs "stream") kw = true ∨ has (cs "filename") kw = true then [clash2] else []) else if has (cs "stream") kw = true ∧ has (cs "filename") kw = true then [clash1] else []
/-- 2. The file, if one is asked for -/
def fileE (w : W) (kw : Kw) : List E := if given kw ∨ (fname kw).truth = false then [] else match w.hasB (fmode kw) with
  | .error e => [e]
  | .ok b => Li.bad (w.opens (fname kw) (fmode kw) (fenc w kw b) (ferr kw b))
/-- 3. The formatter -/
def fmtE (w : W) (kw : Kw) : List E :=
  if arg kw "formatter" .none = .none then (match styleOf (style kw) with
    | none => [ve (cs "Style must be one of: %,{,$")]
    | some d => Li.bad (w.fmt (arg kw "format" (.s d)) (arg kw "datefmt" .none) (style kw)))
  else (([cs "datefmt", cs "format", cs "style"].filter fun k => has k kw).map fun k => ve (cs "'" ++ k ++ cs "' should not be specified together with 'formatter'")).take 1
/-- 4. The level, 5. arguments with other names; filemode is one of them if handlers are given -/
def levelE (w : W) (kw : Kw) : List E := if arg kw "level" .none = .none then [] else Li.bad (w.level (arg kw "level" .none))
def known : List T := [cs "force", cs "encoding", cs "errors", cs "handlers", cs "stream", cs "filename", cs "formatter", cs "datefmt", cs "style", cs "format", cs "level"]
def others (kw : Kw) : Kw := kw.filter fun p => p.1 ∉ known ∧ (p.1 = cs "filemode" → given kw)
def otherE (kw : Kw) : List E := if others kw = [] then [] else [ve (cs "Unrecognised argument(s): " ++ names (others kw))]
/-- The formatter for the handlers that have none -/
def fmtV (kw : Kw) : F := if arg kw "formatter" .none = .none then .new (arg kw "format" (.s ((styleOf (style kw)).getD []))) (arg kw "datefmt" .none) (style kw) else .given (arg kw "formatter" .none)
/-- With force the handlers of the root are out and closed. -/
def cleared (kw : Kw) (s : S) : S := if (arg kw "force" (.b false)).truth = true then { s with hands := [], tab := fun j => if j ∈ s.hands then { s.tab j with closed := true } else s.tab j } else s
/-- The handler that is made without handlers -/
def newK (w : W) (kw : Kw) : K := if (fname kw).truth = true then (match w.hasB (fmode kw) with | .ok b => .file (fname kw) (fmode kw) (fenc w kw b) (ferr kw b) | .error _ => .there) else .stream (arg kw "stream" .none)
def withNew (w : W) (kw : Kw) (s : S) : S := if given kw then s else (add (newK w kw) s).2
def hung (kw : Kw) (s : S) : List Nat := match arg kw "handlers" .none with | .none => [s.top] | .hs l => l | _ => []
abbrev Fn := W → Kw → S → R
/-- `basicConfig(**kw)`. If the root has handlers and force is not true, nothing happens, whatever the other arguments are. Else the handlers of the root go (force), and the first thing that is wrong, in the order 1 to 5, is raised; if nothing is, None is returned. The handlers are in the root if 1 to 3 are right, and the level is set if 4 is right too, also when 5 is raised then. -/
def BasicLaw (f : Fn) : Prop := ∀ (w : W) (kw : Kw) (s : S), (kw.map (·.1)).Nodup →
  (s.hands ≠ [] → (arg kw "force" (.b false)).truth = false → f w kw s = (.ok (), s)) ∧
  (s.hands = [] ∨ (arg kw "force" (.b false)).truth = true →
    (∀ e, (f w kw s).1 = .error e ↔ (clashE kw ++ fileE w kw ++ fmtE w kw ++ levelE w kw ++ otherE kw).head? = some e) ∧
    (clashE kw ++ fileE w kw ≠ [] → (f w kw s).2 = cleared kw s) ∧
    (clashE kw ++ fileE w kw = [] → fmtE w kw ≠ [] → (f w kw s).2 = withNew w kw (cleared kw s)) ∧
    (clashE kw ++ fileE w kw ++ fmtE w kw = [] → (f w kw s).2 =
      { level := match (if arg kw "level" .none = .none then none else (w.level (arg kw "level" .none)).toOption) with | some n => n | none => s.level
        hands := once (hung kw s)
        tab := fun j => let x := (withNew w kw (cleared kw s)).tab j; if j ∈ hung kw s ∧ x.fmt = none then { x with fmt := some (fmtV kw) } else x
        top := (withNew w kw (cleared kw s)).top }))

/-! ### Proof -/
theorem get_filter (k : T) (p : T → Bool) (l : Kw) : get k (l.filter fun x => p x.1) = if p k = true then get k l else none := by
  induction l with
  | nil => simp [Li.get]
  | cons x r ih =>
    obtain ⟨m, v⟩ := x
    by_cases hp : p m = true
    · rw [List.filter_cons_of_pos (by simpa using hp)]; simp only [Li.get, ih]
      by_cases e : m = k
      · subst e; simp [hp]
      · simp [e]
    · rw [List.filter_cons_of_neg (by simpa using hp), ih]; simp only [Li.get]
      by_cases e : m = k
      · subst e; simp [hp]
      · simp [e]
theorem get_del (k k' : T) (l : Kw) : get k (del k' l) = if k = k' then none else get k l := by
  have := get_filter k (fun x => x ≠ k') l
  unfold del; rw [this]; by_cases e : k = k' <;> simp [e]
theorem has_iff (k : T) (l : Kw) : has k l = true ↔ k ∈ l.map (·.1) := by
  unfold has; rw [← Li.get_some k l, Option.isSome_iff_exists]
theorem hang_eq (f : F) (l : List Nat) (s : S) : hang f l s = { s with
    hands := l.foldl (fun a h => if h ∈ a then a else a ++ [h]) s.hands, tab := fun j => if j ∈ l ∧ (s.tab j).fmt = none then { s.tab j with fmt := some f } else s.tab j } := by
  induction l generalizing s with
  | nil => simp [hang]
  | cons h r ih =>
    unfold hang; dsimp only; rw [ih]
    have t1 : ∀ s' : S, (if h ∈ s'.hands then s' else { s' with hands := s'.hands ++ [h] }) = { s' with hands := if h ∈ s'.hands then s'.hands else s'.hands ++ [h] } := fun s' => by split <;> rfl
    rw [t1]; dsimp only
    by_cases c : (s.tab h).fmt = none
    · simp only [if_pos c, S.set, List.foldl_cons, S.mk.injEq, true_and, and_true]
      funext j
      by_cases e : j = h
      · subst e; simp [c]
      · simp [e]
    · simp only [if_neg c, List.foldl_cons, S.mk.injEq, true_and, and_true]
      funext j
      by_cases e : j = h
      · subst e; simp [c]
      · simp [e]
theorem out_force (l : List Nat) (s : S) : l.foldl (fun s h => ({ s with hands := s.hands.erase h } : S).set h fun x => { x with closed := true }) s =
    { s with hands := l.foldl List.erase s.hands, tab := fun j => if j ∈ l then { s.tab j with closed := true } else s.tab j } := by
  induction l generalizing s with
  | nil => simp
  | cons h r ih =>
    rw [List.foldl_cons, ih]
    simp only [S.set, List.foldl_cons, S.mk.injEq, true_and, and_true]
    funext j
    by_cases e : j = h
    · subst e; by_cases i : j ∈ r <;> simp [i]
    · simp [e]
theorem erase_self (l : List Nat) : l.foldl List.erase l = [] := by
  induction l with
  | nil => rfl
  | cons h r ih => rw [List.foldl_cons, List.erase_cons_head]; exact ih
theorem force_eq (kw : Kw) (s : S) : (if (arg kw "force" (.b false)).truth = true then s.hands.foldl (fun s h => ({ s with hands := s.hands.erase h } : S).set h fun x => { x with closed := true }) s else s) = cleared kw s := by
  unfold cleared; split
  · rw [out_force, erase_self]
  · rfl
theorem out_or (a b : List E) {x : Except E α} (h1 : a ≠ [] → Out1 x a) (h2 : a = [] → Out1 x b) : Out1 x (a ++ b) := by
  cases a with
  | nil => exact h2 rfl
  | cons e r => exact h1 (by simp)
def levelV (w : W) (kw : Kw) (s : S) : Int := match (if arg kw "level" .none = .none then none else (w.level (arg kw "level" .none)).toOption) with | some n => n | none => s.level
theorem ends_ok (w : W) (kw kw' : Kw) (s : S) (h1 : get (cs "level") kw' = get (cs "level") kw) (h2 : del (cs "level") kw' = others kw) :
    Out1 (ends w kw' s).1 (levelE w kw ++ otherE kw) ∧ (ends w kw' s).2 = { s with level := levelV w kw s } := by
  unfold ends pop; dsimp only; rw [h1, h2]
  show Out1 (Prod.fst (match (if arg kw "level" .none ≠ .none then _ else _ : R) with | (.error e, s) => _ | (.ok (), s) => _)) _ ∧ _
  unfold levelE levelV otherE
  by_cases c : arg kw "level" .none = .none
  · have c' : (get (cs "level") kw).getD V.none = .none := c
    simp only [c, c', ne_eq, not_true_eq_false, if_false, if_true, List.nil_append]
    by_cases o : others kw = []
    · simp only [o, not_true_eq_false, if_false, if_true]; exact ⟨⟨_, rfl⟩, by first | trivial | rfl⟩
    · simp only [o, not_false_eq_true, if_false, if_true]; exact ⟨rfl, by first | trivial | rfl⟩
  · have c' : ¬ (get (cs "level") kw).getD V.none = .none := c
    simp only [c, c', ne_eq, not_false_eq_true, if_false, if_true]
    show Out1 (Prod.fst (match (match w.level (arg kw "level" .none) with | .ok n => _ | .error e => _ : R) with | (.error e, s) => _ | (.ok (), s) => _)) _ ∧ _
    cases l : w.level (arg kw "level" .none) with
    | error e => have l' : w.level ((get (cs "level") kw).getD V.none) = .error e := l
                 simp only [l']; exact ⟨rfl, by first | trivial | rfl⟩
    | ok n =>
      have l' : w.level ((get (cs "level") kw).getD V.none) = .ok n := l
      simp only [l', Li.bad, List.nil_append]
      by_cases o : others kw = []
      · simp only [o, not_true_eq_false, if_false, if_true]; exact ⟨⟨_, rfl⟩, by first | trivial | rfl⟩
      · simp only [o, not_false_eq_true, if_false, if_true]; exact ⟨rfl, by first | trivial | rfl⟩
def endS (w : W) (kw : Kw) (l : List Nat) (s : S) : S := { hang (fmtV kw) l s with level := levelV w kw s }
theorem find_take (l : List T) (p : T → Bool) (g : T → E) : ((l.filter p).map g).take 1 = match l.find? p with | some k => [g k] | none => [] := by
  induction l with
  | nil => rfl
  | cons a r ih => by_cases h : p a = true
                   · simp [List.filter_cons, List.find?_cons, h]
                   · simp only [Bool.not_eq_true] at h; simp only [List.filter_cons, List.find?_cons, h]; exact ih
theorem formats_ok (w : W) (kw kw' : Kw) (l : List Nat) (s : S) (h1 : ∀ k ∈ [cs "formatter", cs "datefmt", cs "style", cs "format", cs "level"], get k kw' = get k kw)
    (h2 : (kw'.filter fun p => p.1 ∉ [cs "formatter", cs "datefmt", cs "style", cs "format", cs "level"]) = others kw) :
    Out1 (formats w l kw' s).1 (fmtE w kw ++ (levelE w kw ++ otherE kw)) ∧ (fmtE w kw ≠ [] → (formats w l kw' s).2 = s) ∧ (fmtE w kw = [] → (formats w l kw' s).2 = endS w kw l s) := by
  have g := fun k => get_del k
  have a1 := h1 (cs "formatter") (by simp)
  have a2 := h1 (cs "datefmt") (by simp)
  have a3 := h1 (cs "style") (by simp)
  have a4 := h1 (cs "format") (by simp)
  have a5 := h1 (cs "level") (by simp)
  have lv : ∀ s' : S, s'.level = s.level → levelV w kw s' = levelV w kw s := fun s' h => by unfold levelV; rw [h]
  unfold formats fmtE pop; dsimp only
  simp only [a1]
  by_cases c : arg kw "formatter" .none = .none
  · have c' : (get (cs "formatter") kw).getD V.none = .none := c
    simp only [c, c', if_true]
    have b2 : get (cs "datefmt") (del (cs "formatter") kw') = get (cs "datefmt") kw := by rw [g, if_neg (by decide), a2]
    have b3 : get (cs "style") (del (cs "datefmt") (del (cs "formatter") kw')) = get (cs "style") kw := by rw [g, if_neg (by decide), g, if_neg (by decide), a3]
    have b4 : get (cs "format") (del (cs "style") (del (cs "datefmt") (del (cs "formatter") kw'))) = get (cs "format") kw := by rw [g, if_neg (by decide), g, if_neg (by decide), g, if_neg (by decide), a4]
    simp only [b2, b3, b4]
    show Out1 (Prod.fst (match styleOf (style kw) with | none => _ | some d => _)) _ ∧ (_ → Prod.snd (match styleOf (style kw) with | none => _ | some d => _) = _) ∧ (_ → Prod.snd (match styleOf (style kw) with | none => _ | some d => _) = _)
    cases st : styleOf (style kw) with
    | none => exact ⟨rfl, fun _ => rfl, fun h => by cases h⟩
    | some d =>
      dsimp only
      show Out1 (Prod.fst (match w.fmt (arg kw "format" (.s d)) (arg kw "datefmt" .none) (style kw) with | .error e => _ | .ok () => _)) _ ∧ (_ → Prod.snd (match w.fmt (arg kw "format" (.s d)) (arg kw "datefmt" .none) (style kw) with | .error e => _ | .ok () => _) = _) ∧ (_ → Prod.snd (match w.fmt (arg kw "format" (.s d)) (arg kw "datefmt" .none) (style kw) with | .error e => _ | .ok () => _) = _)
      cases fe : w.fmt (arg kw "format" (.s d)) (arg kw "datefmt" .none) (style kw) with
      | error e => exact ⟨rfl, fun _ => rfl, fun h => by cases h⟩
      | ok u =>
        dsimp only
        have fv : fmtV kw = .new (arg kw "format" (.s d)) (arg kw "datefmt" .none) (style kw) := by unfold fmtV; rw [if_pos c, st]; rfl
        have E := ends_ok w kw (del (cs "format") (del (cs "style") (del (cs "datefmt") (del (cs "formatter") kw')))) (hang (fmtV kw) l s)
          (by rw [g, if_neg (by decide), g, if_neg (by decide), g, if_neg (by decide), g, if_neg (by decide), a5])
          (by rw [← h2]; unfold del; simp only [List.filter_filter]; apply List.filter_congr; intro p _; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; by_cases x1 : p.1 = cs "formatter" <;> by_cases x2 : p.1 = cs "datefmt" <;> by_cases x3 : p.1 = cs "style" <;> by_cases x4 : p.1 = cs "format" <;> by_cases x5 : p.1 = cs "level" <;> simp [x1, x2, x3, x4, x5])
        rw [fv] at E
        refine ⟨by simp only [Li.bad, List.nil_append]; exact E.1, fun h => absurd rfl h, fun _ => E.2.trans ?_⟩
        unfold endS; rw [fv, lv]; rw [hang_eq]
  · have c' : ¬ (get (cs "formatter") kw).getD V.none = .none := c
    simp only [c, c', if_false]
    rw [find_take]
    have hh : ([cs "datefmt", cs "format", cs "style"].find? fun k => has k (del (cs "formatter") kw')) = [cs "datefmt", cs "format", cs "style"].find? fun k => has k kw := by
      have e2 : has (cs "datefmt") (del (cs "formatter") kw') = has (cs "datefmt") kw := by unfold has; rw [g, if_neg (by decide), a2]
      have e3 : has (cs "format") (del (cs "formatter") kw') = has (cs "format") kw := by unfold has; rw [g, if_neg (by decide), a4]
      have e4 : has (cs "style") (del (cs "formatter") kw') = has (cs "style") kw := by unfold has; rw [g, if_neg (by decide), a3]
      simp only [List.find?_cons, List.find?_nil, e2, e3, e4]
    rw [hh]
    cases fd : [cs "datefmt", cs "format", cs "style"].find? fun k => has k kw with
    | some k => exact ⟨rfl, fun _ => rfl, fun h => by cases h⟩
    | none =>
      dsimp only
      have no := List.find?_eq_none.1 fd
      have nk : ∀ k ∈ [cs "datefmt", cs "format", cs "style"], ∀ p ∈ kw', p.1 ≠ k := fun k hk p hp e => by
        have : get k kw' = none := by
          rw [h1 k (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; rcases hk with x | x | x <;> simp [x])]
          have := no k hk; unfold has at this; simpa using this
        exact (get_none k kw').1 this (List.mem_map.2 ⟨p, hp, e⟩)
      have fv : fmtV kw = .given (arg kw "formatter" .none) := by unfold fmtV; rw [if_neg c]
      have E := ends_ok w kw (del (cs "formatter") kw') (hang (fmtV kw) l s) (by rw [g, if_neg (by decide), a5])
        (by rw [← h2]; unfold del; simp only [List.filter_filter]; apply List.filter_congr; intro p hp
            have y2 := nk _ (.head _) p hp; have y4 := nk _ (.tail _ (.head _)) p hp; have y3 := nk _ (.tail _ (.tail _ (.head _))) p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; by_cases x1 : p.1 = cs "formatter" <;> by_cases x5 : p.1 = cs "level" <;> simp [x1, x5, y2, y3, y4])
      rw [fv] at E
      refine ⟨by rw [List.nil_append]; exact E.1, fun h => absurd rfl h, fun _ => E.2.trans ?_⟩
      unfold endS; rw [fv, lv]; rw [hang_eq]
theorem endS_eq (w : W) (kw : Kw) (l : List Nat) (s0 s1 : S) (h : s1.hands = []) (hl : s1.level = s0.level) : endS w kw l s1 = { level := levelV w kw s0, hands := once l, tab := fun j => if j ∈ l ∧ (s1.tab j).fmt = none then { s1.tab j with fmt := some (fmtV kw) } else s1.tab j, top := s1.top } := by
  unfold endS; rw [hang_eq, h]; unfold once levelV; rw [hl]
/-- A key that is not in kw -/
theorem not_has {k : T} {kw : Kw} (h : has k kw = false) : ∀ p ∈ kw, p.1 ≠ k := fun p hp e => by
  have := (has_iff k kw).2 (List.mem_map.2 ⟨p, hp, e⟩); rw [h] at this; cases this
theorem others_filter (kw : Kw) (l : List T) (h : ∀ p ∈ kw, (p.1 ∉ l ↔ p.1 ∉ known ∧ (p.1 = cs "filemode" → given kw))) : kw.filter (fun p => p.1 ∉ l) = others kw := by
  unfold others; apply List.filter_congr; intro p hp; exact decide_eq_decide.2 (h p hp)
theorem basicLaw_proven : BasicLaw basicConfig := by
  intro w kw s nd
  have g := fun k => get_del k
  -- the arguments that are looked at after force, encoding and errors were taken
  let k3 := del (cs "errors") (del (cs "encoding") (del (cs "force") kw))
  have g3 : ∀ k, k ≠ cs "errors" → k ≠ cs "encoding" → k ≠ cs "force" → get k k3 = get k kw := fun k a b c => by
    show Li.get k (del _ (del _ (del _ kw))) = _; rw [g, if_neg a, g, if_neg b, g, if_neg c]
  have body : basicConfig w kw s = (if (cleared kw s).hands.length = 0 then
      (if arg kw "handlers" .none = .none then
        if has (cs "stream") kw = true ∧ has (cs "filename") kw = true then (.error clash1, cleared kw s) else
        if (fname kw).truth = true then
          match w.hasB (fmode kw) with
          | .error e => (.error e, cleared kw s)
          | .ok b => match w.opens (fname kw) (fmode kw) (fenc w kw b) (ferr kw b) with
            | .error e => (.error e, cleared kw s)
            | .ok () => formats w [s.top] (del (cs "filemode") (del (cs "filename") (del (cs "handlers") k3))) (add (.file (fname kw) (fmode kw) (fenc w kw b) (ferr kw b)) (cleared kw s)).2
        else formats w [s.top] (del (cs "stream") (del (cs "filemode") (del (cs "filename") (del (cs "handlers") k3)))) (add (.stream (arg kw "stream" .none)) (cleared kw s)).2
      else if has (cs "stream") kw = true ∨ has (cs "filename") kw = true then (.error clash2, cleared kw s) else
        formats w (match arg kw "handlers" .none with | .hs l => l | _ => []) (del (cs "handlers") k3) (cleared kw s))
      else (.ok (), cleared kw s)) := by
    have t : (cleared kw s).top = s.top := by unfold cleared; split <;> rfl
    have p1 : (Li.get (cs "encoding") (del (cs "force") kw)) = Li.get (cs "encoding") kw := by rw [g, if_neg (by decide)]
    have p2 : (Li.get (cs "errors") (del (cs "encoding") (del (cs "force") kw))) = Li.get (cs "errors") kw := by rw [g, if_neg (by decide), g, if_neg (by decide)]
    have p3 : Li.get (cs "handlers") k3 = Li.get (cs "handlers") kw := g3 _ (by decide) (by decide) (by decide)
    have p4 : has (cs "stream") (del (cs "handlers") k3) = has (cs "stream") kw := by unfold has; rw [g, if_neg (by decide), g3 _ (by decide) (by decide) (by decide)]
    have p5 : has (cs "filename") (del (cs "handlers") k3) = has (cs "filename") kw := by unfold has; rw [g, if_neg (by decide), g3 _ (by decide) (by decide) (by decide)]
    have p6 : Li.get (cs "filename") (del (cs "handlers") k3) = Li.get (cs "filename") kw := by rw [g, if_neg (by decide), g3 _ (by decide) (by decide) (by decide)]
    have p7 : Li.get (cs "filemode") (del (cs "filename") (del (cs "handlers") k3)) = Li.get (cs "filemode") kw := by rw [g, if_neg (by decide), g, if_neg (by decide), g3 _ (by decide) (by decide) (by decide)]
    have p8 : Li.get (cs "stream") (del (cs "filemode") (del (cs "filename") (del (cs "handlers") k3))) = Li.get (cs "stream") kw := by rw [g, if_neg (by decide), g, if_neg (by decide), g, if_neg (by decide), g3 _ (by decide) (by decide) (by decide)]
    unfold basicConfig pop; dsimp only
    rw [show (if ((Li.get (cs "force") kw).getD (V.b false)).truth = true then _ else s) = cleared kw s from force_eq kw s]
    simp only [p1, p2]
    show (if _ then (if (Li.get (cs "handlers") k3).getD V.none = V.none then _ else _) else _) = _
    simp only [show del (cs "errors") (del (cs "encoding") (del (cs "force") kw)) = k3 from rfl, p3, p4, p5, p6, p7, p8]
    unfold add; simp only [t]
    rfl
  constructor
  · intro h1 h2
    have c0 : cleared kw s = s := by unfold cleared; rw [if_neg (by rw [h2]; decide)]
    rw [body, c0, if_neg (by simpa using h1)]
  · intro h0
    have c1 : (cleared kw s).hands = [] := by
      unfold cleared; split
      · rfl
      · next q => exact h0.resolve_right q
    have cl : (cleared kw s).level = s.level := by unfold cleared; split <;> rfl
    have ct : (cleared kw s).top = s.top := by unfold cleared; split <;> rfl
    rw [if_pos (by rw [c1]; rfl)] at body
    -- from the outcome to the statement
    have fin : ∀ {l : List Nat} {s1 : S}, Out1 (basicConfig w kw s).1 (fmtE w kw ++ (levelE w kw ++ otherE kw)) ∧ (fmtE w kw ≠ [] → (basicConfig w kw s).2 = s1) ∧ (fmtE w kw = [] → (basicConfig w kw s).2 = endS w kw l s1) →
        clashE kw ++ fileE w kw = [] → s1 = withNew w kw (cleared kw s) → l = hung kw s → s1.hands = [] → s1.level = s.level → _ := fun {l s1} F ce e1 e2 e3 e4 => (show
      (∀ e, (basicConfig w kw s).1 = .error e ↔ (clashE kw ++ fileE w kw ++ fmtE w kw ++ levelE w kw ++ otherE kw).head? = some e) ∧
      (clashE kw ++ fileE w kw ≠ [] → (basicConfig w kw s).2 = cleared kw s) ∧
      (clashE kw ++ fileE w kw = [] → fmtE w kw ≠ [] → (basicConfig w kw s).2 = withNew w kw (cleared kw s)) ∧
      (clashE kw ++ fileE w kw ++ fmtE w kw = [] → (basicConfig w kw s).2 =
        { level := match (if arg kw "level" .none = .none then none else (w.level (arg kw "level" .none)).toOption) with | some n => n | none => s.level
          hands := once (hung kw s)
          tab := fun j => let x := (withNew w kw (cleared kw s)).tab j; if j ∈ hung kw s ∧ x.fmt = none then { x with fmt := some (fmtV kw) } else x
          top := (withNew w kw (cleared kw s)).top }) from by
      refine ⟨fun e => ?_, fun h => absurd ce h, fun _ h => (F.2.1 h).trans e1, fun h => ?_⟩
      · rw [ce, List.nil_append, List.append_assoc]
        have o := F.1; unfold Out1 at o
        cases q : (fmtE w kw ++ (levelE w kw ++ otherE kw)).head? with
        | some x => rw [q] at o; rw [show (basicConfig w kw s).1 = .error x from o]; simp
        | none => rw [q] at o; obtain ⟨a, o⟩ := o; rw [o]; simp
      · rw [ce, List.nil_append] at h
        rw [F.2.2 h, endS_eq w kw l s s1 e3 e4, e1, e2]; rfl)
    have err : ∀ {x : E}, basicConfig w kw s = (.error x, cleared kw s) → (clashE kw ++ fileE w kw).head? = some x → _ := fun {x} e1 e2 => (show
      (∀ e, (basicConfig w kw s).1 = .error e ↔ (clashE kw ++ fileE w kw ++ fmtE w kw ++ levelE w kw ++ otherE kw).head? = some e) ∧
      (clashE kw ++ fileE w kw ≠ [] → (basicConfig w kw s).2 = cleared kw s) ∧
      (clashE kw ++ fileE w kw = [] → fmtE w kw ≠ [] → (basicConfig w kw s).2 = withNew w kw (cleared kw s)) ∧
      (clashE kw ++ fileE w kw ++ fmtE w kw = [] → (basicConfig w kw s).2 =
        { level := match (if arg kw "level" .none = .none then none else (w.level (arg kw "level" .none)).toOption) with | some n => n | none => s.level
          hands := once (hung kw s)
          tab := fun j => let x := (withNew w kw (cleared kw s)).tab j; if j ∈ hung kw s ∧ x.fmt = none then { x with fmt := some (fmtV kw) } else x
          top := (withNew w kw (cleared kw s)).top }) from by
      have ne : clashE kw ++ fileE w kw ≠ [] := fun q => by rw [q] at e2; cases e2
      refine ⟨fun e => ?_, fun _ => by rw [e1], fun h => absurd h ne, fun h => absurd (List.append_eq_nil_iff.1 h).1 ne⟩
      rw [e1, List.append_assoc, List.append_assoc, List.head?_append, e2]; simp)
    by_cases gv : arg kw "handlers" .none = .none
    · have gn : ¬ given kw := fun h => h gv
      rw [if_pos gv] at body
      by_cases cc : has (cs "stream") kw = true ∧ has (cs "filename") kw = true
      · rw [if_pos cc] at body
        exact err body (by unfold clashE; rw [if_neg gn, if_pos cc]; rfl)
      · rw [if_neg cc] at body
        have ce : clashE kw = [] := by unfold clashE; rw [if_neg gn, if_neg cc]
        have hu : hung kw s = [s.top] := by unfold hung; rw [gv]
        by_cases tr : (fname kw).truth = true
        · rw [if_pos tr] at body
          have nst : has (cs "stream") kw = false := by
            have : has (cs "filename") kw = true := by
              unfold fname arg at tr; unfold has
              cases q : Li.get (cs "filename") kw with
              | none => rw [q] at tr; cases tr
              | some _ => rfl
            cases q : has (cs "stream") kw with
            | false => rfl
            | true => exact absurd ⟨q, this⟩ cc
          have fe : fileE w kw = match w.hasB (fmode kw) with | .error e => [e] | .ok b => Li.bad (w.opens (fname kw) (fmode kw) (fenc w kw b) (ferr kw b)) := by unfold fileE; rw [if_neg (by simp [gn, tr])]
          cases hb : w.hasB (fmode kw) with
          | error e => rw [hb] at body fe; exact err body (by rw [ce, fe]; rfl)
          | ok b =>
            rw [hb] at body fe; dsimp only at body fe
            cases op : w.opens (fname kw) (fmode kw) (fenc w kw b) (ferr kw b) with
            | error e => rw [op] at body fe; exact err body (by rw [ce, fe]; rfl)
            | ok u =>
              rw [op] at body fe; dsimp only at body
              have F := formats_ok w kw (del (cs "filemode") (del (cs "filename") (del (cs "handlers") k3))) [s.top] (add (.file (fname kw) (fmode kw) (fenc w kw b) (ferr kw b)) (cleared kw s)).2 (fun k hk => ?_) ?_
              · rw [← body] at F
                exact fin F (by rw [ce, fe]; rfl) (by unfold withNew newK; rw [if_neg gn, if_pos tr, hb]) hu.symm c1 cl
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with x | x | x | x | x <;> subst x <;> rw [g, if_neg (by decide), g, if_neg (by decide), g, if_neg (by decide), g3 _ (by decide) (by decide) (by decide)]
              · rw [← others_filter kw [cs "force", cs "encoding", cs "errors", cs "handlers", cs "filename", cs "filemode", cs "formatter", cs "datefmt", cs "style", cs "format", cs "level"] fun p hp => ?_]
                · show List.filter _ (del _ (del _ (del _ (del _ (del _ (del _ kw)))))) = _
                  unfold del; simp only [List.filter_filter]; apply List.filter_congr; intro p _
                  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, not_or]; constructor <;> (intro h; simp only [h, not_false_eq_true, and_self, ne_eq])
                · have ns := not_has nst p hp
                  simp only [known, gn, List.mem_cons, List.not_mem_nil, or_false, not_or, ns, not_false_eq_true, true_and, imp_false]; constructor <;> (intro h; simp only [h, not_false_eq_true, and_self])
        · rw [if_neg tr] at body
          have fe : fileE w kw = [] := by unfold fileE; rw [if_pos (.inr (by simpa using tr))]
          have F := formats_ok w kw (del (cs "stream") (del (cs "filemode") (del (cs "filename") (del (cs "handlers") k3)))) [s.top] (add (.stream (arg kw "stream" .none)) (cleared kw s)).2 (fun k hk => ?_) ?_
          · rw [← body] at F
            exact fin F (by rw [ce, fe]; rfl) (by unfold withNew newK; rw [if_neg gn, if_neg tr]) hu.symm c1 cl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with x | x | x | x | x <;> subst x <;> rw [g, if_neg (by decide), g, if_neg (by decide), g, if_neg (by decide), g, if_neg (by decide), g3 _ (by decide) (by decide) (by decide)]
          · rw [← others_filter kw [cs "force", cs "encoding", cs "errors", cs "handlers", cs "filename", cs "filemode", cs "stream", cs "formatter", cs "datefmt", cs "style", cs "format", cs "level"] fun p hp => ?_]
            · show List.filter _ (del _ (del _ (del _ (del _ (del _ (del _ (del _ kw))))))) = _
              unfold del; simp only [List.filter_filter]; apply List.filter_congr; intro p _
              rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, not_or]; constructor <;> (intro h; simp only [h, not_false_eq_true, and_self, ne_eq])
            · simp only [known, gn, List.mem_cons, List.not_mem_nil, or_false, not_or, imp_false]; constructor <;> (intro h; simp only [h, not_false_eq_true, and_self])
    · have gn : given kw := gv
      rw [if_neg gv] at body
      by_cases cc : has (cs "stream") kw = true ∨ has (cs "filename") kw = true
      · rw [if_pos cc] at body
        exact err body (by unfold clashE; rw [if_pos gn, if_pos cc]; rfl)
      · rw [if_neg cc] at body
        have ce : clashE kw = [] := by unfold clashE; rw [if_pos gn, if_neg cc]
        have fe : fileE w kw = [] := by unfold fileE; rw [if_pos (.inl gn)]
        have F := formats_ok w kw (del (cs "handlers") k3) (match arg kw "handlers" .none with | .hs l => l | _ => []) (cleared kw s) (fun k hk => ?_) ?_
        · rw [← body] at F
          exact fin F (by rw [ce, fe]; rfl) (by unfold withNew; rw [if_pos gn]) (by unfold hung; cases q : arg kw "handlers" .none <;> first | exact absurd q gv | rfl) c1 cl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with x | x | x | x | x <;> subst x <;> rw [g, if_neg (by decide), g3 _ (by decide) (by decide) (by decide)]
        · rw [← others_filter kw [cs "force", cs "encoding", cs "errors", cs "handlers", cs "formatter", cs "datefmt", cs "style", cs "format", cs "level"] fun p hp => ?_]
          · show List.filter _ (del _ (del _ (del _ (del _ kw)))) = _
            unfold del; simp only [List.filter_filter]; apply List.filter_congr; intro p _
            rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, not_or]; constructor <;> (intro h; simp only [h, not_false_eq_true, and_self, ne_eq])
          · have n1 := not_has (by simpa using fun h => cc (.inl h)) p hp
            have n2 := not_has (by simpa using fun h => cc (.inr h)) p hp
            simp only [known, gn, List.mem_cons, List.not_mem_nil, or_false, not_or, n1, n2, not_false_eq_true, true_and, implies_true, and_true]

/-! ### Wrong functions -/
/-- Nothing outside raises, a level that is a number is that number. -/
def w0 : W := ⟨fun v => .ok (v = .s (cs "ab")), fun _ => .s (cs "locale"), fun _ _ _ _ => .ok (), fun _ _ _ => .ok (), fun v => match v with | .i n => .ok n | v => .error (ve (cs "Unknown level"))⟩
def s0 : S := ⟨30, [], fun _ => {}, 5⟩
theorem part {f : Fn} (H : BasicLaw f) (kw : Kw) (nd : (kw.map (·.1)).Nodup) (h : clashE kw ++ fileE w0 kw ++ fmtE w0 kw = []) : (f w0 kw s0).2.level = levelV w0 kw s0 ∧ (f w0 kw s0).2.hands = once (hung kw s0) ∧
    ∀ j, (f w0 kw s0).2.tab j = if j ∈ hung kw s0 ∧ ((withNew w0 kw (cleared kw s0)).tab j).fmt = none then { (withNew w0 kw (cleared kw s0)).tab j with fmt := some (fmtV kw) } else (withNew w0 kw (cleared kw s0)).tab j := by
  have := (((H w0 kw s0 nd).2 (.inl rfl)).2.2.2 h); rw [this]; exact ⟨rfl, rfl, fun _ => rfl⟩
/-- arguments with other names are refused before anything is done -/
theorem basic_wrong1 : ¬ BasicLaw fun w kw s => if others kw ≠ [] then (.error (ve (cs "Unrecognised argument(s): " ++ names (others kw))), s) else basicConfig w kw s := fun H => by
  have := (part H [(cs "zz", .none)] (by decide) (by decide)).2.1; revert this; decide
/-- each handler gets the formatter, also one that has its own -/
theorem basic_wrong2 : ¬ BasicLaw fun w kw s => match basicConfig w kw s with | (r, s') => (r, if s.hands = [] then { s' with tab := fun j => if j ∈ s'.hands then { s'.tab j with fmt := some (fmtV kw) } else s'.tab j } else s') := fun H => by
  let s : S := ⟨30, [], fun _ => { fmt := some (.given (.o 1)) }, 5⟩
  have := congrArg (fun s => (s.tab 0).fmt) (((H w0 [(cs "handlers", .hs [0])] s (by decide)).2 (.inl rfl)).2.2.2 (by decide)); revert this; decide
/-- the encoding goes to a binary file through text_encoding, and errors too -/
theorem basic_wrong3 : ¬ BasicLaw fun w kw s => basicConfig { w with hasB := fun v => match w.hasB v with | .ok _ => .ok false | e => e } kw s := fun H => by
  have := congrArg Hn.kind ((part H [(cs "filename", .s (cs "f")), (cs "filemode", .s (cs "ab"))] (by decide) (by decide)).2.2 5); revert this; decide
/-- the handlers are not closed when force takes them out -/
theorem basic_wrong4 : ¬ BasicLaw fun w kw s => basicConfig w kw (if (arg kw "force" (.b false)).truth = true then { s with hands := [] } else s) := fun H => by
  have := congrArg (fun s => (s.tab 1).closed) (((H w0 [(cs "force", .b true), (cs "handlers", .hs [])] { s0 with hands := [1] } (by decide)).2 (.inr rfl)).2.2.2 (by decide)); revert this; decide
/-- filename=None with stream is let through -/
theorem basic_wrong5 : ¬ BasicLaw fun w kw s => basicConfig w (if (fname kw).truth = true then kw else del (cs "filename") kw) s := fun H => by
  have := congrArg (·.toOption) ((((H w0 [(cs "filename", .none), (cs "stream", .o 1)] s0 (by decide)).2 (.inl rfl)).1 clash1).2 (by decide)); revert this; decide
/-- the arguments are looked at although the root has handlers -/
theorem basic_wrong6 : ¬ BasicLaw fun w kw s => if clashE kw ≠ [] then (.error clash1, s) else basicConfig w kw s := fun H => by
  have := congrArg (·.1.toOption) ((H w0 [(cs "filename", .none), (cs "stream", .o 1)] { s0 with hands := [1] } (by decide)).1 (by decide) (by decide)); revert this; decide
end PyLean.TextLibs.Rt.Bc
