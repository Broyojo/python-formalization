import PyLean.CoreLibs.ArgMod.Vals

/-! What the value functions and the actions do, step by step, for every outside. -/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The statement holds of the outcome of `m` and of no other, from every state. -/
def Exact {ω U α : Type} (P : St ω U → Out (Exc U) (St ω U) α → Prop) (m : M ω U α) : Prop := ∀ s R, P s R ↔ R = m s
theorem exact_of {ω U α : Type} {P : St ω U → Out (Exc U) (St ω U) α → (α → St ω U → Prop) → Prop} {m : M ω U α}
    (h : ∀ s R k, P s R k ↔ Then (m s) R k) : Exact (fun s R => P s R fun a s => R = (.ok a, s)) m := fun s R => (h ..).trans (then_last ..)
theorem exact_unit {ω U : Type} {P : St ω U → Out (Exc U) (St ω U) Unit → (St ω U → Prop) → Prop} {m : M ω U Unit}
    (h : ∀ s R k, P s R k ↔ Then (m s) R fun _ s => k s) : Exact (fun s R => P s R fun s => R = (.ok (), s)) m := fun s R => (h ..).trans (then_last ..)

section
variable {ω U α β γ : Type} [DecidableEq U] (W : World ω U) (P : Parser U)
theorem then_peek (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → St ω U → Prop) : Then ((peek : M ω U (St ω U)) s) R k ↔ k s s := then_ok s s R k
theorem then_change (f : St ω U → St ω U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Unit → St ω U → Prop) : Then ((change f : M ω U Unit) s) R k ↔ k () (f s) := then_ok () (f s) R k
theorem then_setAttr (d : PStr) (v : Val U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Unit → St ω U → Prop) :
    Then ((setAttr d v : M ω U Unit) s) R k ↔ k () { s with ns := put d v s.ns } := then_ok () _ R k
theorem then_getAttr (d : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) :
    Then ((getAttr d : M ω U (Val U)) s) R k ↔ k ((s.ns.lookup d).getD .none) s := then_ok _ s R k
theorem then_err (c m : String) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : γ → St ω U → Prop) :
    Then ((err c m : M ω U γ) s) R k ↔ R = (.error (.py c (cs m)), s) := then_error _ s R k
macro "steps" : tactic => `(tactic| simp only [then_bind, then_ite, then_pure, then_peek, then_change, then_raise, then_err, then_setAttr, then_getAttr])

/-- `f(x)` for each `x` in turn; an exception ends it. -/
def EachIs (f : α → St ω U → Out (Exc U) (St ω U) β → (γ → St ω U → Prop) → Prop) : List α → St ω U → Out (Exc U) (St ω U) β → (List γ → St ω U → Prop) → Prop
  | [], s, _, k => k [] s
  | x :: l, s, R, k => f x s R fun y s => EachIs f l s R fun r s => k (y :: r) s
theorem each_iff {f : α → St ω U → Out (Exc U) (St ω U) β → (γ → St ω U → Prop) → Prop} {m : α → M ω U γ} (h : ∀ x s R k, f x s R k ↔ Then (m x s) R k) :
    ∀ l s R k, EachIs f l s R k ↔ Then (mapX m l s) R k
  | [], s, R, k => by unfold EachIs mapX; steps
  | x :: l, s, R, k => by
    unfold EachIs mapX; steps; rw [h]
    exact then_congr fun y s => (each_iff h l s R _)
theorem mapX_iff (m : α → M ω U γ) (l : List α) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List γ → St ω U → Prop) :
    EachIs (fun x s R k => Then (m x s) R k) l s R k ↔ Then (mapX m l s) R k := each_iff (fun _ _ _ _ => Iff.rfl) l s R k
theorem eachX_iff {f : α → St ω U → Out (Exc U) (St ω U) β → (St ω U → Prop) → Prop} {m : α → M ω U Unit} (h : ∀ x s R k, f x s R k ↔ Then (m x s) R fun _ s => k s) :
    ∀ (l : List α) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop), EachIs (γ := Unit) (fun x s R k => f x s R fun s => k () s) l s R (fun _ s => k s) ↔ Then (eachX m l s) R fun _ s => k s
  | [], s, R, k => by unfold EachIs eachX; steps
  | x :: l, s, R, k => by
    unfold EachIs eachX; steps; rw [h]
    exact then_congr fun y s => (eachX_iff h l s R k)

/-! ### Names and errors -/

/-- `_get_action_name`: the option strings joined by `/`; else the metavar if it is there and is not SUPPRESS, two of a tuple as `X[, Y]` for `'*'` and `'+'`, else its
items; else `dest`, if it is not SUPPRESS; else the choices in braces, if there are any; else None. -/
def NameIs (a : Act U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Option PStr → St ω U → Prop) : Prop :=
  let other : Prop :=
    if a.dest ≠ SUPPRESS then k (some a.dest) s
    else Then (truth W a.choices s) R fun b s => if b then
        Then (elems W a.choices s) R fun l s => Then (mapX (strM W) l s) R fun t s => k (some (cs "{" ++ join (cs ",") t ++ cs "}")) s
      else k none s
  if a.opts ≠ [] then k (some (join (cs "/") a.opts)) s
  else match a.metavar with
    | .none => other
    | .str t => if t = SUPPRESS then other else k (some t) s
    | .tuple l =>
      if a.nargs = .plus ∨ a.nargs = .star ∧ l.length = 2 then match l with
        | [x, y] => k (some (x ++ cs "[, " ++ y ++ cs "]")) s
        | _ => R = (.error (.py "TypeError" (cs (if l.length < 2 then "not enough arguments for format string" else "not all arguments converted during string formatting"))), s)
      else k (some (join (cs ", ") l)) s
theorem name_iff (a : Act U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Option PStr → St ω U → Prop) : NameIs W a s R k ↔ Then (actionName W a s) R k := by
  unfold NameIs actionName
  dsimp only
  by_cases h0 : a.opts = []
  · simp only [h0, ne_eq, not_true_eq_false, ite_false]
    cases a.metavar with
    | none => dsimp only; steps
    | str m => dsimp only; steps
    | tuple l =>
      dsimp only
      have key : (match l with
          | [x, y] => k (some (x ++ cs "[, " ++ y ++ cs "]")) s
          | _ => R = (.error (.py "TypeError" (cs (if l.length < 2 then "not enough arguments for format string" else "not all arguments converted during string formatting"))), s)) ↔
          Then ((do pure (some (← pairText l)) : M ω U (Option PStr)) s) R k := by
        rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
        · simp only [pairText]; steps; rfl
        · simp only [pairText]; steps; rfl
        · simp only [pairText]; steps
        · have : ¬ (x :: y :: z :: l).length < 2 := by simp
          simp only [pairText, if_neg this]; steps
      by_cases h1 : a.nargs = .star ∧ l.length = 2
      · simp only [if_pos h1, if_pos (Or.inr h1 : a.nargs = .plus ∨ _)]; exact key
      · by_cases h2 : a.nargs = .plus
        · simp only [if_neg h1, if_pos h2, if_pos (Or.inl h2 : _ ∨ (a.nargs = .star ∧ l.length = 2))]; exact key
        · have : ¬ (a.nargs = .plus ∨ a.nargs = .star ∧ l.length = 2) := by simp only [not_or]; exact ⟨h2, h1⟩
          simp only [if_neg h1, if_neg h2, if_neg this]; steps
  · simp only [ne_eq, h0, not_false_eq_true, ite_true]; steps
/-- `raise ArgumentError(action, msg)`: the name of the action is made first. -/
def ErrorIs (a : Act U) (msg : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) : Prop := NameIs W a s R fun n s => R = (.error (.arg n msg), s)
theorem error_iff (a : Act U) (msg : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : γ → St ω U → Prop) : ErrorIs W a msg s R ↔ Then (argError W a msg s) R k := by
  unfold ErrorIs argError; rw [name_iff]; steps

/-! ### Values -/

/-- `_get_value`: the type function that is registered for `type`, or `type` itself. One that is not callable is a TypeError. An ArgumentTypeError of it is an ArgumentError
with the text of it; a TypeError or ValueError one that says 'invalid TYPE value: VALUE', with the name of the type, or its repr, which is asked for in both cases; any other
exception passes. -/
def ValueIs (a : Act U) (t : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) : Prop :=
  match typeFn P a.type with
  | .ident => k (.str t) s
  | .obj none => R = (.error (.py "TypeError" (cs "None is not callable")), s)
  | .obj (some f) =>
    if W.callable f then Tries (run (W.call f t) s) k fun e s =>
      match e with
      | .argType m => ErrorIs W a m s R
      | e => if isExc W e "TypeError" ∨ isExc W e "ValueError" then
          Then (tyText W a.type s) R fun n s => ErrorIs W a (cs "invalid " ++ n ++ cs " value: " ++ repr t) s R
        else R = (.error e, s)
    else Then (run (W.repr f) s) R fun r s => R = (.error (.py "TypeError" (r ++ cs " is not callable")), s)
theorem value_iff (a : Act U) (t : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) : ValueIs W P a t s R k ↔ Then (getValue W P a t s) R k := by
  unfold ValueIs getValue
  cases typeFn P a.type with
  | ident => dsimp only; steps
  | obj o => cases o with
    | none => dsimp only; steps
    | some f =>
      dsimp only
      by_cases h : W.callable f = true
      · simp only [h, ite_true]
        rw [then_try]
        refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
        cases e with
        | argType m => dsimp only [typeError]; exact error_iff W a m s R k
        | _ =>
          dsimp only [typeError]
          split
          · next g => simp only [then_bind]; exact then_congr fun n s => error_iff W a _ s R k
          · rfl
      · simp only [h]; steps; rfl

/-- `_check_value`: nothing if the value is in the choices, by `==` or as the same object, or there are none. Else str() of the value and of every choice are made, and an
ArgumentError with the repr of each; with `suggest_on_error`, a str and choices that are all str, the closest one is in the text. -/
def CheckIs (a : Act U) (v : Val U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  Then (inChoices W v a.choices s) R fun b s => if b then k s else
    Then (strM W v s) R fun t s => Then (elems W a.choices s) R fun l s => Then (mapX (strM W) l s) R fun c s =>
      let last (more : PStr) (s : St ω U) := ErrorIs W a (cs "invalid choice: " ++ repr t ++ more ++ cs " (choose from " ++ join (cs ", ") (c.map repr) ++ cs ")") s R
      match P.suggest, isStr v with
      | true, some x => Then (elems W a.choices s) R fun l s => if l.all fun c => (isStr c).isSome then
          Then (elems W a.choices s) R fun l s => match W.closest x (l.filterMap isStr) with
            | some h => last (cs ", maybe you meant " ++ repr h ++ cs "?") s
            | none => last [] s
          else last [] s
      | _, _ => last [] s
theorem check_iff (a : Act U) (v : Val U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : CheckIs W P a v s R k ↔ Then (checkValue W P a v s) R fun _ s => k s := by
  unfold CheckIs checkValue; steps
  refine then_congr fun b s => ite_iff Iff.rfl ?_
  refine then_congr fun t s => then_congr fun l s => then_congr fun c s => ?_
  unfold closest
  cases P.suggest with
  | false => dsimp only; steps; exact error_iff W a _ s R _
  | true => cases isStr v with
    | none => dsimp only; steps; exact error_iff W a _ s R _
    | some x =>
      dsimp only; steps
      refine then_congr fun l s => ite_iff ?_ (error_iff W a _ s R _)
      refine then_congr fun l s => ?_
      cases W.closest x (l.filterMap isStr) <;> exact error_iff W a _ s R _

/-- `_get_values`: with no arguments, `'?'` gives `const` for an option and the default for a positional, converted if it is a str, and not checked; `'*'` of a positional gives the
default as it is, or an empty list for None. One argument for None or `'?'` is converted and checked. The rest is a list: `'...'` checks nothing, `'A...'` the first only, any other
one every value, after all are converted. For SUPPRESS nothing is converted. -/
def ValuesAre (a : Act U) (args : List PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) : Prop :=
  let all (k : List (Val U) → St ω U → Prop) := EachIs (fun t s R k => ValueIs W P a t s R k) args s R k
  if args = [] ∧ a.nargs = .opt then
    let v := if a.opts = [] then a.dflt else a.const
    match isStr v with
    | some t => if t = SUPPRESS then k v s else ValueIs W P a t s R k
    | none => k v s
  else if args = [] ∧ a.nargs = .star ∧ a.opts = [] then k (match a.dflt with | .none => .list [] | v => v) s
  else match args, a.nargs with
    | [t], .one | [t], .opt => ValueIs W P a t s R fun v s => CheckIs W P a v s R fun s => k v s
    | _, .rem => all fun l s => k (.list l) s
    | _, .parser => all fun l s => match l with
      | [] => R = (.error (.py "IndexError" (cs "list index out of range")), s)
      | v :: _ => CheckIs W P a v s R fun s => k (.list l) s
    | _, .sup => k (.str SUPPRESS) s
    | _, _ => all fun l s => EachIs (fun v s R k => CheckIs W P a v s R fun s => k () s) l s R fun _ s => k (.list l) s
theorem values_iff (a : Act U) (args : List PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Val U → St ω U → Prop) :
    ValuesAre W P a args s R k ↔ Then (getValues W P a args s) R k := by
  have hall : ∀ k : List (Val U) → St ω U → Prop, EachIs (fun t s R k => ValueIs W P a t s R k) args s R k ↔ Then (mapX (getValue W P a) args s) R k :=
    fun k => each_iff (fun t s R k => value_iff W P a t s R k) args s R k
  unfold ValuesAre getValues
  dsimp only
  by_cases h1 : args = [] ∧ a.nargs = .opt
  · rw [if_pos h1, if_pos h1]
    have e : (if a.opts ≠ [] then a.const else a.dflt) = (if a.opts = [] then a.dflt else a.const) := by by_cases h : a.opts = [] <;> simp [h]
    rw [e]
    generalize (if a.opts = [] then a.dflt else a.const) = v
    cases v with
    | str t => dsimp only [isStr]; by_cases h : t = SUPPRESS
               · simp only [if_pos h]; steps
               · simp only [if_neg h]; exact value_iff W P a t s R k
    | _ => dsimp only [isStr]; steps
  rw [if_neg h1, if_neg h1]
  by_cases h2 : args = [] ∧ a.nargs = .star ∧ a.opts = []
  · rw [if_pos h2, if_pos h2]
    cases a.dflt <;> dsimp only <;> steps
  rw [if_neg h2, if_neg h2]
  by_cases h3 : args.length = 1 ∧ (a.nargs = .one ∨ a.nargs = .opt)
  · obtain ⟨hl, hn⟩ := h3
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hl
    rw [if_pos ⟨hl, hn⟩]
    have : (match [t], a.nargs with
      | [t], .one | [t], .opt => ValueIs W P a t s R fun v s => CheckIs W P a v s R fun s => k v s
      | _, .rem => EachIs (fun t s R k => ValueIs W P a t s R k) [t] s R fun l s => k (.list l) s
      | _, .parser => EachIs (fun t s R k => ValueIs W P a t s R k) [t] s R fun l s => match l with
        | [] => R = (.error (.py "IndexError" (cs "list index out of range")), s)
        | v :: _ => CheckIs W P a v s R fun s => k (.list l) s
      | _, .sup => k (.str SUPPRESS) s
      | _, _ => EachIs (fun t s R k => ValueIs W P a t s R k) [t] s R fun l s => EachIs (fun v s R k => CheckIs W P a v s R fun s => k () s) l s R fun _ s => k (.list l) s) =
        ValueIs W P a t s R fun v s => CheckIs W P a v s R fun s => k v s := by rcases hn with hn | hn <;> rw [hn]
    rw [this]; steps; rw [value_iff]
    exact then_congr fun v s => check_iff W P a v s R _
  rw [if_neg h3]
  have hlast : (EachIs (fun t s R k => ValueIs W P a t s R k) args s R fun l s => EachIs (fun v s R k => CheckIs W P a v s R fun s => k () s) l s R fun _ s => k (.list l) s) ↔
      Then ((do let l ← mapX (getValue W P a) args; eachX (checkValue W P a) l; pure (.list l) : M ω U (Val U)) s) R k := by
    rw [hall]; steps
    exact then_congr fun l s => eachX_iff (fun v s R k => check_iff W P a v s R k) l s R fun s => k (.list l) s
  have h3' : ∀ t, args = [t] → a.nargs ≠ .one ∧ a.nargs ≠ .opt := fun t e => ⟨fun h => h3 ⟨by simp [e], .inl h⟩, fun h => h3 ⟨by simp [e], .inr h⟩⟩
  cases hn : a.nargs with
  | rem => simp only [ite_true]; steps; exact hall _
  | parser =>
    simp only [reduceCtorEq, ite_false, ite_true]; steps; rw [hall]
    refine then_congr fun l s => ?_
    cases l with
    | nil => dsimp only; steps
    | cons v l => dsimp only; steps; exact check_iff W P a v s R _
  | sup => simp only [reduceCtorEq, ite_false, ite_true]; steps
  | one =>
    simp only [reduceCtorEq, ite_false]
    rcases args with _ | ⟨x, _ | ⟨y, l⟩⟩
    · exact hlast
    · exact absurd hn (h3' x rfl).1
    · exact hlast
  | opt =>
    simp only [reduceCtorEq, ite_false]
    rcases args with _ | ⟨x, _ | ⟨y, l⟩⟩
    · exact hlast
    · exact absurd hn (h3' x rfl).2
    · exact hlast
  | _ => simp only [reduceCtorEq, ite_false]; exact hlast

/-! ### Actions -/

/-- `getattr(namespace, dest, None)`, a copy of it, `f` of the copy, and `setattr`: the attribute itself is not changed before the end. -/
def ChangeIs (d : PStr) (f : Val U → M ω U (Val U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  Then (copyItems W ((s.ns.lookup d).getD .none) s) R fun v s => Then (f v s) R fun v s => k { s with ns := put d v s.ns }
/-- `_SubParsersAction.__call__`: the name is stored first, unless `dest` is SUPPRESS. A name that is not in the map is an ArgumentError with all names. A deprecated name gives a
warning. The parser of the name parses the other arguments into a new namespace; each of its attributes is set in this one, in order; its extras are added to `_unrecognized_args`. -/
def SubIs (sub : Sub ω U) (a : Act U) (name : PStr) (args : List PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  let s := if a.dest ≠ SUPPRESS then { s with ns := put a.dest (.str name) s.ns } else s
  match a.subs.lookup name with
  | none => ErrorIs W a (cs "unknown parser " ++ repr name ++ cs " (choices: " ++ join (cs ", ") (a.subs.map (·.1)) ++ cs ")") s R
  | some p =>
    let go (s : St ω U) := Then (run (sub p args) s) R fun r s =>
      k { s with ns := r.1.foldl (fun ns q => put q.1 q.2 ns) s.ns, unrec := if r.2 = [] then s.unrec else some (s.unrec.getD [] ++ r.2) }
    if name ∈ a.subDepr then Then (run (W.warning P.id (cs "command '" ++ name ++ cs "' is deprecated")) s) R fun _ s => go s else go s
theorem setAll_iff : ∀ (l : NS U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Unit → St ω U → Prop),
    Then ((eachX (fun q => setAttr q.1 q.2) l : M ω U Unit) s) R k ↔ k () { s with ns := l.foldl (fun ns q => put q.1 q.2 ns) s.ns }
  | [], s, R, k => by unfold eachX; steps; rfl
  | q :: l, s, R, k => by unfold eachX; steps; rw [setAll_iff l]; rfl
theorem sub_iff (sub : Sub ω U) (a : Act U) (v : Val U) (name : PStr) (args : List PStr) (h : strs v = some (name, args)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) :
    SubIs W P sub a name args s R k ↔ Then (callSub W P sub a v s) R fun _ s => k s := by
  have tail : ∀ (p : Nat) (s : St ω U), (Then (run (sub p args) s) R fun r s =>
      k { s with ns := r.1.foldl (fun ns q => put q.1 q.2 ns) s.ns, unrec := if r.2 = [] then s.unrec else some (s.unrec.getD [] ++ r.2) }) ↔ Then (runSub sub p args s) R fun _ s => k s := by
    intro p s; unfold runSub; steps
    exact then_congr fun r s => by rw [setAll_iff]
  have go : ∀ s : St ω U, (match a.subs.lookup name with
      | none => ErrorIs W a (cs "unknown parser " ++ repr name ++ cs " (choices: " ++ join (cs ", ") (a.subs.map (·.1)) ++ cs ")") s R
      | some p => if name ∈ a.subDepr then Then (run (W.warning P.id (cs "command '" ++ name ++ cs "' is deprecated")) s) R fun _ s => Then (run (sub p args) s) R fun r s =>
          k { s with ns := r.1.foldl (fun ns q => put q.1 q.2 ns) s.ns, unrec := if r.2 = [] then s.unrec else some (s.unrec.getD [] ++ r.2) }
        else Then (run (sub p args) s) R fun r s =>
          k { s with ns := r.1.foldl (fun ns q => put q.1 q.2 ns) s.ns, unrec := if r.2 = [] then s.unrec else some (s.unrec.getD [] ++ r.2) }) ↔ Then (findSub W P sub a name args s) R fun _ s => k s := by
    intro s; unfold findSub
    cases a.subs.lookup name with
    | none => exact error_iff W a _ s R _
    | some p => dsimp only; steps; exact ite_iff (then_congr fun _ s => tail p s) (tail p s)
  unfold SubIs callSub
  rw [h]; dsimp only; steps
  by_cases hd : a.dest ≠ SUPPRESS
  · simp only [if_pos hd]; exact go _
  · simp only [if_neg hd]; exact go _
/-- The `__call__` of every class of actions. -/
def ActionIs (sub : Sub ω U) (a : Act U) (v : Val U) (os : Option PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  let store (v : Val U) := k { s with ns := put a.dest v s.ns }
  match a.kind with
  | .store => store v
  | .storeConst => store a.const
  | .append => ChangeIs W a.dest (appendTo W v) s R k
  | .appendConst => ChangeIs W a.dest (appendTo W a.const) s R k
  | .extend => ChangeIs W a.dest (extendBy W v) s R k
  | .count => Then (addOne W ((s.ns.lookup a.dest).getD .none) s) R fun v s => k { s with ns := put a.dest v s.ns }
  | .boolean => if ∃ o ∈ os, o ∈ a.opts then store (.bool (decide (∀ o ∈ os, o ∉ a.neg))) else k s
  | .help => Then (run (W.printHelp P.id) s) R fun _ s => Then (run (W.exit P.id) s) R fun _ s => k s
  | .version =>
    let go (t : PStr) (s : St ω U) := Then (run (W.printText P.id t) s) R fun _ s => Then (run (W.exit P.id) s) R fun _ s => k s
    match a.version with
    | some t => go t s
    | none => Then (run (W.version P.id) s) R go
  | .parsers => ∀ name args, strs v = some (name, args) → SubIs W P sub a name args s R k
  | .user u => Then (W.action u P.id a v os s) R fun _ s => k s
theorem action_iff (sub : Sub ω U) (a : Act U) (v : Val U) (os : Option PStr) (hv : a.kind = .parsers → (strs v).isSome) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) :
    ActionIs W P sub a v os s R k ↔ Then (callAction W P sub a v os s) R fun _ s => k s := by
  unfold ActionIs callAction ChangeIs
  cases hk : a.kind with
  | boolean =>
    cases os with
    | none => dsimp only; steps; simp
    | some o => dsimp only; steps; simp
  | version => cases a.version <;> dsimp only <;> steps
  | parsers =>
    dsimp only
    obtain ⟨⟨name, args⟩, h⟩ := Option.isSome_iff_exists.1 (hv hk)
    rw [← sub_iff W P sub a v name args h]
    exact ⟨fun H => H name args h, fun H n l e => by rw [h] at e; cases e; exact H⟩
  | _ => dsimp only; steps
end
end PyLean.CoreLibs.ArgMod
