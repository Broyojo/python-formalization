import PyLean.CoreLibs.ArgMod.Plan
import PyLean.CoreLibs.ArgMod.ValRows

/-! What the parser does with its plan, step by step, for every outside; and the groups. -/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U α β γ : Type} [DecidableEq U] (W : World ω U) (P : Parser U)

/-! ### `take_action` -/

/-- A use of an action that counts for the groups: an option, or a positional with an argument. -/
def Take.counts (t : Take U) : Prop := t.act.opts ≠ [] ∨ t.args ≠ []
instance (t : Take U) : Decidable t.counts := inferInstanceAs (Decidable (_ ∨ _))
/-- `r` with the action seen. -/
def Seen.with (r : Seen) (t : Take U) : Seen := { r with all := t.act.id :: r.all, nonDefault := if t.counts then t.act.id :: r.nonDefault else r.nonDefault }
/-- `take_action`: the values are made first. If the use counts and an action of the same exclusive group counted before, it is an ArgumentError with the name of that action, the first one in the order of the groups. Then the
action is called, unless the value is SUPPRESS. -/
def TakeIs (sub : Sub ω U) (t : Take U) (r : Seen) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Seen → St ω U → Prop) : Prop :=
  ValuesAre W P t.act t.args s R fun v s =>
    let go := if isStr v = some SUPPRESS then k (r.with t) s else Then (callAction W P sub t.act v t.os s) R fun _ s => k (r.with t) s
    if t.counts then match (conflicts P t.act).find? fun c => decide (c.id = t.act.id ∨ c.id ∈ r.nonDefault) with
      | some c => NameIs W c s R fun n s => ErrorIs W t.act (cs "not allowed with argument " ++ nameText n) s R
      | none => go
    else go
theorem take_iff (sub : Sub ω U) (t : Take U) (r : Seen) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Seen → St ω U → Prop) :
    TakeIs W P sub t r s R k ↔ Then (takeAction W P sub t r s) R k := by
  unfold TakeIs takeAction
  dsimp only
  steps
  rw [values_iff]
  refine then_congr fun v s => ?_
  have last : ∀ (r : Seen) (s : St ω U), (if isStr v = some SUPPRESS then k r s else Then (callAction W P sub t.act v t.os s) R fun _ s => k r s) ↔
      Then ((match v with
        | .str s => if s = SUPPRESS then pure r else do
          callAction W P sub t.act v t.os
          pure r
        | v => do
          callAction W P sub t.act v t.os
          pure r : M ω U Seen) s) R k := by
    intro r s
    cases v with
    | str x => simp only [isStr, Option.some.injEq]; steps
    | _ => simp only [isStr, reduceCtorEq, ite_false]; steps
  by_cases h : t.counts
  · have h' : t.act.opts ≠ [] ∨ t.args ≠ [] := h
    rw [if_pos h, if_pos h']
    simp only [List.mem_cons]
    cases (conflicts P t.act).find? fun c => decide (c.id = t.act.id ∨ c.id ∈ r.nonDefault) with
    | none => dsimp only; steps; simp only [Seen.with, if_pos h]; exact last _ s
    | some c =>
      dsimp only; steps; rw [name_iff]
      exact then_congr fun n s => error_iff W _ _ s R _
  · have h' : ¬ (t.act.opts ≠ [] ∨ t.args ≠ []) := h
    rw [if_neg h, if_neg h']; simp only [Seen.with, if_neg h]; exact last _ s
/-- One use of an action: a deprecated one gives a warning first, once for each option string or name. -/
def OneIs (sub : Sub ω U) (r : Seen) (t : Take U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Seen → St ω U → Prop) : Prop :=
  let name := t.os.getD t.act.dest
  if (t.os.isSome ∨ t.args ≠ []) ∧ t.act.deprecated ∧ name ∉ r.warned then
    Then (run (W.warning P.id ((if t.os.isSome then cs "option '" else cs "argument '") ++ name ++ cs "' is deprecated")) s) R fun _ s => TakeIs W P sub t { r with warned := name :: r.warned } s R k
  else TakeIs W P sub t r s R k
theorem one_iff (sub : Sub ω U) (r : Seen) (t : Take U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Seen → St ω U → Prop) : OneIs W P sub r t s R k ↔ Then (takeOne W P sub r t s) R k := by
  unfold OneIs takeOne
  dsimp only
  steps
  exact ite_iff (then_congr fun _ s => take_iff W P sub t _ s R k) (take_iff W P sub t r s R k)

/-! ### After the last argument -/

/-- The actions that were not seen, in order: a required one gives its name; one whose default is a str that is still the value of its attribute gets this default converted. -/
def DefaultsAre (r : Seen) : List (Act U) → St ω U → Out (Exc U) (St ω U) β → (List (Option PStr) → St ω U → Prop) → Prop
  | [], s, _, k => k [] s
  | a :: l, s, R, k =>
    if a.id ∈ r.all then DefaultsAre r l s R k
    else if a.required then NameIs W a s R fun n s => DefaultsAre r l s R fun ns s => k (n :: ns) s
    else match isStr a.dflt, s.ns.lookup a.dest with
      | some d, some v => if W.same (.str d) v then ValueIs W P a d s R fun v s => DefaultsAre r l { s with ns := put a.dest v s.ns } R k else DefaultsAre r l s R k
      | _, _ => DefaultsAre r l s R k
theorem defaults_iff (r : Seen) : ∀ (l : List (Act U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (Option PStr) → St ω U → Prop), DefaultsAre W P r l s R k ↔ Then (defaults W P r l s) R k
  | [], s, R, k => by unfold DefaultsAre defaults; steps
  | a :: l, s, R, k => by
    unfold DefaultsAre defaults
    have ih := defaults_iff r l
    steps
    refine ite_iff (ih s R k) (ite_iff ?_ ?_)
    · rw [name_iff]; exact then_congr fun n s => ih s R _
    · cases a.dflt with
      | str d =>
        dsimp only [isStr]
        cases s.ns.lookup a.dest with
        | none => exact ih s R k
        | some v =>
          dsimp only; steps
          refine ite_iff ?_ (ih s R k)
          rw [value_iff]; exact then_congr fun v s => ih _ R k
      | _ => exact ih s R k
/-- The names of the required actions are joined by `, `; one without a name is a TypeError. -/
def RequiredIs (r : Seen) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  DefaultsAre W P r P.acts s R fun ns s => if ns = [] then k s else Then (joinNames (cs ", ") ns s) R fun t s => R = (.error (.arg none (cs "the following arguments are required: " ++ t)), s)
theorem required_iff (r : Seen) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : RequiredIs W P r s R k ↔ Then (requireAll W P r s) R fun _ s => k s := by
  unfold RequiredIs requireAll; steps; rw [defaults_iff]
/-- The first required group of which no action counted is an ArgumentError with the names of its actions, but for those with the help SUPPRESS. -/
def GroupsAre (r : Seen) (l : List (Group U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  match l.find? fun g => decide (g.required ∧ ∀ a ∈ g.acts, a.id ∉ r.nonDefault) with
  | none => k s
  | some g => EachIs (fun a s R k => NameIs W a s R k) (g.acts.filter fun a => decide (a.help ≠ some SUPPRESS)) s R fun ns s =>
      Then (joinNames (cs " ") ns s) R fun t s => R = (.error (.arg none (cs "one of the arguments " ++ t ++ cs " is required")), s)
theorem groups_iff (r : Seen) : ∀ (l : List (Group U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop), GroupsAre W r l s R k ↔ Then (requireGroups W r l s) R fun _ s => k s
  | [], s, R, k => by unfold GroupsAre requireGroups; steps; rfl
  | g :: l, s, R, k => by
    unfold GroupsAre requireGroups
    have ih := groups_iff r l s R k
    unfold GroupsAre at ih
    rw [List.find?_cons]
    by_cases h : g.required = true ∧ ∀ a ∈ g.acts, a.id ∉ r.nonDefault
    · rw [decide_eq_true h, if_pos h]; dsimp only; steps
      exact each_iff (fun a s R k => name_iff W a s R k) _ s R _
    · rw [decide_eq_false h, if_neg h]; exact ih

/-! ### `_read_args_from_files` -/

/-- An argument that does not begin with one of `chars` stays, the empty one too. For another one the file with the rest as its name is opened, `convert_arg_line_to_args` is called for every line, in order, and the arguments
that come out are read in the same way, before the file is closed. An OSError in any of this is an ArgumentError with its text; another exception passes. -/
def FilesAre (chars : PStr) : Nat → List PStr → (β : Type) → St ω U → Out (Exc U) (St ω U) β → (List PStr → St ω U → Prop) → Prop
  | _, [], _, s, _, k => k [] s
  | 0, _ :: _, _, s, R, _ => R = (.error (.py "RecursionError" (cs "~")), s)
  | d + 1, x :: l, β, s, R, k =>
    if ∀ c, x.head? = some c → c ∉ chars then FilesAre chars (d + 1) l β s R fun r s => k (x :: r) s
    else
      let fail (e : Exc U) (s : St ω U) : Prop := if isExc W e "OSError" then R = (.error (.arg none (W.excText e)), s) else R = (.error e, s)
      Tries (run (W.openLines x.tail) s) (fun lines s => ∃ R1 : Out (Exc U) (St ω U) (List PStr),
        (EachIs (fun t s R k => Then (run (W.convert P.id t) s) R k) lines s R1 fun r s => FilesAre chars d r.flatten (List PStr) s R1 fun r s => R1 = (.ok r, s)) ∧
        Tries (run (W.close x.tail) R1.2) (fun _ s => match R1.1 with
          | .ok mine => FilesAre chars (d + 1) l β s R fun r s => k (mine ++ r) s
          | .error e => fail e s) fail) fail
termination_by d l _ => (d, l.length)
set_option hygiene false in
local macro "failing" : tactic => `(tactic| (by_cases g : isExc W e "OSError" = true <;> simp only [g, ite_true, ite_false, Bool.false_eq_true] <;> try steps))
theorem files_iff (chars : PStr) : ∀ (d : Nat) (l : List PStr) (β : Type) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List PStr → St ω U → Prop), FilesAre W P chars d l β s R k ↔ Then (readFiles W P chars d l s) R k := by
  intro d
  induction d with
  | zero =>
    intro l β s R k
    cases l with
    | nil => unfold FilesAre readFiles; steps
    | cons x l => unfold FilesAre readFiles; steps
  | succ d ihd =>
    have e : ∀ l, readFiles W P chars (d + 1) l = readWith W P chars (readFiles W P chars d) l := by intro l; cases l <;> rfl
    intro l
    rw [e]
    induction l with
    | nil => intro β s R k; unfold FilesAre readWith; steps
    | cons x l ih =>
      intro β s R k
      unfold FilesAre readWith
      cases x with
      | nil =>
        rw [if_pos (by simp)]; dsimp only; steps; exact ih β s R _
      | cons c name =>
        by_cases h : c ∈ chars
        · have h1 : ¬ ∀ x, (c :: name).head? = some x → x ∉ chars := fun g => g c rfl h
          rw [if_neg h1]
          dsimp only [List.tail_cons]
          rw [if_neg (not_not_intro h)]
          steps
          rw [then_try]
          rw [bind_run]
          rcases run (W.openLines name) s with ⟨e | lines, s1⟩
          · dsimp only; rw [tries_error, tries_error]; failing
          · dsimp only; rw [tries_ok]
            have hb : ∀ R1 : Out (Exc U) (St ω U) (List PStr), (EachIs (fun t s R k => Then (run (W.convert P.id t) s) R k) lines s1 R1 fun r s => FilesAre W P chars d r.flatten (List PStr) s R1 fun r s => R1 = (.ok r, s)) ↔
                R1 = (do let l ← mapX (fun s => run (W.convert P.id s)) lines; readFiles W P chars d l.flatten : M ω U (List PStr)) s1 := by
              intro R1
              rw [← then_last]; steps
              rw [mapX_iff]
              exact then_congr fun r s => ihd _ _ s R1 _
            generalize (do let l ← mapX (fun s => run (W.convert P.id s)) lines; readFiles W P chars d l.flatten : M ω U (List PStr)) = body at hb ⊢
            have hex : ∀ Q : Out (Exc U) (St ω U) (List PStr) → Prop, (∃ R1, (EachIs (fun t s R k => Then (run (W.convert P.id t) s) R k) lines s1 R1 fun r s => FilesAre W P chars d r.flatten (List PStr) s R1 fun r s => R1 = (.ok r, s)) ∧ Q R1) ↔ Q (body s1) :=
              fun Q => ⟨fun ⟨R1, h1, h2⟩ => (hb R1).1 h1 ▸ h2, fun h => ⟨_, (hb _).2 rfl, h⟩⟩
            rw [hex]
            unfold finallyX
            rcases body s1 with ⟨r, s2⟩
            dsimp only
            rcases run (W.close name) s2 with ⟨e | u, s3⟩
            · dsimp only; rw [tries_error, tries_error]; failing
            · dsimp only; rw [tries_ok]
              cases r with
              | error e => rw [tries_error]; failing
              | ok mine => rw [tries_ok]; exact ih β s3 R _
        · rw [if_pos (by intro x hx; cases hx; exact h)]; dsimp only; rw [if_pos h]; steps; exact ih β s R _

/-! ### `_parse_known_args` and the methods -/

/-- The plan carried out: the uses of the actions in order, and then the error of the plan, if there is one. -/
def ExecIs (sub : Sub ω U) (p : Plan U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Seen → St ω U → Prop) : Prop :=
  FoldThen (fun r t s k => OneIs W P sub r t s R k) {} (takesOf p.1) s fun r s => match p.2 with
    | none => k r s
    | some (.act a m) => ErrorIs W a m s R
    | some (.none m) => R = (.error (.arg none m), s)
    | some (.exc e) => R = (.error e, s)
theorem exec_iff (sub : Sub ω U) (p : Plan U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Seen → St ω U → Prop) : ExecIs W P sub p s R k ↔ Then (execute W P sub p s) R k := by
  unfold ExecIs execute; steps
  rw [fold_iff (f := takeOne W P sub) (fun r t s k => one_iff W P sub r t s R k)]
  refine then_congr fun r s => ?_
  cases p.2 with
  | none => dsimp only; steps
  | some e => cases e with
    | act a m => exact error_iff W a m s R k
    | none m => dsimp only [bad]; steps
    | exc e => dsimp only [bad]; steps
/-- `_parse_known_args`: the arguments from files; the letters of all arguments, before any action; the plan; the required actions and groups; and what comes back are the extras of the plan. -/
def InnerIs (sub : Sub ω U) (depth : Nat) (mixed : Bool) (args : List PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List PStr → St ω U → Prop) : Prop :=
  let go (args : List PStr) (s : St ω U) : Prop := match classify W P args with
    | .error e => R = (.error e, s)
    | .ok l => ExecIs W P sub (plan P mixed l).1 s R fun r s => RequiredIs W P r s R fun s => GroupsAre W r P.mutex s R fun s => k (plan P mixed l).2 s
  match P.fromfile with
  | none => go args s
  | some c => FilesAre W P c depth args β s R go
theorem inner_iff (sub : Sub ω U) (depth : Nat) (mixed : Bool) (args : List PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List PStr → St ω U → Prop) :
    InnerIs W P sub depth mixed args s R k ↔ Then (parseInner W P sub depth mixed args s) R k := by
  unfold InnerIs parseInner
  have go : ∀ (args : List PStr) (s : St ω U), (match classify W P args with
      | .error e => R = (.error e, s)
      | .ok l => ExecIs W P sub (plan P mixed l).1 s R fun r s => RequiredIs W P r s R fun s => GroupsAre W r P.mutex s R fun s => k (plan P mixed l).2 s) ↔
      Then ((match classify W P args with
        | .error e => raise e
        | .ok l => do
          let r ← execute W P sub (plan P mixed l).1
          requireAll W P r
          requireGroups W r P.mutex
          pure (plan P mixed l).2 : M ω U (List PStr)) s) R k := by
    intro args s
    cases classify W P args with
    | error e => dsimp only; steps
    | ok l =>
      dsimp only; steps; rw [exec_iff]
      refine then_congr fun r s => ?_
      rw [required_iff]; refine then_congr fun _ s => ?_
      rw [groups_iff]
  cases P.fromfile with
  | none => dsimp only; steps; exact go args s
  | some c => dsimp only; steps; rw [files_iff]; exact then_congr fun args s => go args s
/-- `_parse_known_args2`: `sys.argv[1:]` for None; the defaults into the namespace; the parse. With `exit_on_error` an ArgumentError goes to `error` as a text, and if `error` comes back the arguments themselves are the extras. The
extras of the subparsers come after the others, and their attribute goes away. -/
def Known2Is (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) (mixed : Bool) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List PStr → St ω U → Prop) : Prop :=
  let last (e : List PStr) (s : St ω U) : Prop := k (e ++ s.unrec.getD []) { s with unrec := none }
  let go (args : List PStr) (s : St ω U) : Prop := Tries (parseInner W P sub depth mixed args { s with ns := startNs P s.ns }) last fun e s =>
    match e with
    | .arg n m => if P.exitOnError then Then (run (W.error P.id (argText n m)) s) R fun _ s => last args s else R = (.error e, s)
    | e => R = (.error e, s)
  match args with
  | none => Then (run W.argv s) R go
  | some l => go l s
theorem tries_then (r : Out (Exc U) (St ω U) γ) (R : Out (Exc U) (St ω U) β) (k : γ → St ω U → Prop) : Tries r k (fun e s => R = (.error e, s)) ↔ Then r R k := by
  rcases r with ⟨e | a, s⟩
  · rw [tries_error, then_error]
  · rw [tries_ok, then_ok]
theorem known2_iff (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) (mixed : Bool) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List PStr → St ω U → Prop) :
    Known2Is W P sub depth args mixed s R k ↔ Then (parseKnown2 W P sub depth args mixed s) R k := by
  unfold Known2Is parseKnown2
  have hlast : ∀ (e : List PStr) (s : St ω U), k (e ++ s.unrec.getD []) { s with unrec := none } ↔ Then ((match s.unrec with
      | some l => do
        change fun s => { s with unrec := none }
        pure (e ++ l)
      | none => pure e : M ω U (List PStr)) s) R k := by
    intro e s
    obtain ⟨ns, u, x⟩ := s
    cases u with
    | none => dsimp only; steps; simp
    | some l => dsimp only; steps; simp
  have go : ∀ (args : List PStr) (s : St ω U), (Tries (parseInner W P sub depth mixed args { s with ns := startNs P s.ns }) (fun e s => k (e ++ s.unrec.getD []) { s with unrec := none }) fun e s =>
      match e with
      | .arg n m => if P.exitOnError then Then (run (W.error P.id (argText n m)) s) R fun _ s => k (args ++ s.unrec.getD []) { s with unrec := none } else R = (.error e, s)
      | e => R = (.error e, s)) ↔ Then ((if P.exitOnError then tryX (parseInner W P sub depth mixed args) fun e => match e with
          | .arg n m => some (do
            run (W.error P.id (argText n m))
            pure args)
          | _ => none
        else parseInner W P sub depth mixed args : M ω U (List PStr)) { s with ns := startNs P s.ns }) R fun e s => k (e ++ s.unrec.getD []) { s with unrec := none } := by
    intro args s
    by_cases h : P.exitOnError = true
    · simp only [h, ite_true]; rw [then_try]
      refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
      cases e with
      | arg n m => dsimp only; steps
      | _ => rfl
    · simp only [h, ite_false, Bool.false_eq_true]; rw [← tries_then]
      refine tries_congr (fun _ _ => Iff.rfl) fun e s => ?_
      cases e <;> rfl
  cases args with
  | none =>
    dsimp only; steps; refine then_congr fun args s => (go args s).trans ?_
    rw [then_ite]; exact ite_iff (then_congr fun e s => hlast e s) (then_congr fun e s => hlast e s)
  | some args =>
    dsimp only; steps; refine (go args s).trans ?_
    rw [then_ite]; exact ite_iff (then_congr fun e s => hlast e s) (then_congr fun e s => hlast e s)
/-- `parse_known_intermixed_args`: a positional with `'...'` or `'A...'` is a TypeError, before anything else. -/
def MixedIs (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List PStr → St ω U → Prop) : Prop :=
  match (positionals P).find? fun a => decide (a.nargs = .parser ∨ a.nargs = .rem) with
  | some a => R = (.error (.py "TypeError" (cs ("parse_intermixed_args: positional arg with nargs=" ++ if a.nargs = .rem then "..." else "A..."))), s)
  | none => Known2Is W P sub depth args true s R k
theorem mixed_iff (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List PStr → St ω U → Prop) :
    MixedIs W P sub depth args s R k ↔ Then (parseKnownIntermixed W P sub depth args s) R k := by
  unfold MixedIs parseKnownIntermixed
  cases (positionals P).find? fun a => decide (a.nargs = .parser ∨ a.nargs = .rem) with
  | some a => dsimp only; steps
  | none => exact known2_iff ..
/-- The end of `parse_args` and `parse_intermixed_args`: extras are an error, with their text joined by spaces; with `exit_on_error` it goes to `error`, and if that comes back the namespace is returned all the same. -/
def NoExtrasIs (extras : List PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  if extras = [] then k s
  else if P.exitOnError then Then (run (W.error P.id (cs "unrecognized arguments: " ++ join [32] extras)) s) R fun _ s => k s
  else R = (.error (.arg none (cs "unrecognized arguments: " ++ join [32] extras)), s)
theorem noExtras_iff (e : List PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : NoExtrasIs W P e s R k ↔ Then (noExtras W P e s) R fun _ s => k s := by
  unfold NoExtrasIs noExtras; dsimp only; steps
def ArgsAre (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  Known2Is W P sub depth args false s R fun e s => NoExtrasIs W P e s R k
theorem args_iff (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) :
    ArgsAre W P sub depth args s R k ↔ Then (parseArgs W P sub depth args s) R fun _ s => k s := by
  unfold ArgsAre parseArgs parseKnown; steps; rw [known2_iff]; exact then_congr fun e s => noExtras_iff W P e s R k
def MixedArgsAre (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  MixedIs W P sub depth args s R fun e s => NoExtrasIs W P e s R k
theorem mixedArgs_iff (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) :
    MixedArgsAre W P sub depth args s R k ↔ Then (parseIntermixed W P sub depth args s) R fun _ s => k s := by
  unfold MixedArgsAre parseIntermixed; steps; rw [mixed_iff]; exact then_congr fun e s => noExtras_iff W P e s R k
end
end PyLean.CoreLibs.ArgMod
