import PyLean.TextLibs.Pdb.Show

/-! The laws of Pdb/Show.lean: values, and source lines -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset ddel strip)

/-- What x raises goes on, with its state; else k goes on with what it gives. -/
def Then {α β : Type} (x : Except E α × P) (k : α → P → Except E β × P) : Except E β × P := match x with
  | (.ok a, s) => k a s
  | (.error e, s) => (.error e, s)
theorem then_eq {α β : Type} (m : C α) (k : α → C β) (s : P) : (m >>= k) s = Then (m s) k := rfl
/-- The steps for the members of a list, in order, up to the first that raises -/
inductive Goes {α : Type} (step : α → P → Res) : List α → P → Res → Prop
  | done {s} : Goes step [] s (.ok (), s)
  | on {x r s s' y} : step x s = (.ok (), s') → Goes step r s' y → Goes step (x :: r) s y
  | stop {x r s s' e} : step x s = (.error e, s') → Goes step (x :: r) s (.error e, s')
theorem goes_each {α : Type} (step : α → C Unit) : ∀ (l : List α) s, Goes step l s (each step l s)
  | [], s => .done
  | x :: r, s => by
    show Goes step _ _ (Then (step x s) fun _ => each step r)
    rcases h : step x s with ⟨_ | _, s'⟩
    · exact .stop h
    · exact .on h (goes_each step r s')
theorem goes_unique {α : Type} {step : α → P → Res} {l s y} (h : Goes step l s y) : ∀ {z}, Goes step l s z → y = z := by
  induction h with
  | done => intro z h; cases h; rfl
  | on a _ ih => intro z h; cases h with
    | on b k => rw [a] at b; cases b; exact ih k
    | stop b => rw [a] at b; cases b
  | stop a => intro z h; cases h with
    | on b _ => rw [a] at b; cases b
    | stop b => rw [a] at b; cases b; rfl
theorem goes_eq {α : Type} {step : α → C Unit} {l s y} (h : Goes step l s y) : each step l s = y := goes_unique (goes_each step l s) h

/-! ### Values -/
theorem none_text : formatExc (noneRaised "f_globals").lines = cs "AttributeError: 'NoneType' object has no attribute 'f_globals'" := by decide +kernel
def ExcLaw (p : Option Raised → C Unit) : Prop := ∀ s, p none s = (.ok (), complain (cs "NoneType: None") s) ∧ ∀ r, p (some r) s = (.ok (), complain (formatExc r.lines) s)
theorem exc_proven : ExcLaw errorExc := fun s =>
  ⟨by show error (formatExc [cs "NoneType: None\n"]) s = _; rw [error_eq, show formatExc [cs "NoneType: None\n"] = cs "NoneType: None" by decide +kernel], fun r => error_eq _ s⟩
theorem exc_only {p : Option Raised → C Unit} (L : ExcLaw p) : p = errorExc := by
  funext r s; cases r with
  | none => rw [(L s).1, (exc_proven s).1]
  | some r => rw [(L s).2, (exc_proven s).2]
/-- `_getval`: eval in the current frame. Every exception is told, and raised again. -/
def GetvalLaw (p : Env → T → C Nat) : Prop := ∀ env arg s,
  (s.cur = none → p env arg s = (.error (noneAttr "f_globals"), complain (cs "AttributeError: 'NoneType' object has no attribute 'f_globals'") s)) ∧
  ∀ f, s.cur = some f → (∀ v, env.evalV s.tick arg f = .ok v → p env arg s = (.ok v, tock s)) ∧
    ∀ r, env.evalV s.tick arg f = .error r → p env arg s = (.error r.e, complain (formatExc r.lines) (tock s))
theorem getval_proven : GetvalLaw getval := fun env arg s => by
  refine ⟨fun h => ?_, fun f h => ⟨fun v h1 => ?_, fun r h1 => ?_⟩⟩
  · simp only [getval, h, then_eq, (exc_proven _).2, none_text, Then]; rfl
  · simp only [getval, h, h1]
  · simp only [getval, h, h1, then_eq, (exc_proven _).2, Then]; rfl
theorem getval_only {p : Env → T → C Nat} (L : GetvalLaw p) : p = getval := by
  funext env arg s
  have l := L env arg s; have m := getval_proven env arg s
  cases h : s.cur with
  | none => rw [l.1 h, m.1 h]
  | some f => cases h1 : env.evalV s.tick arg f with
    | ok v => rw [(l.2 f h).1 v h1, (m.2 f h).1 v h1]
    | error r => rw [(l.2 f h).2 r h1, (m.2 f h).2 r h1]
/-- `_getval_except`, with frame left out or None (none), which means the current frame: what is raised, a KeyboardInterrupt too, becomes an _rstr. -/
def ExceptLaw (p : Env → T → Option Nat → C Val) : Prop := ∀ env arg o s,
  (o = none → s.cur = none → p env arg o s = (.ok (.failed (cs "** raised AttributeError: 'NoneType' object has no attribute 'f_globals' **")), s)) ∧
  ∀ f, o = some f ∨ (o = none ∧ s.cur = some f) → (∀ v, env.evalV s.tick arg f = .ok v → p env arg o s = (.ok (.obj v), tock s)) ∧
    ∀ r, env.evalV s.tick arg f = .error r → p env arg o s = (.ok (.failed (cs "** raised " ++ formatExc r.lines ++ cs " **")), tock s)
def exceptO (env : Env) (arg : T) (o : Option Nat) : C Val := getvalExcept env arg o
theorem except_proven : ExceptLaw exceptO := fun env arg o s => by
  refine ⟨fun h h1 => ?_, fun f h => ?_⟩
  · simp only [exceptO, getvalExcept, h, h1, none_text]; rfl
  · rcases h with h | ⟨h, h1⟩
    · exact ⟨fun v h2 => by simp only [exceptO, getvalExcept, h, h2], fun r h2 => by simp only [exceptO, getvalExcept, h, h2]⟩
    · exact ⟨fun v h2 => by simp only [exceptO, getvalExcept, h, h1, h2], fun r h2 => by simp only [exceptO, getvalExcept, h, h1, h2]⟩
theorem except_only {p : Env → T → Option Nat → C Val} (L : ExceptLaw p) : p = exceptO := by
  funext env arg o s
  have l := L env arg o s; have m := except_proven env arg o s
  have key : ∀ f, o = some f ∨ (o = none ∧ s.cur = some f) → p env arg o s = exceptO env arg o s := fun f h => by
    cases h1 : env.evalV s.tick arg f with
    | ok v => rw [(l.2 f h).1 v h1, (m.2 f h).1 v h1]
    | error r => rw [(l.2 f h).2 r h1, (m.2 f h).2 r h1]
  cases ho : o with
  | some f => rw [← ho]; exact key f (.inl ho)
  | none => cases h : s.cur with
    | none => rw [← ho, l.1 ho h, m.1 ho h]
    | some f => rw [← ho]; exact key f (.inr ⟨ho, h⟩)
/-- `_msg_val_func`: nothing is raised; an exception of the expression, or of func, is told. -/
def MsgLaw (p : Env → T → (Nat → Nat → Except Raised T) → C Unit) : Prop := ∀ env arg func s r s1, getval env arg s = (r, s1) →
  (∀ e, r = .error e → p env arg func s = (.ok (), s1)) ∧
  ∀ v, r = .ok v → (∀ t, func s1.tick v = .ok t → p env arg func s = (.ok (), say t (tock s1))) ∧ ∀ q, func s1.tick v = .error q → p env arg func s = (.ok (), complain (formatExc q.lines) (tock s1))
theorem msg_proven : MsgLaw msgVal := fun env arg func s r s1 h => by
  refine ⟨fun e h1 => ?_, fun v h1 => ⟨fun t h2 => ?_, fun q h2 => ?_⟩⟩ <;> subst h1 <;> simp only [msgVal, h]
  · simp only [h2, message_eq]
  · simp only [h2, (exc_proven _).2]
theorem msg_only {p : Env → T → (Nat → Nat → Except Raised T) → C Unit} (L : MsgLaw p) : p = msgVal := by
  funext env arg func s
  rcases h : getval env arg s with ⟨r, s1⟩
  have l := L env arg func s r s1 h; have m := msg_proven env arg func s r s1 h
  cases r with
  | error e => rw [l.1 e rfl, m.1 e rfl]
  | ok v => cases h2 : func s1.tick v with
    | ok t => rw [(l.2 v rfl).1 t h2, (m.2 v rfl).1 t h2]
    | error q => rw [(l.2 v rfl).2 q h2, (m.2 v rfl).2 q h2]
/-- `_safe_repr`: an Exception of the repr becomes a text; a BaseException goes on. The repr of an _rstr is its text. -/
def ReprLaw (p : Env → Val → T → C T) : Prop := ∀ env x s,
  (∀ t, p env (.failed t) x s = (.ok t, s)) ∧
  ∀ n, (∀ t, env.reprV s.tick n = .ok t → p env (.obj n) x s = (.ok t, tock s)) ∧
    ∀ r, env.reprV s.tick n = .error r → (r.exc = true → p env (.obj n) x s = (.ok (cs "*** repr(" ++ x ++ cs ") failed: " ++ formatExc r.lines ++ cs " ***"), tock s)) ∧ (r.exc = false → p env (.obj n) x s = (.error r.e, tock s))
theorem repr_proven : ReprLaw safeRepr := fun env x s =>
  ⟨fun t => rfl, fun n => ⟨fun t h => by simp only [safeRepr, h], fun r h => ⟨fun h1 => by simp only [safeRepr, h, h1, if_true], fun h1 => by simp only [safeRepr, h, h1, Bool.false_eq_true, if_false]⟩⟩⟩
theorem repr_only {p : Env → Val → T → C T} (L : ReprLaw p) : p = safeRepr := by
  funext env v x s
  have l := L env x s; have m := repr_proven env x s
  cases v with
  | failed t => rw [l.1, m.1]
  | obj n => cases h : env.reprV s.tick n with
    | ok t => rw [(l.2 n).1 t h, (m.2 n).1 t h]
    | error r => cases h1 : r.exc with
      | true => rw [((l.2 n).2 r h).1 h1, ((m.2 n).2 r h).1 h1]
      | false => rw [((l.2 n).2 r h).2 h1, ((m.2 n).2 r h).2 h1]
/-- `displayhook`: nothing for None; else the repr, whose exception goes on. -/
def HookLaw (p : Env → Option Nat → C Unit) : Prop := ∀ env s, p env none s = (.ok (), s) ∧
  ∀ n, (∀ t, env.reprV s.tick n = .ok t → p env (some n) s = (.ok (), say t (tock s))) ∧ ∀ r, env.reprV s.tick n = .error r → p env (some n) s = (.error r.e, tock s)
theorem hook_proven : HookLaw displayhook := fun env s => ⟨rfl, fun n => ⟨fun t h => by simp only [displayhook, h, message_eq], fun r h => by simp only [displayhook, h]⟩⟩
theorem hook_only {p : Env → Option Nat → C Unit} (L : HookLaw p) : p = displayhook := by
  funext env v s
  cases v with
  | none => rw [(L env s).1, (hook_proven env s).1]
  | some n => cases h : env.reprV s.tick n with
    | ok t => rw [((L env s).2 n).1 t h, ((hook_proven env s).2 n).1 t h]
    | error r => rw [((L env s).2 n).2 r h, ((hook_proven env s).2 n).2 r h]
/-- `do_p` and `do_pp`: the usage for an empty argument; else the value with repr and with pprint.pformat -/
def PLaw (name : T) (func : Env → Nat → Nat → Except Raised T) (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (arg = [] → p env arg s = invalidArg env name [] s) ∧ (arg ≠ [] → p env arg s = msgVal env arg (func env) s)
theorem p_proven : PLaw (cs "do_p") Env.reprV doP := fun env arg s => ⟨fun h => by rw [doP, if_pos h, h], fun h => by rw [doP, if_neg h]⟩
theorem pp_proven : PLaw (cs "do_pp") Env.pretty doPp := fun env arg s => ⟨fun h => by rw [doPp, if_pos h, h], fun h => by rw [doPp, if_neg h]⟩
theorem p_eq {name func} {p q : Env → T → C Unit} (L : PLaw name func p) (M : PLaw name func q) : p = q := by
  funext env arg s
  by_cases h : arg = []
  · rw [(L env arg s).1 h, (M env arg s).1 h]
  · rw [(L env arg s).2 h, (M env arg s).2 h]
/-- One parameter: the value that f_locals has then, or 'undefined' -/
def ParamLaw (p : Env → Nat → List T → Nat → C Unit) : Prop := ∀ env f names i s,
  (names.length ≤ i → p env f names i s = (.error (err "IndexError" (cs "tuple index out of range")), s)) ∧
  ∀ name, names[i]? = some name →
    (dget name (env.locals s.tick f) = none → p env f names i s = (.ok (), say (name ++ cs " = *** undefined ***") s)) ∧
    ∀ v, dget name (env.locals s.tick f) = some v → p env f names i s = Then (safeRepr env (.obj v) name s) fun t s => (.ok (), say (name ++ cs " = " ++ t) s)
theorem param_proven : ParamLaw argLine := fun env f names i s => by
  refine ⟨fun h => ?_, fun name h => ⟨fun h1 => ?_, fun v h1 => ?_⟩⟩
  · unfold argLine; rw [List.getElem?_eq_none h]; rfl
  · unfold argLine; rw [h]; simp only [bind_eq, get_eq, h1]; exact message_eq _ _
  · unfold argLine; rw [h]; simp only [bind_eq, get_eq, h1]; rfl
/-- `do_args`: the parameters, positional and keyword-only, then `*args` and `**kwargs` if there are any -/
def ArgsLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (arg ≠ [] → p env arg s = invalidArg env (cs "do_args") arg s) ∧
  (arg = [] → (s.cur = none → p env arg s = (.error (noneAttr "f_code"), s)) ∧
    ∀ f, s.cur = some f → ∀ y, Goes (argLine env f (env.params f).names) (List.range ((env.params f).pos + (env.params f).kwonly + (env.params f).varargs.toNat + (env.params f).varkw.toNat)) s y → p env arg s = y)
theorem args_proven : ArgsLaw doArgs := fun env arg s => by
  refine ⟨fun h => by simp only [doArgs, if_pos h], fun h => ⟨fun h1 => ?_, fun f h1 y hy => ?_⟩⟩
  · simp only [doArgs, h, h1, ne_eq, not_true_eq_false, if_false]
  · rw [← goes_eq hy]
    simp only [doArgs, h, h1, ne_eq, not_true_eq_false, if_false]
    cases (env.params f).varargs <;> cases (env.params f).varkw <;> rfl
theorem args_only {p : Env → T → C Unit} (L : ArgsLaw p) : p = doArgs := by
  funext env arg s
  have l := L env arg s; have m := args_proven env arg s
  by_cases h : arg = []
  · cases h1 : s.cur with
    | none => rw [(l.2 h).1 h1, (m.2 h).1 h1]
    | some f => rw [(l.2 h).2 f h1 _ (goes_each _ _ _), (m.2 h).2 f h1 _ (goes_each _ _ _)]
  · rw [l.1 h, m.1 h]
def RetvalLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (arg ≠ [] → p env arg s = invalidArg env (cs "do_retval") arg s) ∧
  (arg = [] → (s.cur = none → p env arg s = (.error (noneAttr "f_locals"), s)) ∧
    ∀ f, s.cur = some f → (dget (cs "__return__") (env.locals s.tick f) = none → p env arg s = (.ok (), complain (cs "Not yet returned!") s)) ∧
      ∀ v, dget (cs "__return__") (env.locals s.tick f) = some v → p env arg s = Then (safeRepr env (.obj v) (cs "retval") s) fun t s => (.ok (), say t s))
theorem retval_proven : RetvalLaw doRetval := fun env arg s => by
  refine ⟨fun h => by simp only [doRetval, if_pos h], fun h => ⟨fun h1 => ?_, fun f h1 => ⟨fun h2 => ?_, fun v h2 => ?_⟩⟩⟩ <;> simp only [doRetval, h, h1, ne_eq, not_true_eq_false, if_false]
  · rw [h2]; exact error_eq _ _
  · rw [h2]; rfl
theorem retval_only {p : Env → T → C Unit} (L : RetvalLaw p) : p = doRetval := by
  funext env arg s
  have l := L env arg s; have m := retval_proven env arg s
  by_cases h : arg = []
  · cases h1 : s.cur with
    | none => rw [(l.2 h).1 h1, (m.2 h).1 h1]
    | some f => cases h2 : dget (cs "__return__") (env.locals s.tick f) with
      | none => rw [((l.2 h).2 f h1).1 h2, ((m.2 h).2 f h1).1 h2]
      | some v => rw [((l.2 h).2 f h1).2 v h2, ((m.2 h).2 f h1).2 v h2]
  · rw [l.1 h, m.1 h]
/-- Named word ans s y: what `__code__` gave settles the command, with y; none: it does not, and the command goes on. -/
inductive Named (word : T) (s : P) : Except Raised CodeV → Option Res → Prop
  | lacks {r : Raised} : r.exc = true → Named word s (.error r) none
  | raises {r : Raised} : r.exc = false → Named word s (.error r) (some (.error r.e, s))
  | false_ {c : CodeV} : c.truth = .ok false → Named word s (.ok c) none
  | odd {c : CodeV} {e} : c.truth = .error e → Named word s (.ok c) (some (.error e, s))
  | name {c : CodeV} {t} : c.truth = .ok true → c.name = .ok t → Named word s (.ok c) (some (.ok (), say (word ++ t) s))
  | nameless {c : CodeV} {e} : c.truth = .ok true → c.name = .error e → Named word s (.ok c) (some (.error e, s))
theorem named_some {word s ans y next} (h : Named word s ans (some y)) : named word ans next s = y := by
  cases h with
  | raises h => simp only [named, h, Bool.false_eq_true, if_false]; rfl
  | odd h => simp only [named, h]; rfl
  | name h h' => simp only [named, h, h', message_eq]
  | nameless h h' => simp only [named, h, h']; rfl
theorem named_none {word s ans next} (h : Named word s ans none) : named word ans next s = next s := by
  cases h with
  | lacks h => simp only [named, h, if_true]
  | false_ h => simp only [named, h]
theorem named_ex (word s ans) : ∃ y, Named word s ans y := by
  match ans with
  | .error r => cases h : r.exc with
    | true => exact ⟨_, .lacks h⟩
    | false => exact ⟨_, .raises h⟩
  | .ok c => match h : c.truth with
    | .error e => exact ⟨_, .odd h⟩
    | .ok false => exact ⟨_, .false_ h⟩
    | .ok true => cases h' : c.name with
      | ok t => exact ⟨_, .name h h'⟩
      | error e => exact ⟨_, .nameless h h'⟩
/-- `do_whatis`: a method, then a function, then a class, then the type. Only an Exception of the look for `__code__` is passed over. -/
def WhatisLaw (p : Env → T → C Unit) : Prop := ∀ env arg s,
  (arg = [] → p env arg s = invalidArg env (cs "do_whatis") [] s) ∧
  (arg ≠ [] → ∀ r s1, getval env arg s = (r, s1) → (∀ e, r = .error e → p env arg s = (.ok (), s1)) ∧
    ∀ v, r = .ok v →
      (∀ y, Named (cs "Method ") (tock s1) (env.method_ s1.tick v) (some y) → p env arg s = y) ∧
      (Named (cs "Method ") (tock s1) (env.method_ s1.tick v) none →
        (∀ y, Named (cs "Function ") (tock (tock s1)) (env.code_ (s1.tick + 1) v) (some y) → p env arg s = y) ∧
        (Named (cs "Function ") (tock (tock s1)) (env.code_ (s1.tick + 1) v) none →
          let s3 := tock (tock (tock s1))
          (∀ q, env.isType (s1.tick + 2) v = .error q → p env arg s = (.error q.e, s3)) ∧
          (env.isType (s1.tick + 2) v = .ok true → (∀ q, env.qual (s1.tick + 3) v = .error q → p env arg s = (.error q.e, tock s3)) ∧
            ∀ m q, env.qual (s1.tick + 3) v = .ok (m, q) → p env arg s = (.ok (), say (cs "Class " ++ m ++ cs "." ++ q) (tock s3))) ∧
          (env.isType (s1.tick + 2) v = .ok false → (∀ q, env.typeText (s1.tick + 3) v = .error q → p env arg s = (.error q.e, tock s3)) ∧
            ∀ t, env.typeText (s1.tick + 3) v = .ok t → p env arg s = (.ok (), say t (tock s3))))))
theorem whatis_eq {env : Env} {arg s v s1} (h : arg ≠ []) (h1 : getval env arg s = (.ok v, s1)) : doWhatis env arg s =
    named (cs "Method ") (env.method_ s1.tick v) (fun s => named (cs "Function ") (env.code_ s.tick v) (whatClass env v) (tock s)) (tock s1) := by
  simp only [doWhatis, if_neg h, h1]; rfl
theorem whatis_proven : WhatisLaw doWhatis := fun env arg s => by
  refine ⟨fun h => by simp only [doWhatis, if_pos h]; rw [h], fun h r s1 h1 => ⟨fun e h2 => ?_, fun v h2 => ?_⟩⟩
  · subst h2; simp only [doWhatis, if_neg h, h1]
  · subst h2
    rw [whatis_eq h h1]
    refine ⟨fun y h3 => named_some h3, fun h3 => ?_⟩
    rw [named_none h3]
    refine ⟨fun y h4 => named_some h4, fun h4 => ?_⟩
    have e : named (cs "Function ") (env.code_ (tock s1).tick v) (whatClass env v) (tock (tock s1)) = whatClass env v (tock (tock s1)) := named_none h4
    simp only [e]
    simp only [whatClass, bind_eq, ask]
    refine ⟨fun q h5 => ?_, fun h5 => ⟨fun q h6 => ?_, fun m q h6 => ?_⟩, fun h5 => ⟨fun q h6 => ?_, fun t h6 => ?_⟩⟩ <;>
      rw [show env.isType (tock (tock s1)).tick v = _ from h5] <;> simp only [orRaise, pure_eq, raise_eq, if_true, Bool.false_eq_true, if_false, bind_eq, ask]
    · rw [show env.qual (tock (tock (tock s1))).tick v = _ from h6]; rfl
    · rw [show env.qual (tock (tock (tock s1))).tick v = _ from h6]; rfl
    · rw [show env.typeText (tock (tock (tock s1))).tick v = _ from h6]; rfl
    · rw [show env.typeText (tock (tock (tock s1))).tick v = _ from h6]; rfl
theorem whatis_only {p : Env → T → C Unit} (L : WhatisLaw p) : p = doWhatis := by
  funext env arg s
  have l := L env arg s; have m := whatis_proven env arg s
  by_cases h : arg = []
  · rw [l.1 h, m.1 h]
  · rcases h1 : getval env arg s with ⟨r, s1⟩
    have l := l.2 h r s1 h1; have m := m.2 h r s1 h1
    cases r with
    | error e => rw [l.1 e rfl, m.1 e rfl]
    | ok v =>
      have l := l.2 v rfl; have m := m.2 v rfl
      obtain ⟨y, hy⟩ := named_ex (cs "Method ") (tock s1) (env.method_ s1.tick v)
      cases y with
      | some y => rw [l.1 y hy, m.1 y hy]
      | none =>
        have l := l.2 hy; have m := m.2 hy
        obtain ⟨y, hy⟩ := named_ex (cs "Function ") (tock (tock s1)) (env.code_ (s1.tick + 1) v)
        cases y with
        | some y => rw [l.1 y hy, m.1 y hy]
        | none =>
          have l := l.2 hy; have m := m.2 hy
          match h2 : env.isType (s1.tick + 2) v with
          | .error q => rw [l.1 q h2, m.1 q h2]
          | .ok true => match h3 : env.qual (s1.tick + 3) v with
            | .error q => rw [(l.2.1 h2).1 q h3, (m.2.1 h2).1 q h3]
            | .ok (a, b) => rw [(l.2.1 h2).2 a b h3, (m.2.1 h2).2 a b h3]
          | .ok false => match h3 : env.typeText (s1.tick + 3) v with
            | .error q => rw [(l.2.2 h2).1 q h3, (m.2.2 h2).1 q h3]
            | .ok t => rw [(l.2.2 h2).2 t h3, (m.2.2 h2).2 t h3]
end PyLean.TextLibs.Pdb
