import PyLean.CoreLibs.ArgMod.Plan
import Lean.Elab.Tactic.Basic
import Lean.Meta.AppBuilder

/-!
`ArgumentParser(...)`, `add_argument(...)` and `parse_args(args)` for a command line without subparsers, `@file`s and actions of the user:
`parse_args` is the mirror of Plan.lean, whose only calls to the outside are here the program name, `sys.argv`, the help and the error.
The only type function is `int`.
-/

namespace PyLean.CoreLibs.ArgMod.Cmd

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod

/-- The objects: the class `int`, and an exception of the outside. -/
inductive CObj (E : Type) where
  | int | exn (e : E)
  deriving DecidableEq, Repr

open Lean Elab Tactic Meta in
/-- Closes `a = b` by computation, which the kernel does when it checks the proof. -/
elab "krfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "krfl: no equation"
  g.assign (← mkEqRefl a)

/-- What such a program needs from outside to read its arguments. -/
structure Shell (σ E : Type) where
  /-- `int(s)`: a value, or a ValueError. -/
  toInt : PStr → Option Int
  /-- `\d`. -/
  digit : Nat → Bool
  /-- `difflib.get_close_matches(v, choices, 1)`. -/
  closest : PStr → List PStr → Option PStr
  /-- What `ArgumentParser(...)` does outside: it reads `sys.argv[0]` and `sys.modules['__main__']` for the name in the usage. -/
  newParser : σ → Except E Unit × σ
  /-- `sys.argv[1:]`. -/
  argv : σ → Except E (List PStr) × σ
  /-- The usage and the line `prog: error: msg` on `sys.stderr`. -/
  printError : Parser (CObj E) → PStr → σ → Except E Unit × σ
  /-- The help on `sys.stdout`. -/
  printHelp : Parser (CObj E) → σ → Except E Unit × σ
  /-- The text of a `version` action on `sys.stdout`; for a parser without one it plays no part. -/
  printText : PStr → σ → Except E Unit × σ := fun _ s => (.ok (), s)

variable {σ E : Type}

/-- An operation of the outside inside argparse. -/
def ext {α : Type} (f : σ → Except E α × σ) : Op σ (CObj E) α := fun s => ((f s).1.mapError fun e => .user (.exn e), (f s).2)
/-- `parser.exit(n)` after an operation. -/
def thenExit {α : Type} (f : σ → Except E Unit × σ) (n : Int) : Op σ (CObj E) α := fun s =>
  match ext f s with
  | (.ok _, s) => (.error (.exit n), s)
  | (.error e, s) => (.error e, s)

/-- The outside for Plan.lean. What the parsers here cannot reach raises a RuntimeError. -/
def Shell.world (S : Shell σ E) (P : Parser (CObj E)) : World σ (CObj E) where
  callable _ := true
  call f s := match f, S.toInt s with
    | .int, some n => fun w => (.ok (.int n), w)
    | .int, none => fun w => (.error (.py "ValueError" (cs "~invalid literal for int()")), w)
    | _, _ => no
  repr _ := fun w => (.ok (cs "<class 'int'>"), w)
  str _ := fun w => (.ok (cs "<class 'int'>"), w)
  name _ := fun w => (.ok (some (cs "int")), w)
  eq _ _ := no
  contains _ _ := no
  elems _ := no
  truth _ := no
  copy _ := no
  append _ _ := no
  extend _ _ := no
  add1 _ := no
  same a b := a.same b
  closest := S.closest
  digit := S.digit
  isA _ _ := false
  error _ m := thenExit (S.printError P m) 2
  warning _ _ := no
  printHelp _ := ext (S.printHelp P)
  exit _ := fun w => (.error (.exit 0), w)
  printText _ t := ext (S.printText t)
  convert _ _ := no
  version _ := no
  argv := ext S.argv
  openLines _ := no
  close _ := no
  excText _ := []
  action _ _ _ _ _ := raise (.py "RuntimeError" (cs "~"))
where no {α : Type} : Op σ (CObj E) α := fun w => (.error (.py "RuntimeError" (cs "~")), w)

/-- `parser.parse_args(args)`: the namespace. The parsers here have no subparsers and no files, so the bound of their depth plays no part. -/
def readArgs [DecidableEq E] (S : Shell σ E) (P : Parser (CObj E)) (args : Option (List PStr)) : Op σ (CObj E) (NS (CObj E)) := fun s =>
  let r := parseArgs (S.world P) P (fun _ _ => Shell.world.no) 1 args { ext := s }
  (r.1.map fun _ => r.2.ns, r.2.ext)
/-- The parser is made, and then the arguments are read. -/
def command [DecidableEq E] (S : Shell σ E) (P : Parser (CObj E)) (args : Option (List PStr)) : Op σ (CObj E) (NS (CObj E)) := fun s =>
  match ext S.newParser s with
  | (.ok _, s) => readArgs S P args s
  | (.error e, s) => (.error e, s)

/-- A parser from its actions as `add_argument` makes them, `-h` first; `mutex` are the places of the mutually exclusive options. Each gets its place as identity. -/
def mkParser (acts : List (Act (CObj E))) (mutex : List Nat) : Parser (CObj E) :=
  let acts := { kind := .help, opts := [cs "-h", cs "--help"], dest := cs "help", nargs := .num 0, dflt := .str SUPPRESS
                help := some (cs "show this help message and exit") } :: acts
  let acts := acts.zipIdx.map fun (a, i) => { a with id := i }
  { acts := acts, optMap := acts.flatMap fun a => a.opts.map (·, a)
    mutex := if mutex = [] then [] else [{ acts := acts.filter fun a => decide (a.id ∈ mutex) }] }

/-- The attributes of the namespace that the programs read. -/
def text (ns : NS (CObj E)) (d : String) : PStr := match ns.lookup (cs d) with | some (.str s) => s | _ => []
def optText (ns : NS (CObj E)) (d : String) : Option PStr := match ns.lookup (cs d) with | some (.str s) => some s | _ => none
def flag (ns : NS (CObj E)) (d : String) : Bool := match ns.lookup (cs d) with | some (.bool b) => b | _ => false
def number (ns : NS (CObj E)) (d : String) : Int := match ns.lookup (cs d) with | some (.int n) => n | _ => 0
def optNumber (ns : NS (CObj E)) (d : String) : Option Int := match ns.lookup (cs d) with | some (.int n) => some n | _ => none

/-! ### Reading -/

/-- `args` give the options `o`, and nothing outside is asked. -/
def Gives {O : Type} [DecidableEq E] (S : Shell σ E) (P : Parser (CObj E)) (f : NS (CObj E) → O) (args : List PStr) (o : O) : Prop :=
  ∀ s, ((readArgs S P (some args) s).1.map f, (readArgs S P (some args) s).2) = (.ok o, s)
/-- `args` are refused: the usage and `prog: error: msg` are printed, and the exit status is 2. -/
def Refuses [DecidableEq E] (S : Shell σ E) (P : Parser (CObj E)) (args : List PStr) (msg : PStr) : Prop :=
  ∀ s, readArgs S P (some args) s = thenExit (S.printError P msg) 2 s

/-- A word that is no option: it is empty, does not begin with `-`, or is `-`. -/
def Dashless (w : PStr) : Prop := w.head? ≠ some 45 ∨ w = [45]
/-- Such a word, and not the text of `SUPPRESS`, which the model takes for `SUPPRESS`. -/
def Word (w : PStr) : Prop := Dashless w ∧ w ≠ SUPPRESS

theorem word_ne {w : PStr} (h : Dashless w) : w ≠ [45, 45] := by
  rintro rfl; rcases h with h | h
  · exact h rfl
  · cases h
theorem word_none {W : World σ (CObj E)} {P : Parser (CObj E)} {w : PStr} (hc : P.chars = [45]) (hd : P.optMap.lookup [45] = none) (h : Dashless w) :
    parseOptional W P w = .ok none := by
  unfold parseOptional
  rcases h with h | rfl
  · cases w with
    | nil => rfl
    | cons c l =>
      have : c ≠ 45 := fun e => h (by rw [e]; rfl)
      simp [hc, this]
  · simp [hc, hd]
theorem classify_word {W : World σ (CObj E)} {P : Parser (CObj E)} {w : PStr} (hc : P.chars = [45]) (hd : P.optMap.lookup [45] = none) (h : Dashless w) (l : List PStr) :
    classify W P (w :: l) = match classify W P l with | .error e => .error e | .ok ts => .ok (⟨w, .A, []⟩ :: ts) := by
  rw [classify, if_neg (word_ne h), word_none hc hd h]
  cases classify W P l <;> rfl
theorem classify_opt {W : World σ (CObj E)} {P : Parser (CObj E)} {w : PStr} {t : List (Tup (CObj E))} (hw : w ≠ [45, 45]) (h : parseOptional W P w = .ok (some t)) (l : List PStr) :
    classify W P (w :: l) = match classify W P l with | .error e => .error e | .ok ts => .ok (⟨w, .O, t⟩ :: ts) := by
  rw [classify, if_neg hw, h]
  cases classify W P l <;> rfl

/-- What comes after the letters of the words. -/
def onToks [DecidableEq E] (S : Shell σ E) (P : Parser (CObj E)) (l : List (Tok (CObj E))) : M σ (CObj E) (List PStr) := do
  let r ← execute (S.world P) P (fun _ _ => Shell.world.no) (plan P false l).1
  requireAll (S.world P) P r
  requireGroups (S.world P) r P.mutex
  pure (plan P false l).2
theorem inner_toks [DecidableEq E] {S : Shell σ E} {P : Parser (CObj E)} {args : List PStr} {l : List (Tok (CObj E))} (hf : P.fromfile = none)
    (h : classify (S.world P) P args = .ok l) : parseInner (S.world P) P (fun _ _ => Shell.world.no) 1 false args = onToks S P l := by
  have pb : ∀ {α β : Type} (a : α) (f : α → M σ (CObj E) β), ((pure a : M σ (CObj E) α) >>= f) = f a := fun _ _ => rfl
  unfold parseInner; simp only [hf, pb, h]; rfl

/-- `readArgs` from the letters on. -/
def fromToks [DecidableEq E] (S : Shell σ E) (P : Parser (CObj E)) (args : List PStr) (l : List (Tok (CObj E))) : Op σ (CObj E) (NS (CObj E)) := fun s =>
  let r := (do
    let e ← (do
      let args ← pure args
      change fun s => { s with ns := startNs P s.ns }
      let inner := onToks S P l
      let extras ← if P.exitOnError then tryX inner fun e => match e with
          | .arg n m => some (do
            run ((S.world P).error P.id (argText n m))
            pure args)
          | _ => none
        else inner
      let s ← peek
      match s.unrec with
      | some l => do
        change fun s => { s with unrec := none }
        pure (extras ++ l)
      | none => pure extras : M σ (CObj E) (List PStr))
    noExtras (S.world P) P e : M σ (CObj E) Unit) { ext := s }
  (r.1.map fun _ => r.2.ns, r.2.ext)
theorem read_toks [DecidableEq E] {S : Shell σ E} {P : Parser (CObj E)} {args : List PStr} {l : List (Tok (CObj E))} (hf : P.fromfile = none)
    (h : classify (S.world P) P args = .ok l) : readArgs S P (some args) = fromToks S P args l := by
  funext s
  unfold readArgs fromToks parseArgs parseKnown parseKnown2
  rw [← inner_toks hf h]
  krfl

/-! ### One action -/

section
variable [DecidableEq E] {S : Shell σ E} {P : Parser (CObj E)} {W : World σ (CObj E)} {sub : Sub σ (CObj E)}

/-- An option or a positional that stores the value of one word. -/
theorem take_store {a : Act (CObj E)} {x : PStr} {v : Val (CObj E)} {os : Option PStr} {r : Seen} (hv : getValues W P a [x] = pure v)
    (hs : v ≠ .str SUPPRESS) (hk : a.kind = .store) (hd : a.deprecated = false)
    (hc : ((conflicts P a).find? fun c => decide (c.id ∈ a.id :: r.nonDefault)) = none) :
    takeOne W P sub r ⟨a, [x], os⟩ = fun st => (.ok { all := a.id :: r.all, nonDefault := a.id :: r.nonDefault, warned := r.warned }, { st with ns := put a.dest v st.ns }) := by
  have pb : ∀ {α β : Type} (a : α) (f : α → M σ (CObj E) β), ((pure a : M σ (CObj E) α) >>= f) = f a := fun _ _ => rfl
  unfold takeOne takeAction callAction
  simp only [hd, hv, pb, hc, hk, Bool.false_eq_true, false_and, and_false, ite_false, ne_eq, List.cons_ne_nil, not_false_eq_true, or_true, ite_true]
  cases v with
  | str s =>
    have : s ≠ SUPPRESS := fun h => hs (by rw [h])
    simp only [this, ite_false]; rfl
  | _ => rfl

/-- One whose word is refused. -/
theorem take_bad {a : Act (CObj E)} {x : PStr} {os : Option PStr} {r : Seen} {e : Exc (CObj E)} (hv : getValues W P a [x] = raise e) (hd : a.deprecated = false) :
    takeOne W P sub r ⟨a, [x], os⟩ = raise e := by
  unfold takeOne takeAction
  simp only [hd, hv, Bool.false_eq_true, false_and, and_false, ite_false]
  rfl

theorem value_str {a : Act (CObj E)} {x : PStr} (ht : a.type = none) (hP : P.types = [(none, .ident)]) (hc : ∀ w, checkValue W P a (.str w) = pure ())
    (hn : a.nargs = .one ∨ a.nargs = .opt) : getValues W P a [x] = pure (.str x) := by
  have hg : getValue W P a x = pure (.str x) := by unfold getValue typeFn; rw [ht, hP]; rfl
  unfold getValues
  rw [if_neg (by simp), if_neg (by simp), if_pos ⟨rfl, hn⟩, show [x].headD [] = x from rfl, hg]
  show (checkValue W P a (.str x) >>= fun _ => (pure (.str x) : M σ (CObj E) (Val (CObj E)))) = _
  rw [hc]; rfl
theorem value_int {a : Act (CObj E)} {x : PStr} {n : Int} (ht : a.type = some .int) (hP : P.types = [(none, .ident)]) (hc : a.choices = .none)
    (hn : a.nargs = .one ∨ a.nargs = .opt) (hi : S.toInt x = some n) : getValues (S.world P) P a [x] = pure (.int n) := by
  have hg : getValue (S.world P) P a x = pure (.int n) := by
    unfold getValue typeFn; rw [ht, hP]
    show tryX (run ((S.world P).call .int x)) _ = _
    unfold Shell.world; simp only [hi]; rfl
  unfold getValues
  rw [if_neg (by simp), if_neg (by simp), if_pos ⟨rfl, hn⟩, show [x].headD [] = x from rfl, hg]
  show (checkValue (S.world P) P a (.int n) >>= fun _ => (pure (.int n) : M σ (CObj E) (Val (CObj E)))) = _
  unfold checkValue; rw [hc]; rfl
theorem value_noInt {a : Act (CObj E)} {x : PStr} (ht : a.type = some .int) (hP : P.types = [(none, .ident)]) (hn : a.nargs = .one ∨ a.nargs = .opt)
    (hi : S.toInt x = none) {name : PStr} (ha : actionName (S.world P) a = pure (some name)) :
    getValues (S.world P) P a [x] = raise (.arg (some name) (cs "invalid int value: " ++ repr x)) := by
  have hg : getValue (S.world P) P a x = raise (.arg (some name) (cs "invalid int value: " ++ repr x)) := by
    unfold getValue typeFn; rw [ht, hP]
    show tryX (run ((S.world P).call .int x)) (typeError (S.world P) a x) = _
    have : run ((S.world P).call .int x) = (raise (.py "ValueError" (cs "~invalid literal for int()")) : M σ (CObj E) (Val (CObj E))) := by
      unfold Shell.world; simp only [hi]; rfl
    rw [this]
    funext st
    show (match typeError (S.world P) a x (.py "ValueError" (cs "~invalid literal for int()")) with
      | some h => h st | none => (.error (.py "ValueError" (cs "~invalid literal for int()")), st)) = _
    unfold typeError tyText argError; rw [ht]
    dsimp only
    rw [if_pos (by simp [isExc])]
    show (actionName (S.world P) a >>= _) st = _
    rw [ha]; rfl
  unfold getValues
  rw [if_neg (by simp), if_neg (by simp), if_pos ⟨rfl, hn⟩, show [x].headD [] = x from rfl, hg]; rfl
end

/-- The end of `_parse_known_args`, after the actions of the plan `q`. -/
def finish [DecidableEq E] (S : Shell σ E) (P : Parser (CObj E)) (q : Plan (CObj E) × List PStr) (r : Seen) : M σ (CObj E) (List PStr) := do
  let r ← match q.1.2 with
    | some e => bad (S.world P) e
    | none => pure r
  requireAll (S.world P) P r
  requireGroups (S.world P) r P.mutex
  pure q.2
theorem onToks_plan [DecidableEq E] {S : Shell σ E} {P : Parser (CObj E)} {l : List (Tok (CObj E))} (q : Plan (CObj E) × List PStr) (ts : List (Take (CObj E)))
    (h : plan P false l = q) (ht : takesOf q.1.1 = ts) :
    onToks S P l = foldX (takeOne (S.world P) P fun _ _ => Shell.world.no) {} ts >>= finish S P q := by
  unfold onToks execute; rw [h, ht]
  funext s
  simp only [bind_run]
  rcases foldX (takeOne (S.world P) P fun _ _ => Shell.world.no) {} ts s with ⟨a | a, b⟩
  · krfl
  · unfold finish; dsimp only; cases q.1.2 <;> krfl
theorem onToks_takes [DecidableEq E] {S : Shell σ E} {P : Parser (CObj E)} {l : List (Tok (CObj E))} (ts : List (Take (CObj E))) (h : takesOf (plan P false l).1.1 = ts) :
    onToks S P l = foldX (takeOne (S.world P) P fun _ _ => Shell.world.no) {} ts >>= finish S P (plan P false l) := onToks_plan _ ts rfl h
/-- `--option=value` first: one piece. `chain` is by recursion on the length of the value, so that it does not compute by itself. -/
theorem plan_eq {P : Parser (CObj E)} {a : Act (CObj E)} {w os e : PStr} {rest : List (Tok (CObj E))} {sep : Option PStr} (h1 : matchArgument a [.A] = some 1) :
    plan P false (⟨w, .O, [⟨some a, os, sep, some e⟩]⟩ :: rest) =
      (before [.opt w [] [⟨a, [e], some os⟩] none] (loop P false (rest.length + 1) (positionals P) rest),
        extras (.opt w [] [⟨a, [e], some os⟩] none :: (loop P false (rest.length + 1) (positionals P) rest).1)) := by
  have hc : planOptional P w [⟨some a, os, sep, some e⟩] rest = .ok (.opt w [] [⟨a, [e], some os⟩] none, 0) := by
    unfold planOptional; dsimp only; rw [chain.eq_def]; simp only [h1]; rfl
  have hl : loop P false ((⟨w, .O, [⟨some a, os, sep, some e⟩]⟩ :: rest : List (Tok (CObj E))).length + 1) (positionals P) (⟨w, .O, [⟨some a, os, sep, some e⟩]⟩ :: rest) =
      before [.opt w [] [⟨a, [e], some os⟩] none] (loop P false (rest.length + 1) (positionals P) rest) := by
    rw [List.length_cons, loop]
    simp only [List.dropWhile_cons, List.takeWhile_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, not_false_eq_true, true_and, and_false, false_and, hc, List.nil_append,
      List.drop_zero, List.append_nil]
  unfold plan; rw [hl]; rfl

/-! ### The outcome of `parse_args` from that of its middle -/

section
variable [DecidableEq E] {S : Shell σ E} {P : Parser (CObj E)} {args : List PStr} {l : List (Tok (CObj E))} {s : σ}

/-- The state when the actions begin. -/
def begin_ (P : Parser (CObj E)) (s : σ) : St σ (CObj E) := { ns := startNs P [], ext := s }

theorem parse_fine (hf : P.fromfile = none) (he : P.exitOnError = true) (h : classify (S.world P) P args = .ok l) {ns : NS (CObj E)}
    (hr : onToks S P l (begin_ P s) = (.ok [], { ns := ns, ext := s })) : readArgs S P (some args) s = (.ok ns, s) := by
  rw [read_toks hf h]; unfold fromToks
  simp only [he, ite_true]
  simp only [bind_run, pure_run, change, tryX]
  unfold begin_ at hr
  rw [hr]; rfl
theorem parse_extras (hf : P.fromfile = none) (he : P.exitOnError = true) (h : classify (S.world P) P args = .ok l) {ns : NS (CObj E)} {x : PStr} {xs : List PStr}
    (hr : onToks S P l (begin_ P s) = (.ok (x :: xs), { ns := ns, ext := s })) :
    readArgs S P (some args) s = thenExit (S.printError P (cs "unrecognized arguments: " ++ join [32] (x :: xs))) 2 s := by
  rw [read_toks hf h]; unfold fromToks
  simp only [he, ite_true]
  simp only [bind_run, pure_run, change, tryX]
  unfold begin_ at hr
  rw [hr]
  simp only [peek, noExtras, List.cons_ne_nil, ite_false, he, ite_true, pure_run, run, Shell.world, thenExit, ext]
  rcases S.printError P (cs "unrecognized arguments: " ++ join [32] (x :: xs)) s with ⟨a | a, b⟩ <;> rfl
theorem parse_arg (hf : P.fromfile = none) (he : P.exitOnError = true) (h : classify (S.world P) P args = .ok l) {st : St σ (CObj E)} {n : Option PStr} {m : PStr}
    (hr : onToks S P l (begin_ P s) = (.error (.arg n m), st)) (hs : st.ext = s) :
    readArgs S P (some args) s = thenExit (S.printError P (argText n m)) 2 s := by
  rw [read_toks hf h]; unfold fromToks
  simp only [he, ite_true]
  simp only [bind_run, pure_run, change, tryX]
  unfold begin_ at hr
  rw [hr]
  subst hs
  simp only [bind_run, run, Shell.world, thenExit, ext]
  rcases S.printError P (argText n m) st.ext with ⟨a | a, b⟩ <;> rfl
theorem parse_exc (hf : P.fromfile = none) (he : P.exitOnError = true) (h : classify (S.world P) P args = .ok l) {st : St σ (CObj E)} {e : Exc (CObj E)}
    (hr : onToks S P l (begin_ P s) = (.error e, st)) (hn : ∀ n m, e ≠ .arg n m) : readArgs S P (some args) s = (.error e, st.ext) := by
  rw [read_toks hf h]; unfold fromToks
  simp only [he, ite_true]
  simp only [bind_run, pure_run, change, tryX]
  unfold begin_ at hr
  rw [hr]
  cases e <;> first | rfl | exact absurd rfl (hn _ _)

/-- `-h`: the help, and exit status 0. -/
theorem take_help {a : Act (CObj E)} {sub : Sub σ (CObj E)} {os : PStr} {r : Seen} (hk : a.kind = .help) (hd : a.deprecated = false) (ho : a.opts ≠ [])
    (hc : ((conflicts P a).find? fun c => decide (c.id ∈ a.id :: r.nonDefault)) = none) {v : Val (CObj E)} (hs : v ≠ .str SUPPRESS)
    (hv : getValues (S.world P) P a [] = pure v) (st : St σ (CObj E)) :
    takeOne (S.world P) P sub r ⟨a, [], some os⟩ st = ((thenExit (S.printHelp P) 0 st.ext).1, { st with ext := (thenExit (α := Seen) (S.printHelp P) 0 st.ext).2 }) := by
  have pb : ∀ {α β : Type} (a : α) (f : α → M σ (CObj E) β), ((pure a : M σ (CObj E) α) >>= f) = f a := fun _ _ => rfl
  unfold takeOne takeAction callAction
  simp only [hd, hv, pb, hc, hk, ho, Bool.false_eq_true, false_and, and_false, ite_false, ne_eq, not_false_eq_true, true_or, ite_true]
  have fin : (((run ((S.world P).printHelp P.id) >>= fun _ => run ((S.world P).exit P.id) : M σ (CObj E) Unit) >>= fun _ => (pure { all := a.id :: r.all, nonDefault := a.id :: r.nonDefault, warned := r.warned } : M σ (CObj E) Seen)) st) =
      ((thenExit (S.printHelp P) 0 st.ext).1, { st with ext := (thenExit (α := Seen) (S.printHelp P) 0 st.ext).2 }) := by
    simp only [bind_run, run, Shell.world, thenExit, ext]
    rcases S.printHelp P st.ext with ⟨a | a, b⟩ <;> rfl
  cases v with
  | str s =>
    have : s ≠ SUPPRESS := fun h => hs (by rw [h])
    simp only [this, ite_false]; exact fin
  | _ => exact fin
end

end PyLean.CoreLibs.ArgMod.Cmd
