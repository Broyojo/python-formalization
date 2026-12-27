import PyLean.CoreLibs.InspectMod.Details
import PyLean.CoreLibs.InspectMod.FilesReg
import PyLean.CoreLibs.Cli.Demo

/-! Lib/inspect.py, CPython 3.15.2: `_main`, :3459-3507, and the wrong functions for `getmodule`, `_get_details_for_cli`, `_render_details_for_cli` and `_main`. -/

namespace PyLean.CoreLibs.InspectMod.Cmd

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse
set_option linter.unusedSimpArgs false

/-- `importlib.import_module(name)`; `getattr(o, name)`; `type(e).__name__`, `str(e)`; `sys.stdout.reconfigure(errors='backslashreplace')`; `print(text)` to `sys.stdout` and to `sys.stderr`; the SystemExit of `sys.exit(v)`. -/
structure H (ω U : Type) extends G ω U where
  importM : PStr → M ω U U
  getP : U → PStr → M ω U U
  excName : Exc U → PStr
  excText : Exc U → M ω U PStr
  reconfigure : M ω U Unit
  out : PStr → M ω U Unit
  errOut : PStr → M ω U Unit
  exitWith : DV U → Exc U

/-- `attrs.split('.')`. -/
def dots : PStr → List PStr
  | [] => [[]]
  | c :: s => match dots s with | [] => [] | l :: r => if c = 46 then [] :: l :: r else (c :: l) :: r
section
variable {ω U β O V : Type} [DecidableEq U] (W : H ω U) (C : CliSys (Exc U) ω O V) (dec : Int → PStr)

def mainParser : Parser V where
  acts := [
    { opts := [cs "-h", cs "--help"], dest := "help", nargs := .zero, kind := .help, help := some (cs "show this help message and exit") },
    { opts := [], dest := "object", nargs := .opt, help := some (cs "The object to be analysed. It supports the `module:qualname` syntax") },
    { opts := [cs "-d", cs "--details"], dest := "details", nargs := .zero, kind := .const true, dflt := .bool false, help := some (cs "Display info about the module rather than its source code") }]
/-- What `parse_args` makes of the arguments. `object` is not optional; the model of Cli/Argparse.lean has only optional positionals, so one that got no value is here the error that stands for it in argparse, before that for arguments that are left. -/
def parseMain (V' : Argparse.Env V) (args : List PStr) : Except Stop (NS V) :=
  match loop V' mainParser (args.length + 1) (classify V' mainParser args) mainParser.start with
  | none => .error (.error [])
  | some (.error e) => .error e
  | some (.ok st) => if ((st.ns.get "object").getD .none).isNone then .error (.error (cs "the following arguments are required: object"))
    else if st.extras = [] then .ok st.ns else .error (.error (cs "unrecognized arguments: " ++ Argparse.join [32] st.extras))
def mainArgs : M ω U (NS V) := do
  C.newParser
  let l ← C.argv1
  match parseMain C.toEnv l with
  | .ok ns => return ns
  | .error .help => do C.printHelp mainParser; raise (C.sysExit 0)
  | .error (.error msg) => C.error mainParser msg
def walk : List PStr → U → M ω U U
  | [], o => pure o
  | p :: l, o => do walk l (← W.getP o p)
/-- `_main`, :3461-3507; `n` is the recursion limit, for `getsource`. -/
def mainO (n : Nat) (_ : Unit) : M ω U Unit := do
  W.reconfigure
  let ns ← mainArgs C
  let target := ns.str "object"
  let name := target.takeWhile (· ≠ 58)
  let m ← tryX (W.importM name) fun e => if W.isException e then some (do
      let t ← W.excText e
      W.errOut (cs "Failed to import " ++ name ++ cs " (" ++ W.excName e ++ cs ": " ++ t ++ cs ")")
      raise (C.sysExit 2)) else none
  let o ← (if 58 ∈ target then walk W (dots (afterColon target)) m else pure m)
  let d ← getDetails W.toG (m, target, o)
  if ns.bool "details" then do W.out (← render W.toG dec d)
  else match ← getT W.toG d "error" with
    | some e => raise (W.exitWith e)
    | none => do W.out (← getsource W.toF n o)

/-- The arguments are `sys.argv[1:]`. After `-h` the help is printed and the exit code is 0; after an error the usage and the message are printed and it is 2. -/
def ArgsIs (s : ω) (R : Out (Exc U) ω β) (k : NS V → ω → Prop) : Prop :=
  Then (C.newParser s) R fun _ s => Then (C.argv1 s) R fun l s => match parseMain C.toEnv l with
    | .ok ns => k ns s
    | .error .help => Then (C.printHelp mainParser s) R fun _ s => R = (.error (C.sysExit 0), s)
    | .error (.error m) => Then (C.printError mainParser m s) R fun _ s => R = (.error (C.sysExit 2), s)
/-- The attributes one after the other. -/
def Walk (R : Out (Exc U) ω β) (k : U → ω → Prop) : List PStr → U → ω → Prop
  | [], o, s => k o s
  | p :: l, o, s => Then (W.getP o p s) R (Walk R k l)
/-- The parts of a text that stand between its dots; none without a text. -/
def PartsOf : Option PStr → List PStr → Prop
  | none, parts => parts = []
  | some t, parts => parts ≠ [] ∧ (∀ p ∈ parts, 46 ∉ p) ∧ join [46] parts = t
/-- The errors of `sys.stdout` are set, then the options of `sys.argv[1:]` are read. The part of `object` in front of the first ':' is imported; an `Exception` there prints one line to `sys.stderr` and is the exit code 2. If there is a ':', the rest, cut at each '.', is looked up part by part, where an
exception passes. The details are made in any case. With `-d` they are printed; without it an error in them is the argument of the SystemExit, and else the source is printed. -/
def MainIs (n : Nat) (_ : Unit) (s : ω) (R : Out (Exc U) ω β) (k : Unit → ω → Prop) : Prop :=
  Then (W.reconfigure s) R fun _ s => ArgsIs C s R fun ns s => ∃ name rest,
    (58 ∉ name ∧ (ns.str "object" = name ∧ rest = none ∨ ∃ t, ns.str "object" = name ++ 58 :: t ∧ rest = some t)) ∧
    Tries (W.importM name s) (fun m s => ∃ parts, PartsOf rest parts ∧
        Walk W R (fun o s => DetailsIs W.toG (m, ns.str "object", o) s R fun d s =>
          if ns.bool "details" then RenderIs W.toG dec d s R fun t s => Then (W.out t s) R k
          else IfTrue W.toG R d "error" (fun e s => R = (.error (W.exitWith e), s)) (fun s => SourceIs W.toF n o s R fun t s => Then (W.out t s) R k) s) parts m s)
      fun e s => if W.isException e then Then (W.excText e s) R fun t s => Then (W.errOut (cs "Failed to import " ++ name ++ cs " (" ++ W.excName e ++ cs ": " ++ t ++ cs ")") s) R fun _ s => R = (.error (C.sysExit 2), s) else R = (.error e, s)

theorem args_iff (s : ω) (R : Out (Exc U) ω β) (k : NS V → ω → Prop) : ArgsIs C s R k ↔ Then (mainArgs C s) R k := by
  unfold ArgsIs mainArgs
  rw [then_bind]; refine then_congr fun _ s => ?_
  rw [then_bind]; refine then_congr fun l s => ?_
  cases parseMain C.toEnv l with
  | ok ns => dsimp only; rw [then_pure]
  | error e => cases e <;> simp only [CliSys.error, then_bind, then_raise]
theorem dots_ne : ∀ s, ∃ l r, dots s = l :: r
  | [] => ⟨_, _, rfl⟩
  | c :: s => by obtain ⟨l, r, e⟩ := dots_ne s; unfold dots; rw [e]; dsimp only; split <;> exact ⟨_, _, rfl⟩
theorem dots_is : ∀ s : PStr, (∀ p ∈ dots s, 46 ∉ p) ∧ join [46] (dots s) = s
  | [] => by simp [dots, join]
  | c :: s => by
    obtain ⟨l, r, e⟩ := dots_ne s
    have ⟨h1, h2⟩ := dots_is s
    unfold dots; rw [e] at h1 h2 ⊢; dsimp only
    by_cases hc : c = 46
    · rw [if_pos hc]; subst hc
      exact ⟨fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; · simp
                            · exact h1 p hp, by show [] ++ [46] ++ join [46] (l :: r) = _; rw [h2]; rfl⟩
    · rw [if_neg hc]
      refine ⟨fun p hp => ?_, ?_⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · simp only [List.mem_cons, not_or]; exact ⟨fun h => hc h.symm, h1 l (by simp)⟩
        · exact h1 p (by simp [hp])
      · cases r with
        | nil => simp only [join] at h2 ⊢; rw [h2]
        | cons a r => simp only [join, List.cons_append] at h2 ⊢; rw [h2]
theorem dots_app : ∀ (l s : PStr), 46 ∉ l → dots (l ++ 46 :: s) = l :: dots s
  | [], s, _ => by obtain ⟨f, r, e⟩ := dots_ne s; rw [List.nil_append]; conv => lhs; unfold dots
                   rw [e]; simp
  | c :: l, s, h => by
    simp only [List.mem_cons, not_or] at h; rw [List.cons_append]; conv => lhs; unfold dots
    rw [dots_app l s h.2]; dsimp only; rw [if_neg fun e => h.1 e.symm]
theorem dots_one : ∀ l : PStr, 46 ∉ l → dots l = [l]
  | [], _ => rfl
  | c :: l, h => by simp only [List.mem_cons, not_or] at h; unfold dots; rw [dots_one l h.2]; dsimp only; rw [if_neg fun e => h.1 e.symm]
theorem dots_join : ∀ t : List PStr, t ≠ [] → (∀ l ∈ t, 46 ∉ l) → dots (join [46] t) = t
  | [], h, _ => absurd rfl h
  | [x], _, h => by simp only [join]; exact dots_one x (h x (by simp))
  | x :: y :: t, _, h => by
    have : join [46] (x :: y :: t) = x ++ 46 :: join [46] (y :: t) := by simp [join]
    rw [this, dots_app x _ (h x (by simp)), dots_join (y :: t) (by simp) fun l hl => h l (List.mem_cons_of_mem _ hl)]
theorem dots_only (t : PStr) (p : List PStr) : (p ≠ [] ∧ (∀ x ∈ p, 46 ∉ x) ∧ join [46] p = t) ↔ p = dots t := by
  constructor
  · rintro ⟨a, b, rfl⟩; exact (dots_join p a b).symm
  · rintro rfl; obtain ⟨l, r, e⟩ := dots_ne t; exact ⟨by rw [e]; simp, dots_is t⟩
theorem take_self (p : Nat → Bool) : ∀ l : PStr, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: l, h => by rw [List.takeWhile_cons, if_pos (h a (by simp)), take_self p l fun x hx => h x (by simp [hx])]
theorem take_mem (p : Nat → Bool) : ∀ (l : PStr) (x : Nat), x ∈ l.takeWhile p → p x = true
  | [], x, h => by simp at h
  | a :: l, x, h => by
    rw [List.takeWhile_cons] at h; split at h
    · rcases List.mem_cons.1 h with rfl | h
      · assumption
      · exact take_mem p l x h
    · simp at h
theorem colon_only (t name : PStr) (rest : Option PStr) : (58 ∉ name ∧ (t = name ∧ rest = none ∨ ∃ u, t = name ++ 58 :: u ∧ rest = some u)) ↔
    name = t.takeWhile (· ≠ 58) ∧ rest = if 58 ∈ t then some (afterColon t) else none := by
  unfold afterColon
  constructor
  · rintro ⟨h, ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩⟩
    · have : ∀ x ∈ t, decide (x ≠ 58) = true := fun x hx => by simp; rintro rfl; exact h hx
      rw [if_neg h]; exact ⟨(take_self _ t this).symm, rfl⟩
    · have : ∀ x ∈ name, decide (x ≠ 58) = true := fun x hx => by simp; rintro rfl; exact h hx
      rw [if_pos (by simp), List.takeWhile_append_of_pos this, List.dropWhile_append_of_pos this]; simp
  · rintro ⟨rfl, rfl⟩
    have h1 : 58 ∉ t.takeWhile (· ≠ 58) := fun h => by simpa using take_mem _ _ _ h
    refine ⟨h1, ?_⟩
    by_cases h : 58 ∈ t
    · right; rw [if_pos h]; refine ⟨_, ?_, rfl⟩
      have e := List.takeWhile_append_dropWhile (p := fun x : Nat => decide (x ≠ 58)) (l := t)
      cases hd : t.dropWhile (fun x : Nat => decide (x ≠ 58)) with
      | nil => rw [hd, List.append_nil] at e; rw [e] at h1; exact absurd h h1
      | cons a r =>
        have := List.head?_dropWhile_not (p := fun x : Nat => decide (x ≠ 58)) (l := t)
        rw [hd] at this; simp at this; subst this
        rw [hd] at e; simpa using e.symm
    · left; rw [if_neg h]
      have : ∀ x ∈ t, decide (x ≠ 58) = true := fun x hx => by simp; rintro rfl; exact h hx
      exact ⟨(take_self _ t this).symm, rfl⟩
theorem colon_ex (t : PStr) (Q : PStr → Option PStr → Prop) : (∃ name rest, (58 ∉ name ∧ (t = name ∧ rest = none ∨ ∃ u, t = name ++ 58 :: u ∧ rest = some u)) ∧ Q name rest) ↔
    Q (t.takeWhile (· ≠ 58)) (if 58 ∈ t then some (afterColon t) else none) :=
  ⟨fun ⟨n, r, h, q⟩ => by obtain ⟨rfl, rfl⟩ := (colon_only t n r).1 h; exact q, fun q => ⟨_, _, (colon_only t _ _).2 ⟨rfl, rfl⟩, q⟩⟩
theorem walk_iff (R : Out (Exc U) ω β) (k : U → ω → Prop) : ∀ (l : List PStr) (o : U) (s : ω), Walk W R k l o s ↔ Then (walk W l o s) R k
  | [], o, s => by unfold Walk walk; rw [then_pure]
  | p :: l, o, s => by unfold Walk walk; rw [then_bind]; exact then_congr fun a s => walk_iff R k l a s
theorem main_iff (n : Nat) (i : Unit) (s : ω) (R : Out (Exc U) ω β) (k : Unit → ω → Prop) : MainIs W C dec n i s R k ↔ Then (mainO W C dec n i s) R k := by
  unfold MainIs mainO
  rw [then_bind]; refine then_congr fun _ s => ?_
  rw [then_bind, args_iff]; refine then_congr fun ns s => ?_
  refine (colon_ex (ns.str "object") _).trans ?_
  rw [then_bind, then_try]
  refine tries_congr (fun m s => ?_) fun e s => ?_
  · have hp : ∀ parts : List PStr, PartsOf (if 58 ∈ ns.str "object" then some (afterColon (ns.str "object")) else none) parts ↔ parts = if 58 ∈ ns.str "object" then dots (afterColon (ns.str "object")) else [] := fun parts => by
      split
      · exact dots_only _ _
      · exact Iff.rfl
    simp only [hp, exists_eq_left, walk_iff]
    have e : (if 58 ∈ ns.str "object" then walk W (dots (afterColon (ns.str "object"))) m else pure m) = walk W (if 58 ∈ ns.str "object" then dots (afterColon (ns.str "object")) else []) m := by split <;> rfl
    rw [e, then_bind]; refine then_congr fun o s => ?_
    rw [then_bind, details_iff]; refine then_congr fun d s => ?_
    rw [then_ite]; refine iteC ?_ ?_
    · rw [then_bind, render_iff]
    · rw [then_bind, ifTrue_iff]; refine then_congr fun x s => ?_
      cases x with
      | some e => dsimp only; rw [then_raise]
      | none => dsimp only; rw [then_bind, source_iff]
  · cases W.isException e
    · simp
    · simp only [if_true, then_bind, then_raise]
theorem mainE (n : Nat) : Only (MainIs W C dec n) (mainO W C dec n) := only (main_iff W C dec n)
end
end PyLean.CoreLibs.InspectMod.Cmd
