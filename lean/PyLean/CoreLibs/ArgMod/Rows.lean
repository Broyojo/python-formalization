import PyLean.CoreLibs.ArgMod.Laws

/-! The rows of the parse, and wrong functions for each of them. -/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

/-! ### The statements -/

section
variable {ω U : Type} [DecidableEq U] (W : World ω U) (P : Parser U)
/-- For None the name is None: nothing is called and nothing changes. -/
def NameE (m : Option (Act U) → M ω U (Option PStr)) : Prop := (∀ s, m none s = (.ok none, s)) ∧ ∀ a, Exact (fun s R => NameIs W a s R fun v s => R = (.ok v, s)) (m (some a))
def ErrorE (m : Option (Act U) → PStr → M ω U Unit) : Prop := (∀ t s, m none t s = (.error (.arg none t), s)) ∧ ∀ a t, Exact (fun s R => ErrorIs W a t s R) (m (some a) t)
def ValueE (m : Act U → PStr → M ω U (Val U)) : Prop := ∀ a t, Exact (fun s R => ValueIs W P a t s R fun v s => R = (.ok v, s)) (m a t)
def CheckE (m : Act U → Val U → M ω U Unit) : Prop := ∀ a v, Exact (fun s R => CheckIs W P a v s R fun s => R = (.ok (), s)) (m a v)
def ValuesE (m : Act U → List PStr → M ω U (Val U)) : Prop := ∀ a l, Exact (fun s R => ValuesAre W P a l s R fun v s => R = (.ok v, s)) (m a l)
/-- `__call__` of the actions of the class `k`. -/
def ActionE (sub : Sub ω U) (k : Kind U) (m : Act U → Val U → Option PStr → M ω U Unit) : Prop :=
  ∀ a v os, a.kind = k → (k = .parsers → (strs v).isSome) → Exact (fun s R => ActionIs W P sub a v os s R fun s => R = (.ok (), s)) (m a v os)
def FilesE (m : PStr → Nat → List PStr → M ω U (List PStr)) : Prop := ∀ c d l, Exact (fun s R => FilesAre W P c d l (List PStr) s R fun v s => R = (.ok v, s)) (m c d l)
def InnerE (sub : Sub ω U) (m : Nat → Bool → List PStr → M ω U (List PStr)) : Prop := ∀ d b l, Exact (fun s R => InnerIs W P sub d b l s R fun v s => R = (.ok v, s)) (m d b l)
def Known2E (sub : Sub ω U) (m : Nat → Option (List PStr) → Bool → M ω U (List PStr)) : Prop := ∀ d l b, Exact (fun s R => Known2Is W P sub d l b s R fun v s => R = (.ok v, s)) (m d l b)
def KnownE (sub : Sub ω U) (m : Nat → Option (List PStr) → M ω U (List PStr)) : Prop := ∀ d l, Exact (fun s R => Known2Is W P sub d l false s R fun v s => R = (.ok v, s)) (m d l)
def MixedE (sub : Sub ω U) (m : Nat → Option (List PStr) → M ω U (List PStr)) : Prop := ∀ d l, Exact (fun s R => MixedIs W P sub d l s R fun v s => R = (.ok v, s)) (m d l)
def ArgsE (sub : Sub ω U) (m : Nat → Option (List PStr) → M ω U Unit) : Prop := ∀ d l, Exact (fun s R => ArgsAre W P sub d l s R fun s => R = (.ok (), s)) (m d l)
def MixedArgsE (sub : Sub ω U) (m : Nat → Option (List PStr) → M ω U Unit) : Prop := ∀ d l, Exact (fun s R => MixedArgsAre W P sub d l s R fun s => R = (.ok (), s)) (m d l)

theorem nameE : NameE W (nameOf W) := ⟨fun _ => rfl, fun a => exact_of fun s R k => name_iff W a s R k⟩
theorem errorE : ErrorE W (errorOf W) := ⟨fun _ _ => rfl, fun a t s R => (error_iff W a t s R _).trans (then_last ..)⟩
theorem valueE : ValueE W P (getValue W P) := fun a t => exact_of fun s R k => value_iff W P a t s R k
theorem checkE : CheckE W P (checkValue W P) := fun a v => exact_unit fun s R k => check_iff W P a v s R k
theorem valuesE : ValuesE W P (getValues W P) := fun a l => exact_of fun s R k => values_iff W P a l s R k
theorem actionE (sub : Sub ω U) (k : Kind U) : ActionE W P sub k (callAction W P sub) := fun a v os h hv => exact_unit fun s R k => action_iff W P sub a v os (fun e => hv (h ▸ e)) s R k
theorem filesE : FilesE W P (readFiles W P) := fun c d l => exact_of fun s R k => files_iff W P c d l _ s R k
theorem innerE (sub : Sub ω U) : InnerE W P sub (parseInner W P sub) := fun d b l => exact_of fun s R k => inner_iff W P sub d b l s R k
theorem known2E (sub : Sub ω U) : Known2E W P sub (parseKnown2 W P sub) := fun d l b => exact_of fun s R k => known2_iff W P sub d l b s R k
theorem knownE (sub : Sub ω U) : KnownE W P sub (parseKnown W P sub) := fun d l => exact_of fun s R k => known2_iff W P sub d l false s R k
theorem mixedE (sub : Sub ω U) : MixedE W P sub (parseKnownIntermixed W P sub) := fun d l => exact_of fun s R k => mixed_iff W P sub d l s R k
theorem argsE (sub : Sub ω U) : ArgsE W P sub (parseArgs W P sub) := fun d l => exact_unit fun s R k => args_iff W P sub d l s R k
theorem mixedArgsE (sub : Sub ω U) : MixedArgsE W P sub (parseIntermixed W P sub) := fun d l => exact_unit fun s R k => mixedArgs_iff W P sub d l s R k
end

/-! ### A small world -/

/-- The calls so far, the last one first. -/
abbrev Log := List PStr
def note (t : String) (l : Log) : Log := cs t :: l
def ty (n : Nat) (s : PStr) : Except (Exc Nat) (Val Nat) := match n with
  | 0 => match s with | [c] => if 48 ≤ c ∧ c ≤ 57 then .ok (.int (c - 48)) else .error (.py "ValueError" (cs "no")) | _ => .error (.py "ValueError" (cs "no"))
  | 1 => .error (.argType (cs "bad"))
  | 2 => .error (.py "KeyError" (cs "k"))
  | _ => .error (.py "TypeError" (cs "t"))
def T : World Log Nat where
  callable n := decide (n < 9)
  call n s := fun l => (ty n s, note "call" l)
  repr n := fun l => (.ok (cs ("<" ++ toString n ++ ">")), note "repr" l)
  str n := fun l => (.ok (cs (toString n)), note "str" l)
  name n := fun l => (.ok (if n = 3 then none else some (cs "int")), note "name" l)
  eq _ _ := fun l => (.ok false, note "eq" l)
  contains _ v := fun l => (.ok (match v with | .str s => decide (s = [98] ∨ s = [99]) | _ => false), note "in" l)
  elems _ := fun l => (.ok [.str [98], .str [99]], note "iter" l)
  truth _ := fun l => (.ok true, note "bool" l)
  copy n := fun l => (.ok (.other n), note "copy" l)
  append _ _ := fun l => (.ok (), note "append" l)
  extend _ _ := fun l => (.ok (), note "extend" l)
  add1 n := fun l => (.ok (.other (n + 1)), note "add" l)
  same a b := a.same b
  closest _ l := l.head?
  digit c := decide (48 ≤ c ∧ c ≤ 57)
  isA _ _ := false
  error _ t := fun l => (.error (.exit 2), t :: note "error" l)
  warning _ t := fun l => (.ok (), t :: note "warning" l)
  printHelp _ := fun l => (.ok (), note "help" l)
  exit _ := fun l => (.error (.exit 0), note "exit" l)
  printText _ t := fun l => (.ok (), t :: note "text" l)
  convert _ t := fun l => (.ok [t], note "convert" l)
  version _ := fun l => (.ok (cs "V"), note "version" l)
  argv := fun l => (.ok [cs "argv"], note "argv" l)
  openLines n := fun l => (if n = cs "no" then .error (.py "OSError" (cs "gone")) else .ok [cs "x", cs "@no"], note "open" l)
  close _ := fun l => (.ok (), note "close" l)
  excText e := match e with | .py _ t => t | _ => []
  action _ _ _ _ _ := pure ()
def Val.code : Val Nat → List Nat
  | .none => [0] | .bool b => [1, b.toNat] | .int n => [2, n.toNat] | .str s => 3 :: s.length :: s
  | .list l => 4 :: l.length :: codes l | .other u => [5, u]
where codes : List (Val Nat) → List Nat
  | [] => []
  | v :: l => v.code ++ codes l
/-- What can be seen of an outcome: the value by `f`, or the exception; the namespace; the extras of the subparsers; and the calls. -/
def see {α : Type} (f : α → List Nat) (r : Out (Exc Nat) (St Log Nat) α) : (List Nat ⊕ Exc Nat) × List (PStr × List Nat) × Option (List PStr) × Log :=
  ((match r.1 with | .ok a => .inl (f a) | .error e => .inr e), r.2.ns.map fun q => (q.1, q.2.code), r.2.unrec, r.2.ext)
theorem other {ω U α σ : Type} {P : St ω U → Out (Exc U) (St ω U) α → Prop} {m m' : M ω U α} (h : Exact P m) (s : St ω U) (f : Out (Exc U) (St ω U) α → σ) (hn : f (m' s) ≠ f (m s)) : ¬ Exact P m' :=
  fun g => hn (congrArg f ((h s _).1 ((g s _).2 rfl)))
def e0 : St Log Nat := { ext := [] }
def e1 : St Log Nat := { ns := [(cs "d", .int 5), (cs "l", .list [.int 1])], ext := [] }
def unit : Unit → List Nat := fun _ => []
def text : Option PStr → List Nat := fun o => o.getD [0]
def texts : List PStr → List Nat := fun l => l.flatMap (0 :: ·)

/-! ### Names, errors, values -/

def optA : Act Nat := { opts := [cs "-x"], dest := cs "d" }
def posA : Act Nat := { dest := cs "d" }
def orNone (f : Act Nat → M Log Nat (Option PStr)) : Option (Act Nat) → M Log Nat (Option PStr) | none => pure none | some a => f a
/-- Wrong: always the dest; a tuple always with commas; no choices; SUPPRESS as a metavar is the name; None raises, or is the text "None". -/
theorem nameWrong : ¬ NameE T (orNone fun a => pure (some a.dest)) ∧
    ¬ NameE T (orNone fun a => match a.metavar with | .tuple l => pure (some (join (cs ", ") l)) | _ => actionName T a) ∧
    ¬ NameE T (orNone fun a => if a.opts = [] ∧ a.metavar = .none ∧ a.dest = SUPPRESS then pure none else actionName T a) ∧
    ¬ NameE T (orNone fun a => match a.metavar with | .str m => if a.opts = [] then pure (some m) else actionName T a | _ => actionName T a) ∧
    ¬ NameE T (fun a => match a with | none => err "AttributeError" "'NoneType' object has no attribute 'option_strings'" | some a => actionName T a) ∧
    ¬ NameE T (fun a => match a with | none => pure (some (cs "None")) | some a => actionName T a) :=
  ⟨fun h => other ((nameE T).2 optA) e0 (see text) (by decide +kernel) (h.2 optA),
   fun h => other ((nameE T).2 { posA with metavar := .tuple [[1], [2]], nargs := .plus }) e0 (see text) (by decide +kernel) (h.2 _),
   fun h => other ((nameE T).2 { posA with dest := SUPPRESS, choices := .chars [97] }) e0 (see text) (by decide +kernel) (h.2 _),
   fun h => other ((nameE T).2 { posA with metavar := .str SUPPRESS }) e0 (see text) (by decide +kernel) (h.2 _),
   fun h => absurd (congrArg (see text) (h.1 e0)) (by decide +kernel), fun h => absurd (congrArg (see text) (h.1 e0)) (by decide +kernel)⟩
/-- Wrong: never a name; always the dest; another exception; None raises something else. -/
theorem errorWrong : ¬ ErrorE T (fun _ t => raise (.arg none t)) ∧ ¬ ErrorE T (fun a t => raise (.arg (a.map (·.dest)) t)) ∧ ¬ ErrorE T (fun _ t => raise (.argType t)) ∧
    ¬ ErrorE T (fun a t => match a with | none => err "AttributeError" "'NoneType' object has no attribute 'option_strings'" | some a => argError T a t) :=
  ⟨fun h => other ((errorE T).2 optA []) e0 (see unit) (by decide +kernel) (h.2 optA []), fun h => other ((errorE T).2 optA []) e0 (see unit) (by decide +kernel) (h.2 optA []),
   fun h => other ((errorE T).2 optA []) e0 (see unit) (by decide +kernel) (h.2 optA []), fun h => absurd (congrArg (see unit) (h.1 [] e0)) (by decide +kernel)⟩
/-- Wrong: an ArgumentTypeError is 'invalid TYPE value' too; a ValueError passes; every exception is an ArgumentError; the text stands in the error as it is. -/
theorem valueWrong : ¬ ValueE T {} (fun a s => match a.type with | some 1 => argError T a (cs "invalid int value: " ++ repr s) | _ => getValue T {} a s) ∧
    ¬ ValueE T {} (fun a s => match a.type with | some n => run (T.call n s) | none => pure (.str s)) ∧
    ¬ ValueE T {} (fun a s => tryX (getValue T {} a s) fun _ => some (argError T a (cs "invalid int value: " ++ repr s))) ∧
    ¬ ValueE T {} (fun a s => match a.type with | some 0 => tryX (run (T.call 0 s)) fun _ => some (do
        let n ← tyText T a.type
        argError T a (cs "invalid " ++ n ++ cs " value: " ++ s)) | _ => getValue T {} a s) :=
  ⟨fun h => other (valueE T {} { optA with type := some 1 } [97]) e0 (see Val.code) (by decide +kernel) (h _ _),
   fun h => other (valueE T {} { optA with type := some 0 } [97]) e0 (see Val.code) (by decide +kernel) (h _ _),
   fun h => other (valueE T {} { optA with type := some 2 } [97]) e0 (see Val.code) (by decide +kernel) (h _ _),
   fun h => other (valueE T {} { optA with type := some 0 } [97]) e0 (see Val.code) (by decide +kernel) (h _ _)⟩
def oneOf : Act Nat := { optA with choices := .other 0 }
/-- Wrong: no check; no suggestion; a suggestion when it is switched off; an error for a value that is a choice. -/
theorem checkWrong : ¬ CheckE T {} (fun _ _ => pure ()) ∧ ¬ CheckE T {} (fun a v => checkValue T { suggest := false } a v) ∧ ¬ CheckE T { suggest := false } (fun a v => checkValue T {} a v) ∧
    ¬ CheckE T {} (fun a v => argError T a (cs "invalid choice: " ++ repr (match v with | .str s => s | _ => []))) :=
  ⟨fun h => other (checkE T {} oneOf (.str [97])) e0 (see unit) (by decide +kernel) (h _ _), fun h => other (checkE T {} oneOf (.str [97])) e0 (see unit) (by decide +kernel) (h _ _),
   fun h => other (checkE T { suggest := false } oneOf (.str [97])) e0 (see unit) (by decide +kernel) (h _ _), fun h => other (checkE T {} oneOf (.str [98])) e0 (see unit) (by decide +kernel) (h _ _)⟩
/-- Wrong: `'?'` of a positional without an argument gives `const`; one argument is always a list; `'*'` without arguments is an empty list even with a default; only the first value is checked; the values are checked for `'...'` too. -/
theorem valuesWrong : ¬ ValuesE T {} (fun a l => if l = [] ∧ a.nargs = .opt then pure a.const else getValues T {} a l) ∧
    ¬ ValuesE T {} (fun a l => do pure (.list (← mapX (getValue T {} a) l))) ∧
    ¬ ValuesE T {} (fun a l => if l = [] ∧ a.nargs = .star then pure (.list []) else getValues T {} a l) ∧
    ¬ ValuesE T {} (fun a l => getValues T {} { a with nargs := if a.nargs = .plus then .parser else a.nargs } l) ∧
    ¬ ValuesE T {} (fun a l => getValues T {} { a with nargs := if a.nargs = .rem then .plus else a.nargs } l) :=
  ⟨fun h => other (valuesE T {} { posA with nargs := .opt, dflt := .int 3 } []) e0 (see Val.code) (by decide +kernel) (h _ _),
   fun h => other (valuesE T {} optA [[97]]) e0 (see Val.code) (by decide +kernel) (h _ _),
   fun h => other (valuesE T {} { posA with nargs := .star, dflt := .int 3 } []) e0 (see Val.code) (by decide +kernel) (h _ _),
   fun h => other (valuesE T {} { oneOf with nargs := .plus } [[98], [97]]) e0 (see Val.code) (by decide +kernel) (h _ _),
   fun h => other (valuesE T {} { oneOf with nargs := .rem } [[97]]) e0 (see Val.code) (by decide +kernel) (h _ _)⟩
/-- The row of the values. -/
def ValueRow : Prop := (∀ (ω U : Type) [DecidableEq U] (W : World ω U) (P : Parser U), NameE W (nameOf W) ∧ ErrorE W (errorOf W) ∧ ValueE W P (getValue W P) ∧ CheckE W P (checkValue W P) ∧ ValuesE W P (getValues W P))
theorem valueRow_proven : ValueRow := fun _ _ _ W P => ⟨nameE W, errorE W, valueE W P, checkE W P, valuesE W P⟩

/-! ### Actions -/

/-- The parsers of the small world: number 1 sets `s` and has an extra. -/
def subT : Sub Log Nat := fun n l w => (if n = 1 then .ok ([(cs "s", .int 1)], l) else .error (.exit 2), note "sub" w)
abbrev Call := Act Nat → Val Nat → Option PStr → M Log Nat Unit
def nothing : Call := fun _ _ _ => pure ()
def stores : Call := fun a v _ => setAttr a.dest v
def storesConst : Call := fun a _ _ => setAttr a.dest a.const
def fresh : Call := fun a v _ => setAttr a.dest (.list [v])
def nested : Call := fun a v _ => do
  match ← getAttr a.dest with
  | .list l => setAttr a.dest (.list (l ++ [v]))
  | _ => setAttr a.dest (.list [v])
def extA : Act Nat := { opts := [cs "-x"], dest := cs "l", const := .int 9 }
/-- For each class wrong bodies, and a call that shows it. -/
def wrongCalls : List (Kind Nat × List Call × Act Nat × Val Nat × Option PStr) := [
  (.store, [nothing, storesConst, fresh], extA, .int 4, some (cs "-x")),
  (.storeConst, [nothing, stores, fresh], extA, .list [], some (cs "-x")),
  (.append, [nothing, stores, fresh, fun a v os => callAction T {} subT { a with kind := .extend } v os], extA, .list [.int 4], some (cs "-x")),
  (.appendConst, [nothing, storesConst, nested], extA, .list [], some (cs "-x")),
  (.extend, [nothing, stores, nested], extA, .list [.int 4, .int 5], some (cs "-x")),
  (.count, [nothing, stores, fun a _ _ => setAttr a.dest (.int 1)], { extA with dest := cs "d" }, .list [], some (cs "-x")),
  (.help, [nothing, fun _ _ _ => run (T.printHelp 0), fun _ _ _ => run (T.exit 0)], extA, .list [], some (cs "-x")),
  (.version, [nothing, fun _ _ _ => run (T.exit 0), fun _ _ _ => do
    run (T.printText 0 (cs "V"))
    run (T.exit 0)], { extA with version := some (cs "W") }, .list [], some (cs "-x")),
  (.boolean, [nothing, fun a _ _ => setAttr a.dest (.bool true), stores], { extA with opts := [cs "--a", cs "--no-a"], neg := [cs "--no-a"] }, .list [], some (cs "--no-a")),
  (.parsers, [nothing, stores, fun a v _ => match strs v with
      | some (n, _) => setAttr a.dest (.str n)
      | none => pure (), fun a v os => do
    callAction T {} subT { a with kind := .parsers } v os
    change fun s => { s with unrec := none }], { posA with subs := [(cs "go", 1)] }, .list [.str (cs "go"), .str (cs "e")], none),
  (.parsers, [fun a v _ => match strs v with
      | some (n, l) => do
        setAttr a.dest (.str n)
        runSub subT 1 l
      | none => pure ()], { posA with subs := [(cs "go", 1)] }, .list [.str (cs "no")], none)]
theorem actionWrong : ∀ q ∈ wrongCalls, ∀ m ∈ q.2.1, ¬ ActionE T {} subT q.1 m := by
  have key : (wrongCalls.all fun q => decide (q.1 = .parsers → (strs q.2.2.2.1).isSome) && q.2.1.all fun m =>
      decide (see unit (m { q.2.2.1 with kind := q.1 } q.2.2.2.1 q.2.2.2.2 e1) ≠ see unit (callAction T {} subT { q.2.2.1 with kind := q.1 } q.2.2.2.1 q.2.2.2.2 e1))) = true := by decide +kernel
  intro q hq m hm h
  have := List.all_eq_true.1 key q hq
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at this
  obtain ⟨h1, h2⟩ := this
  exact other (actionE T {} subT q.1 { q.2.2.1 with kind := q.1 } q.2.2.2.1 q.2.2.2.2 rfl h1) e1 (see unit) (of_decide_eq_true (h2 m hm)) (h _ _ _ rfl h1)
def ActionRow : Prop := ∀ (ω U : Type) [DecidableEq U] (W : World ω U) (P : Parser U) (sub : Sub ω U) (k : Kind U), ActionE W P sub k (callAction W P sub)
theorem actionRow_proven : ActionRow := fun _ _ _ W P sub k => actionE W P sub k
end PyLean.CoreLibs.ArgMod
