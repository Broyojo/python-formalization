import PyLean.CoreLibs.ArgMod.BuildRows3

/-! More wrong functions for the containers. -/

namespace PyLean.CoreLibs.ArgMod.Build

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod PyLean.CoreLibs.ArgMod.Small

def kwC : Attrs Nat → List Nat := codeA
/-- Wrong: `required` is taken; `nargs=0` is taken; every positional is required. -/
theorem posWrong : ¬ PosE T (fun i => positionalKw T i.1 (i.2.filter fun q => q.1 ≠ "required")) ∧ ¬ PosE T (fun i => if (i.2.lookup "required").isSome then positionalKw T i.1 i.2 else pure (put "dest" (.str i.1) (put "required" (.bool true) i.2))) ∧
    ¬ PosE T (fun i => do pure (put "required" (.bool true) (← positionalKw T i.1 i.2))) :=
  ⟨noV (posE T) (cs "p", [("required", .bool true)]) se (seeB kwC) (by decide +kernel), noV (posE T) (cs "p", [("nargs", .int 0)]) se (seeB kwC) (by decide +kernel), noV (posE T) (cs "p", [("nargs", .str (cs "*"))]) se (seeB kwC) (by decide +kernel)⟩
def dash (d : PStr) : PStr := d.map fun x => if x = 45 then 95 else x
/-- Wrong: the dest of the first option string; `-` stays; a dest that is given is not used; no look at the prefix. -/
theorem optWrong : ¬ OptE (ω := Log) (U := Nat) (fun i => optionalKw i.1 (i.2.1.take 1) i.2.2) ∧ ¬ OptE (ω := Log) (U := Nat) (fun i => match i.2.1 with | [o] => pure (put "dest" (.str (lstrip i.1 o)) i.2.2) | _ => optionalKw i.1 i.2.1 i.2.2) ∧
    ¬ OptE (ω := Log) (U := Nat) (fun i => optionalKw i.1 i.2.1 (i.2.2.filter fun q => q.1 ≠ "dest")) ∧ ¬ OptE (ω := Log) (U := Nat) (fun i => pure (put "dest" (.str (dash ((destOf i.1 i.2.1).getD []))) i.2.2)) :=
  ⟨noV optE ([45], [cs "-f", cs "--foo"], []) se (seeB kwC) (by decide +kernel), noV optE ([45], [cs "--a-b"], []) se (seeB kwC) (by decide +kernel), noV optE ([45], [cs "--ab"], [("dest", .str (cs "x"))]) se (seeB kwC) (by decide +kernel),
   noV optE ([45], [cs "+x"], []) se (seeB kwC) (by decide +kernel)⟩
def nh (h : String) : Node Nat := { attrs := [("dest", .str (cs "d")), ("help", .str (cs h))] }
/-- Wrong: no check; a check for groups too; every exception is a ValueError; the KeyError passes. -/
theorem helpWrong : ¬ HelpE T SB (fun _ => pure ()) ∧ ¬ HelpE T SB (fun i => call (SB.expand i.2)) ∧ ¬ HelpE T SB (fun i => tryX (checkHelp T SB i.1 i.2) fun _ => some (errB "ValueError" (cs "badly formed help string"))) :=
  ⟨noU (helpE T SB) (0, nh "h") se (seeB unit) (by decide +kernel), noU (helpE T SB) (2, nh "h") se (seeB unit) (by decide +kernel), noU (helpE T SB) (0, nh "!") se (seeB unit) (by decide +kernel)⟩
/-- `hex` is registered for the object 1, a callable. -/
def sHex : BSt Log Nat := after do
  world0 "error"
  registerType 3 (.str (cs "hex")) (.other 1)
/-- Wrong: the default of the parser is not used; a container that is always the parser; no check of the type; no check of a positional without arguments; the action is made but not added; no str is a type; a list as the action is unknown, not a TypeError. -/
theorem argWrong : ¬ ArgE T SB (fun i => do
      setB fun s => s.onCore i.1 fun k => { k with defaults := [] }
      addArgument T SB i.1 i.2.1 i.2.2) ∧ ¬ ArgE T SB (fun i => addArgument T SB 0 i.2.1 i.2.2) ∧ ¬ ArgE T SB (fun i => addArgument T SB i.1 i.2.1 (i.2.2.filter fun q => q.1 ≠ "type")) ∧
    ¬ ArgE T SB (fun i => addArgument T SB i.1 i.2.1 (i.2.2.filter fun q => q.1 ≠ "action")) ∧ ¬ ArgE T SB (fun i => do
      let n ← addArgument T SB i.1 i.2.1 i.2.2
      setB fun _ => se
      pure n) ∧ ¬ ArgE T SB (fun i => match i.2.2.lookup "type" with
      | some (.str t) => errB "TypeError" (repr t ++ cs " is not callable")
      | _ => addArgument T SB i.1 i.2.1 i.2.2) ∧ ¬ ArgE T SB (fun i => match i.2.2.lookup "action" with
      | some (.list _) => errB "ValueError" (cs "unknown action []")
      | _ => addArgument T SB i.1 i.2.1 i.2.2) :=
  ⟨noV (argE T SB) (0, [cs "-z"], []) (setSt 0 [(cs "z", .int 5)] se) (seeB one) (by decide +kernel), noV (argE T SB) (3, [cs "-z"], []) se (seeB one) (by decide +kernel), noV (argE T SB) (0, [cs "-z"], [("type", .int 3)]) se (seeB one) (by decide +kernel),
   noV (argE T SB) (0, [cs "z"], flag) se (seeB one) (by decide +kernel), noV (argE T SB) (0, [cs "-z"], []) se (seeB one) (by decide +kernel), noV (argE T SB) (0, [cs "-z"], [("type", .str (cs "hex"))]) sHex (seeB one) (by decide +kernel),
   noV (argE T SB) (0, [cs "-z"], [("action", .list [])]) se (seeB one) (by decide +kernel)⟩
/-- Wrong: nothing is registered; the object is registered for None; None is registered instead of the object. -/
theorem registerWrong : ¬ RegisterLaw (fun _ _ _ _ _ _ => pure ()) ∧ ¬ RegisterLaw (fun _ _ _ c _ o => registerType c .none o) ∧ ¬ RegisterLaw (fun _ _ _ c v _ => registerType c v .none) := by
  have key (f : ∀ (ω U : Type) [DecidableEq U], Nat → Val U → Val U → BM ω U Unit) (hn : seeB unit (checkType T SB ((f Log Nat 0 (.str (cs "hex")) (.other 1) se).2.core 0) (.str (cs "hex")) se) ≠ seeB unit (.ok (), se)) : ¬ RegisterLaw f := fun h =>
    hn (congrArg (seeB unit) (h Log Nat T SB se 0 0 (.str (cs "hex")) 1 (by decide +kernel) rfl (by simp) (by decide) (by decide) se))
  exact ⟨key _ (by decide +kernel), key _ (by decide +kernel), key _ (by decide +kernel)⟩
def full0 : B Unit := do
  let _ ← newParser T SB { chars := cs "+", argDefault := .int 7, handler := cs "resolve", color := .bool false, cls := .int 4 } []
  pure ()
def sf : BSt Log Nat := after full0
def g0 (o : GOpts Nat) : GroupArg Nat := (0, o)
/-- Wrong constructors of a group: the handler is always 'error'; its own lists; the prefix characters are `-`; without the description. With `prefix_chars`: no warning; the warning after the check of the handler; the keyword has no effect; nor has `argument_default`. The same for the exclusive group, which is always, or never, required. -/
theorem initWrong : (¬ InitE SB .group (fun i => newGroup SB i.1 .group { i.2 with handler := some (i.2.handler.getD (cs "error")) }) ∧ ¬ InitE SB .group (fun i => do
        let g ← newGroup SB i.1 .group i.2
        setB fun s => { s.onCont g fun c => { c with core := s.cores.length } with cores := s.cores ++ [{}] }
        pure g) ∧ ¬ InitE SB .group (fun i => do
        let g ← newGroup SB i.1 .group i.2
        setB fun s => s.onCont g fun c => { c with chars := [45] }
        pure g) ∧ ¬ InitE SB .group (fun i => newGroup SB i.1 .group { i.2 with description := .none })) ∧
    (¬ InitE SB .group (fun i => newGroup { SB with host := { HT with warn := fun _ _ _ l => (.ok (), l) } } i.1 .group i.2) ∧ ¬ InitE SB .group (fun i => do
        let _ ← getHandler (i.2.handler.getD (cs "error"))
        newGroup SB i.1 .group i.2) ∧ ¬ InitE SB .group (fun i => do
        let s ← getB
        let g ← newGroup SB i.1 .group i.2
        setB fun t => t.onCont g fun c => { c with chars := (s.cont i.1).chars }
        pure g) ∧ ¬ InitE SB .group (fun i => newGroup SB i.1 .group { i.2 with argDefault := none })) ∧
    (¬ InitE SB (.mutex 0 true) (fun i => newGroup SB i.1 (.mutex 0 false) i.2) ∧ ¬ InitE SB (.mutex 0 false) (fun i => newGroup SB i.1 (.mutex 0 true) i.2) ∧
      ¬ InitE SB (.mutex 0 true) (fun i => newGroup SB i.1 .group i.2)) :=
  ⟨⟨noV (initE SB .group) (g0 {}) sf (seeB one) (by decide +kernel), noV (initE SB .group) (g0 {}) sf (seeB one) (by decide +kernel), noV (initE SB .group) (g0 {}) sf (seeB one) (by decide +kernel), noV (initE SB .group) (g0 { description := .int 1 }) sf (seeB one) (by decide +kernel)⟩,
   ⟨noV (initE SB .group) (g0 { chars := some (cs "/") }) sf (seeB one) (by decide +kernel), noV (initE SB .group) (g0 { chars := some (cs "/"), handler := some (cs "x") }) sf (seeB one) (by decide +kernel), noV (initE SB .group) (g0 { chars := some (cs "/") }) sf (seeB one) (by decide +kernel),
    noV (initE SB .group) (g0 { argDefault := some (.int 1) }) sf (seeB one) (by decide +kernel)⟩,
   noV (initE SB (.mutex 0 true)) (g0 {}) sf (seeB one) (by decide +kernel), noV (initE SB (.mutex 0 false)) (g0 {}) sf (seeB one) (by decide +kernel), noV (initE SB (.mutex 0 true)) (g0 {}) sf (seeB one) (by decide +kernel)⟩
/-- Wrong: the parser does not know the group; without the title; an argument group takes a group too; an exclusive group in an exclusive one; the parser does not know it; never required. -/
theorem groupWrong : (¬ GroupE SB (fun i => newGroup SB i.1 .group i.2) ∧ ¬ GroupE SB (fun i => addGroup SB i.1 { i.2 with title := none }) ∧ ¬ GroupE SB (fun i => addGroup SB i.1 { i.2 with handler := none }) ∧
      ¬ GroupE SB (fun i => addGroup SB 0 i.2)) ∧
    (¬ MutexE SB (fun i => newGroup SB i.1 (.mutex i.1 i.2) {}) ∧ ¬ MutexE SB (fun i => addMutex SB i.1 false) ∧ ¬ MutexE SB (fun i => addMutex SB 0 i.2)) :=
  ⟨⟨noV (groupE SB) (0, { title := some (cs "t") }) se (seeB one) (by decide +kernel), noV (groupE SB) (0, { title := some (cs "t") }) se (seeB one) (by decide +kernel), noV (groupE SB) (0, { handler := some (cs "x") }) se (seeB one) (by decide +kernel), noV (groupE SB) (3, {}) se (seeB one) (by decide +kernel)⟩,
   noV (mutexE SB) (0, true) se (seeB one) (by decide +kernel), noV (mutexE SB) (0, true) se (seeB one) (by decide +kernel), noV (mutexE SB) (4, true) se (seeB one) (by decide +kernel)⟩
def sc : BSt Log Nat := after (child "error")
/-- Wrong: only the actions; without the exclusive groups; without the groups; the defaults of the parent too. -/
theorem contWrong : ¬ ContE T SB (fun i => do
      let s ← getB
      eachX (fun a => addAction T a i.1) (s.core i.2).acts) ∧ ¬ ContE T SB (fun i => do
      setB fun s => s.onCore i.2 fun k => { k with mutex := [] }
      addContainer T SB i.1 i.2) ∧ ¬ ContE T SB (fun i => do
      setB fun s => s.onCont i.2 fun k => { k with groups := [] }
      addContainer T SB i.1 i.2) ∧ ¬ ContE T SB (fun i => newParser.take T SB i.1 i.2) :=
  ⟨noU (contE T SB) (6, 0) sc (seeB unit) (by decide +kernel), noU (contE T SB) (6, 0) sc (seeB unit) (by decide +kernel), noU (contE T SB) (6, 0) sc (seeB unit) (by decide +kernel), noU (contE T SB) (6, 0) (setSt 0 [(cs "z", .int 5)] sc) (seeB unit) (by decide +kernel)⟩
def po : Opts_ Nat := { chars := cs "+", argDefault := .int 7, handler := cs "resolve", description := .int 3 }
/-- `m`, and then a change of what the new parser keeps. -/
def thenAttr (n : String) (v : Val Nat) (i : Opts_ Nat × List (Option Nat)) : B Nat := do
  let p ← newParser T SB i.1 i.2
  setB fun s => s.onCont p fun c => { c with attrs := put n v c.attrs }
  pure p
def off : Val Nat := .bool false
def keeps : Opts_ Nat := { addHelp := false, prog := some (cs "p"), usage := .int 1, epilog := .int 2, formatter := .int 3, fromfile := .str (cs "@"), abbrev_ := off, exitOnError := off, suggest := off, color := off, cls := .int 4 }
/-- Wrong, for `ArgumentParser`: always a help; no parents; `-h` also without `-` as prefix character; what is no parser among the parents is left out, or is found before the first parent is taken; a group is a parent; `prog` is not looked for. Each of the arguments that are kept is forgotten, or has its default.
For `_ActionsContainer`, whose constructor it calls: the handler is not checked; `argument_default` or the description is lost; no class of action is registered. -/
theorem parserWrong : (¬ ParserE T SB (fun i => newParser T SB { i.1 with addHelp := true } i.2) ∧ ¬ ParserE T SB (fun i => newParser T SB i.1 []) ∧ ¬ ParserE T SB (fun i => if i.1.chars = cs "+" then newParser T SB { i.1 with chars := cs "-+" } i.2 else newParser T SB i.1 i.2)) ∧
    (¬ ParserE T SB (fun i => newParser T SB i.1 (i.2.filter (·.isSome))) ∧ ¬ ParserE T SB (fun i => newParser T SB i.1 (if none ∈ i.2 then [none] else i.2)) ∧ ¬ ParserE T SB (fun i => do
        let p ← newParser T SB i.1 []
        eachX (fun q => match q with | some q => newParser.take T SB p q | none => errB "TypeError" (cs "parents must be a list of ArgumentParser")) i.2
        pure p) ∧ ¬ ParserE T SB (fun i => newParser T SB { i.1 with prog := some (i.1.prog.getD (cs "prog")) } i.2)) ∧
    (∀ q ∈ [("prog", Val.none), ("usage", .none), ("epilog", .none), ("formatter_class", .none), ("fromfile_prefix_chars", .none), ("add_help", .bool true), ("allow_abbrev", .bool true), ("exit_on_error", .bool true), ("suggest_on_error", .bool true), ("color", .bool true)],
      ¬ ParserE T SB (thenAttr q.1 q.2)) ∧
    (¬ ParserE T SB (fun i => newParser T SB { i.1 with handler := cs "error" } i.2) ∧ ¬ ParserE T SB (fun i => newParser T SB { i.1 with argDefault := .none } i.2) ∧ ¬ ParserE T SB (fun i => newParser T SB { i.1 with description := .none } i.2) ∧ ¬ ParserE T SB (fun i => do
        let p ← newParser T SB i.1 i.2
        setB fun s => s.onCore p fun k => { k with actions := [] }
        pure p)) := by
  refine ⟨⟨noV (parserE T SB) ({ addHelp := false }, []) se (seeB one) (by decide +kernel), noV (parserE T SB) ({}, [some 0]) se (seeB one) (by decide +kernel), noV (parserE T SB) (po, []) se (seeB one) (by decide +kernel)⟩,
    ⟨noV (parserE T SB) ({}, [none]) se (seeB one) (by decide +kernel), noV (parserE T SB) ({}, [some 0, none]) se (seeB one) (by decide +kernel), noV (parserE T SB) ({}, [some 3]) se (seeB one) (by decide +kernel), noV (parserE T SB) ({}, []) se (seeB one) (by decide +kernel)⟩, ?_,
    noV (parserE T SB) ({ handler := cs "bad" }, []) se (seeB one) (by decide +kernel), noV (parserE T SB) (po, []) se (seeB one) (by decide +kernel), noV (parserE T SB) (po, []) se (seeB one) (by decide +kernel), noV (parserE T SB) (po, []) se (seeB one) (by decide +kernel)⟩
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact noV (parserE T SB) (keeps, []) se (seeB one) (by decide +kernel)
/-- A parser 0 of the class 4 without colour. -/
def sk : BSt Log Nat := after do
  let _ ← newParser T SB keeps []
/-- Wrong: any number of times; the title is not used; the prefix is empty without `prog`; the usage has all options; the subparsers are always of the class 0, or a `parser_class` is not used; the colour is always on; the `action` is not used, or is not called with the prefix. -/
theorem subsWrong : (¬ SubsE T SB (fun i => do
      setB fun s => s.onCont i.1 fun c => { c with sub := none }
      addSubparsers T SB i.1 i.2) ∧ ¬ SubsE T SB (fun i => addSubparsers T SB i.1 (i.2.filter fun q => q.1 ≠ "title")) ∧ ¬ SubsE T SB (fun i => addSubparsers T SB i.1 (fill "prog" (.str []) i.2)) ∧
    ¬ SubsE T { SB with usage := fun _ _ _ _ l => (.ok (cs "U"), l) } (fun i => addSubparsers T SB i.1 i.2)) ∧
    ¬ SubsE T SB (fun i => addSubparsers T SB i.1 (if (i.2.lookup "parser_class").isSome then i.2 else i.2 ++ [("parser_class", .int 0)])) ∧ ¬ SubsE T SB (fun i => addSubparsers T SB i.1 (i.2.filter fun q => q.1 ≠ "parser_class")) ∧
    ¬ SubsE T SB (fun i => do
      let a ← addSubparsers T SB i.1 i.2
      setB fun s => s.onAct a fun n => { n with attrs := put "color" (.bool true) n.attrs }
      pure a) ∧ ¬ SubsE T SB (fun i => addSubparsers T SB i.1 (i.2.filter fun q => q.1 ≠ "action")) ∧
    ¬ SubsE T SB (fun i => addSubparsers T { SB with make := fun u o k => SB.make u o (k.filter fun q => q.1 ≠ "prog") } i.1 i.2) :=
  ⟨⟨noV (subsE T SB) (0, []) (se.onCont 0 fun c => { c with sub := some 1 }) (seeB one) (by decide +kernel), noV (subsE T SB) (0, [("title", .str (cs "T"))]) se (seeB one) (by decide +kernel), noV (subsE T SB) (0, []) se (seeB one) (by decide +kernel),
    noV (subsE T _) (0, []) se (seeB one) (by decide +kernel)⟩, noV (subsE T SB) (0, []) sk (seeB one) (by decide +kernel), noV (subsE T SB) (0, [("parser_class", .int 6)]) sk (seeB one) (by decide +kernel), noV (subsE T SB) (0, []) sk (seeB one) (by decide +kernel),
   noV (subsE T SB) (0, [("action", .other 1)]) sk (seeB one) (by decide +kernel), noV (subsE T SB) (0, [("action", .other 1)]) sk (seeB one) (by decide +kernel)⟩

/-! ### `add_parser` -/

def tx (v : Val Nat) : Op Log Nat PStr := fun l => (.ok (cs "S"), v.code :: l)
def mk (kw : Attrs Nat) : Op Log Nat Nat := fun l => (if (kw.lookup "bad").isSome then .error (.py "TypeError" []) else .ok 7, codeA kw :: l)
def ck (p : Nat) (a : Attrs Nat) : Op Log Nat Unit := fun l => (.ok (), (p :: codeA a) :: l)
def ss : SubSt Log Nat := { pre := .int 3, map := [(cs "x", 1)], ext := [] }
def seeS (r : Out (Exc Nat) (SubSt Log Nat) Nat) : (Nat ⊕ Exc Nat) × List PStr × List PStr := ((match r.1 with | .ok a => .inl a | .error e => .inr e), r.2.map.map (fun q => q.2 :: q.1) ++ [] :: r.2.pseudo.map codeA, r.2.deprecated ++ [] :: r.2.ext)
/-- Wrong: an alias that is there is replaced; the aliases do not lead to the parser; the parser gets no `prog`; a parser that cannot be made leaves no help. -/
theorem nameWrong : ¬ NameE tx mk ck (fun i => do
      setS fun s => { s with map := s.map.filter fun q => decide (q.1 ∉ i.2.1) }
      addParser tx mk ck i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ ¬ NameE tx mk ck (fun i => addParser tx mk ck i.1 [] i.2.2.1 i.2.2.2) ∧ ¬ NameE tx mk ck (fun i => addParser tx (fun kw => mk (kw.filter fun q => q.1 ≠ "prog")) ck i.1 i.2.1 i.2.2.1 i.2.2.2) ∧
    ¬ NameE tx mk ck (fun i => fun s => match addParser tx mk ck i.1 i.2.1 i.2.2.1 i.2.2.2 s with | (.error e, s') => (.error e, { s' with pseudo := s.pseudo }) | r => r) ∧ ¬ NameE tx mk ck (fun i => addParser tx mk ck i.1 i.2.1 false i.2.2.2) :=
  ⟨noV (nameE tx mk ck) (cs "y", [cs "x"], false, []) ss seeS (by decide +kernel), noV (nameE tx mk ck) (cs "y", [cs "z"], false, []) ss seeS (by decide +kernel), noV (nameE tx mk ck) (cs "y", [], false, []) ss seeS (by decide +kernel),
   noV (nameE tx mk ck) (cs "y", [], false, [("help", .int 1), ("bad", .int 1)]) ss seeS (by decide +kernel), noV (nameE tx mk ck) (cs "y", [], true, []) ss seeS (by decide +kernel)⟩

/-! ### Laws -/

abbrev ListFn := ∀ (ω U : Type), BSt ω U → Nat → List Nat
def oF : ListFn := fun _ _ => optionalActions
def pF : ListFn := fun _ _ => positionalActions
/-- Wrong, for each of the two: all actions; none; those of the other. -/
theorem actionsWrong : (¬ ActionsLaw (fun _ _ s c => (s.core c).acts) pF ∧ ¬ ActionsLaw (fun _ _ _ _ => []) pF ∧ ¬ ActionsLaw pF pF) ∧ (¬ ActionsLaw oF (fun _ _ s c => (s.core c).acts) ∧ ¬ ActionsLaw oF (fun _ _ _ _ => []) ∧ ¬ ActionsLaw oF oF) := by
  have two : (optionalActions se 0).length = 3 ∧ (positionalActions se 0).length = 1 ∧ (se.core 0).acts.length = 4 := by decide +kernel
  refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have g := (h Log Nat se 0).2.2.2.2 <;> simp only [oF, pF, two.1, two.2.1, two.2.2] at g <;> cases g
def nodeV (s : BSt Log Nat) : List (List Nat) := s.acts.map fun n => codeA n.attrs
/-- Wrong: the actions keep their defaults; `_defaults` stays; every action gets the first value. -/
theorem setWrong : ¬ SetLaw (fun _ _ c kw s => s.onCore c fun k => { k with defaults := kw.foldl (fun d q => put q.1 q.2 d) k.defaults }) ∧ ¬ SetLaw (fun _ _ c kw s => { setSt c kw s with cores := s.cores }) ∧
    ¬ SetLaw (fun _ _ c kw s => { setSt c kw s with acts := s.acts.map fun n => { n with attrs := put "default" (kw.head?.map (·.2) |>.getD .none) n.attrs } }) := by
  have hk : ([(cs "p", .int 5)] : NS Nat).map (·.1) |>.Nodup := by decide
  have hc : (se.cont 0).core < se.cores.length := by decide +kernel
  have right := setLaw Log Nat 0 [(cs "p", .int 5)] se hk hc
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have g := h Log Nat 0 [(cs "p", .int 5)] se hk hc
  · have e := (g.2.2.2.2.2 2).trans (right.2.2.2.2.2 2).symm
    exact absurd (congrArg (Option.map fun n => codeA n.attrs) e) (by decide +kernel)
  · have e := (g.2.2.1 (cs "p")).trans (right.2.2.1 (cs "p")).symm
    exact absurd (congrArg (Option.map Val.code) e) (by decide +kernel)
  · have e := (g.2.2.2.2.2 0).trans (right.2.2.2.2.2 0).symm
    exact absurd (congrArg (Option.map fun n => codeA n.attrs) e) (by decide +kernel)
/-- `-x` and `-y` with the same dest and the defaults None and 5, and 6 in `_defaults`; the dest `w` only there. -/
def sg : BSt Log Nat := { acts := [{ attrs := [("dest", .str [1]), ("default", .none)] }, { attrs := [("dest", .str [1]), ("default", .int 5)] }, { attrs := [("dest", .str [1]), ("default", .int 6)] }], conts := [{}], cores := [{ acts := [0, 1, 2], defaults := [([1], .int 7), ([2], .int 8)] }], ext := [] }
/-- Wrong: only `_defaults`; only the actions; the first action even if its default is None. -/
theorem getWrong : ¬ GetLaw (fun _ _ s c d => ((s.core c).defaults.lookup d).getD .none) ∧ ¬ GetLaw (fun _ _ s c d => match (s.core c).acts.find? fun a => decide ((s.act a).dest = d) && !isNone (attr (s.act a).attrs "default") with | some a => attr (s.act a).attrs "default" | none => .none) ∧
    ¬ GetLaw (fun _ _ s c d => match (s.core c).acts.find? fun a => decide ((s.act a).dest = d) with | some a => attr (s.act a).attrs "default" | none => ((s.core c).defaults.lookup d).getD .none) := by
  have h1 : ∀ x ∈ [0], ¬ ((sg.act x).dest = [1] ∧ isNone (attr (sg.act x).attrs "default") = false) := by decide +kernel
  have h2 : (sg.act 1).dest = [1] ∧ isNone (attr (sg.act 1).attrs "default") = false := by decide +kernel
  have h3 : ∀ x ∈ (sg.core 0).acts, ¬ ((sg.act x).dest = [2] ∧ isNone (attr (sg.act x).attrs "default") = false) := by decide +kernel
  exact ⟨fun h => absurd (congrArg Val.code ((h Log Nat sg 0 [1]).1 [0] 1 [2] rfl h1 h2)) (by decide +kernel), fun h => absurd (congrArg Val.code ((h Log Nat sg 0 [2]).2 h3)) (by decide +kernel),
    fun h => absurd (congrArg Val.code ((h Log Nat sg 0 [1]).1 [0] 1 [2] rfl h1 h2)) (by decide +kernel)⟩
def rk (r : Except (Exc Nat) (Nat × List (String × Nat))) : (Nat × List Nat) ⊕ Exc Nat := match r with | .ok a => .inl (a.1, a.2.map (·.2)) | .error e => .inr e
def rv (r : Except (Exc Nat) Nat) : Nat ⊕ Exc Nat := match r with | .ok a => .inl a | .error e => .inr e
/-- Wrong: `register` does nothing, forgets the other values, or the other registries; `_registry_get` gives always the default, fails without an entry, or gives the default without a registry; `_pop_action_class` leaves `action`, does not look it up, or does not use its default. -/
theorem regWrong : (¬ RegLaw { regFns with reg := fun _ _ _ g _ _ _ => g } ∧ ¬ RegLaw { regFns with reg := fun _ _ _ g n v o => put n [(v, o)] g } ∧ ¬ RegLaw { regFns with reg := fun _ _ _ g n v o => [(n, put v o ((g.lookup n).getD []))] }) ∧
    (¬ RegLaw { regFns with get := fun _ _ _ _ _ _ _ d => .ok d } ∧ ¬ RegLaw { regFns with get := fun _ _ _ _ g n v _ => match (g.lookup n).bind (·.lookup v) with | some o => .ok o | none => .error (.py "KeyError" (cs n)) } ∧
      ¬ RegLaw { regFns with get := fun _ _ _ _ g n v d => .ok (((g.lookup n).bind (·.lookup v)).getD d) }) ∧
    (¬ RegLaw { regFns with pop := fun _ _ _ _ g inj kw a => (popClass g inj kw a).map fun r => (r.1, kw) } ∧ ¬ RegLaw { regFns with pop := fun _ _ _ _ _ inj kw a => .ok (inj ((kw.lookup "action").getD a), kw.filter fun q => q.1 ≠ "action") } ∧
      ¬ RegLaw { regFns with pop := fun _ _ _ _ g inj kw _ => match kw.lookup "action" with | some a => popClass g inj kw a | none => .error (.py "KeyError" (cs "action")) }) := by
  have A : ∀ F : RegFns, RegLaw F → rv (F.get Nat Nat Nat (F.reg Nat Nat [] "r" 1 2) "r" 1 3) = .inl 2 := fun F h => congrArg rv (h Nat Nat Nat [] "r" 1 2 3).1
  have C : ∀ F : RegFns, RegLaw F → rv (F.get Nat Nat Nat [("r", [])] "r" 1 3) = .inl 3 := fun F h => congrArg rv (h Nat Nat Nat [] "r" 1 2 3).2.2.2.2.1
  have D : ∀ F : RegFns, RegLaw F → rv (F.get Nat Nat Nat [] "r" 1 3) = .inr (.py "KeyError" (cs "r")) := fun F h => congrArg rv (h Nat Nat Nat [] "r" 1 2 3).2.2.2.1
  have g0 : Regs Nat Nat := [("action", [(1, 5)]), ("type", [(4, 6)])]
  refine ⟨⟨fun h => absurd (A _ h) (by decide +kernel), fun h => ?_, fun h => ?_⟩, ⟨fun h => absurd (A _ h) (by decide +kernel), fun h => absurd (C _ h) (by decide +kernel), fun h => absurd (D _ h) (by decide +kernel)⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg rv ((h Nat Nat Nat [("action", [(1, 5)]), ("type", [(4, 6)])] "action" 2 7 3).2.1 1 (by decide))) (by decide +kernel)
  · exact absurd (congrArg rv ((h Nat Nat Nat [("action", [(1, 5)]), ("type", [(4, 6)])] "action" 2 7 3).2.2.1 "type" (by decide) 4)) (by decide +kernel)
  · exact absurd (congrArg rk ((h Nat Nat Nat [("action", [(1, 5)]), ("type", [(4, 6)])] "action" 2 7 3).2.2.2.2.2 id [("action", 1), ("k", 2)] 9)) (by decide +kernel)
  · exact absurd (congrArg rk ((h Nat Nat Nat [("action", [(1, 5)]), ("type", [(4, 6)])] "action" 2 7 3).2.2.2.2.2 id [("action", 1), ("k", 2)] 9)) (by decide +kernel)
  · exact absurd (congrArg rk ((h Nat Nat Nat [("action", [(1, 5)]), ("type", [(4, 6)])] "action" 2 7 3).2.2.2.2.2 id [("k", 2)] 9)) (by decide +kernel)

/-! ### A replaced option and its exclusive group -/

/-- Every action in the list of an argument group or an exclusive group is among the actions of the parser. -/
def Known (s : BSt Log Nat) : Prop := ∀ c, c < s.conts.length → ∀ a ∈ (s.cont c).gacts, a ∈ (s.core c).acts
/-- `add_argument` keeps this. False: with conflict_handler='resolve', an option that takes the last option string of an action of an exclusive group removes the action from the parser and its argument group, but not from the exclusive group. -/
def GroupKnown : Prop := ∀ (s : BSt Log Nat) (c : Nat) (args : List PStr) (kw : Attrs Nat), Known s → Known (addArgument T SB c args kw s).2
def oldNew : B Unit := do
  let _ ← newParser T SB { addHelp := false, handler := cs "resolve" } []
  let g ← addMutex SB 0 true
  let _ ← addArgument T SB g [cs "-x"] flag
  pure ()
theorem groupKnown_refuted : ¬ GroupKnown := by
  intro h
  have h0 : Known (after oldNew) := by unfold Known; decide +kernel
  have h1 := h (after oldNew) 0 [cs "-x"] flag h0
  exact absurd h1 (by unfold Known; decide +kernel)
end PyLean.CoreLibs.ArgMod.Build
