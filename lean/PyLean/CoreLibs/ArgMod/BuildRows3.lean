import PyLean.CoreLibs.ArgMod.BuildRows2

/-! The rows of the containers, with wrong functions. -/

namespace PyLean.CoreLibs.ArgMod.Build

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod PyLean.CoreLibs.ArgMod.Small
set_option linter.unusedSectionVars false

/-- For every argument and state, the statement holds of the outcome of `m` and of no other. -/
def ValB {E σ ι α : Type} (S : ι → σ → Out E σ α → (α → σ → Prop) → Prop) (m : ι → XM E σ α) : Prop := ∀ i s R, (S i s R fun v s => R = (.ok v, s)) ↔ R = m i s
def UnitB {E σ ι : Type} (S : ι → σ → Out E σ Unit → (σ → Prop) → Prop) (m : ι → XM E σ Unit) : Prop := ∀ i s R, (S i s R fun s => R = (.ok (), s)) ↔ R = m i s
theorem valB {E σ ι α : Type} {S : ι → σ → Out E σ α → (α → σ → Prop) → Prop} {m : ι → XM E σ α} (h : ∀ i s R k, S i s R k ↔ Then (m i s) R k) : ValB S m := fun i s R => (h i s R _).trans (then_last ..)
theorem unitB {E σ ι : Type} {S : ι → σ → Out E σ Unit → (σ → Prop) → Prop} {m : ι → XM E σ Unit} (h : ∀ i s R k, S i s R k ↔ Then (m i s) R fun _ s => k s) : UnitB S m := fun i s R => (h i s R _).trans (then_last ..)

section
variable {ω U : Type} [DecidableEq U] (W : World ω U) (S : Shop ω U)
def HandlerE (m : PStr → BM ω U Bool) : Prop := ValB HandlerIs m
def ConfErrIs (i : Node U × List (PStr × Nat)) (s : BSt ω U) (R : Out (Exc U) (BSt ω U) Unit) (_ : BSt ω U → Prop) : Prop :=
  R = (.error (.arg (if i.1.opts = [] then some i.1.dest else some (join (cs "/") i.1.opts)) ((if i.2.length = 1 then cs "conflicting option string: " else cs "conflicting option strings: ") ++ join (cs ", ") (i.2.map (·.1)))), s)
def ConfErrE (m : Node U × List (PStr × Nat) → BM ω U Unit) : Prop := UnitB ConfErrIs m
def ResolveE (m : Nat × List (PStr × Nat) → BM ω U Unit) : Prop := UnitB (fun i s R k => EachB (ResolveIs i.1) i.2 s R k) m
def ConflictE (m : Nat × Nat → BM ω U Unit) : Prop := UnitB (fun i => ConflictIs i.1 i.2) m
/-- The action first, then the container. -/
def RemoveE (m : Nat × Nat → BM ω U Unit) : Prop := UnitB (fun i => RemoveIs i.1 i.2) m
def BaseAddE (m : Nat × Nat → BM ω U Unit) : Prop := UnitB (fun i => BaseAddIs W i.1 i.2) m
def AddE (m : Nat × Nat → BM ω U Unit) : Prop := UnitB (fun i => AddIs W i.1 i.2) m
def PosE (m : PStr × Attrs U → BM ω U (Attrs U)) : Prop := ValB (fun i => PosIs W i.1 i.2) m
def OptE (m : PStr × List PStr × Attrs U → BM ω U (Attrs U)) : Prop := ValB (fun i => OptIs i.1 i.2.1 i.2.2) m
def HelpE (m : Nat × Node U → BM ω U Unit) : Prop := UnitB (fun i => HelpCheckIs W S i.1 i.2) m
def ArgE (m : Nat × List PStr × Attrs U → BM ω U Nat) : Prop := ValB (fun i => ArgIs W S i.1 i.2.1 i.2.2) m
abbrev GroupArg (U : Type) := Nat × Option PStr × Val U × Option PStr
def InitE (sort : Sort_) (m : GroupArg U → BM ω U Nat) : Prop := ValB (fun i => NewGroupIs i.1 sort i.2.1 i.2.2.1 i.2.2.2) m
def GroupE (m : GroupArg U → BM ω U Nat) : Prop := ValB (fun i => AddGroupIs i.1 i.2.1 i.2.2.1 i.2.2.2) m
def MutexE (m : Nat × Bool → BM ω U Nat) : Prop := ValB (fun i => AddMutexIs i.1 i.2) m
def ContE (m : Nat × Nat → BM ω U Unit) : Prop := UnitB (fun i => ContainerIs W i.1 i.2) m
def ParserE (m : Opts_ U × List Nat → BM ω U Nat) : Prop := ValB (fun i => ParserIs W S i.1 i.2) m
def SubsE (m : Nat × Attrs U → BM ω U Nat) : Prop := ValB (fun i => SubsIs W S i.1 i.2) m
abbrev NameArg (U : Type) := PStr × List PStr × Bool × Attrs U
def NameE (text : Val U → Op ω U PStr) (make : Attrs U → Op ω U U) (check : U → Attrs U → Op ω U Unit) (m : NameArg U → SM ω U U) : Prop := ValB (fun i => AddParserIs text make check i.1 i.2.1 i.2.2.1 i.2.2.2) m

theorem handlerE : HandlerE (ω := ω) (U := U) getHandler := valB fun i s R k => handler_iff i s R k
theorem confErrE : ConfErrE (ω := ω) (U := U) fun i => conflictError i.1 i.2 := by
  intro i s R
  unfold ConfErrIs conflictError nodeName
  by_cases h : i.1.opts = [] <;> by_cases g : i.2.length = 1 <;> simp [h, g, raise]
theorem resolveE : ResolveE (ω := ω) (U := U) fun i => eachX (resolveOne i.1) i.2 := unitB fun i s R k => eachB_iff (fun q s R k => resolve_iff i.1 q s R k) i.2 s R k
theorem conflictE : ConflictE (ω := ω) (U := U) fun i => checkConflict i.1 i.2 := unitB fun i s R k => conflict_iff _ _ s R k
theorem removeE : RemoveE (ω := ω) (U := U) fun i => removeAction i.1 i.2 := unitB fun i s R k => remove_iff _ _ s R k
theorem baseAddE : BaseAddE W fun i => baseAdd W i.1 i.2 := unitB fun i s R k => baseAdd_iff W _ _ s R k
theorem addE : AddE W fun i => addAction W i.1 i.2 := unitB fun i s R k => add_iff W _ _ s R k
theorem posE : PosE W fun i => positionalKw W i.1 i.2 := valB fun i s R k => pos_iff W _ _ s R k
theorem optE : OptE (ω := ω) (U := U) fun i => optionalKw i.1 i.2.1 i.2.2 := valB fun i s R k => opt_iff _ _ _ s R k
theorem helpE : HelpE W S fun i => checkHelp W S i.1 i.2 := unitB fun i s R k => helpCheck_iff W S _ _ s R k
theorem argE : ArgE W S fun i => addArgument W S i.1 i.2.1 i.2.2 := valB fun i s R k => arg_iff W S _ _ _ s R k
theorem initE (sort : Sort_) : InitE (ω := ω) (U := U) sort fun i => newGroup i.1 sort i.2.1 i.2.2.1 i.2.2.2 := valB fun i s R k => newGroup_iff _ _ _ _ _ s R k
theorem groupE : GroupE (ω := ω) (U := U) fun i => addGroup i.1 i.2.1 i.2.2.1 i.2.2.2 := valB fun i s R k => addGroup_iff _ _ _ _ s R k
theorem mutexE : MutexE (ω := ω) (U := U) fun i => addMutex i.1 i.2 := valB fun i s R k => addMutex_iff _ _ s R k
theorem contE : ContE W fun i => addContainer W i.1 i.2 := unitB fun i s R k => container_iff W _ _ s R k
theorem parserE : ParserE W S fun i => newParser W S i.1 i.2 := valB fun i s R k => parser_iff W S _ _ s R k
theorem subsE : SubsE W S fun i => addSubparsers W S i.1 i.2 := valB fun i s R k => subs_iff W S _ _ s R k
theorem nameE (text : Val U → Op ω U PStr) (make : Attrs U → Op ω U U) (check : U → Attrs U → Op ω U Unit) : NameE text make check fun i => addParser text make check i.1 i.2.1 i.2.2.1 i.2.2.2 :=
  valB fun i s R k => addParser_iff text make check _ _ _ _ s R k
end

/-! ### Rows -/

/-- What the dict of the option strings has after an action is added. -/
def MapLaw : Prop := ∀ (opts : List PStr) (a : Nat) (m : List (PStr × Nat)) (o : PStr), (opts.foldl (fun m o => put o a m) m).lookup o = if o ∈ opts then some a else m.lookup o
theorem mapLaw : MapLaw := by
  intro opts a
  induction opts with
  | nil => intro m o; simp
  | cons x l ih =>
    intro m o
    rw [List.foldl_cons, ih, lookup_put]
    by_cases h : o ∈ l <;> by_cases g : o = x <;> simp [h, g]
/-- What looks like a negative number: `-`, perhaps a point, and a digit. -/
def NegLaw : Prop := ∀ (ω U : Type) (W : World ω U) (o : PStr), W.digit 46 = false → (negNumber W o = true ↔ ∃ c r, (o = 45 :: c :: r ∨ o = 45 :: 46 :: c :: r) ∧ W.digit c = true)
theorem negLaw : NegLaw := by
  intro ω U W o hd
  constructor
  · intro h
    unfold negNumber at h
    split at h
    · next d r => exact ⟨d, r, .inr rfl, h⟩
    · next d r _ => exact ⟨d, r, .inl rfl, h⟩
    · cases h
  · rintro ⟨c, r, rfl | rfl, h⟩
    · unfold negNumber
      split
      · next e => injection e with _ e; injection e with e _; subst e; rw [hd] at h; cases h
      · next e => injection e with _ e; injection e with e _; subst e; exact h
      · next e1 e2 => exact absurd rfl (e2 c r)
    · unfold negNumber; exact h
def ConflictRow : Prop := ∀ (ω U : Type) [DecidableEq U], HandlerE (ω := ω) (U := U) getHandler ∧ ConfErrE (ω := ω) (U := U) (fun i => conflictError i.1 i.2) ∧ ResolveE (ω := ω) (U := U) (fun i => eachX (resolveOne i.1) i.2) ∧
  ConflictE (ω := ω) (U := U) (fun i => checkConflict i.1 i.2) ∧ RemoveE (ω := ω) (U := U) fun i => removeAction i.1 i.2
theorem conflictRow_proven : ConflictRow := fun _ _ _ => ⟨handlerE, confErrE, resolveE, conflictE, removeE⟩
def AddRow : Prop := (∀ (ω U : Type) [DecidableEq U] (W : World ω U), (BaseAddE W fun i => baseAdd W i.1 i.2) ∧ AddE W fun i => addAction W i.1 i.2) ∧ MapLaw ∧ NegLaw
theorem addRow_proven : AddRow := ⟨fun _ _ _ W => ⟨baseAddE W, addE W⟩, mapLaw, negLaw⟩
def ArgRow : Prop := (∀ (ω U : Type) [DecidableEq U] (W : World ω U) (S : Shop ω U), (PosE W fun i => positionalKw W i.1 i.2) ∧ OptE (ω := ω) (U := U) (fun i => optionalKw i.1 i.2.1 i.2.2) ∧ (HelpE W S fun i => checkHelp W S i.1 i.2) ∧
  ArgE W S fun i => addArgument W S i.1 i.2.1 i.2.2) ∧ DefaultLaw fun _ => withDefault
theorem argRow_proven : ArgRow := ⟨fun _ _ _ W S => ⟨posE W, optE, helpE W S, argE W S⟩, defaultLaw⟩
def GroupRow : Prop := (∀ (ω U : Type) [DecidableEq U] (W : World ω U), (∀ sort, InitE (ω := ω) (U := U) sort fun i => newGroup i.1 sort i.2.1 i.2.2.1 i.2.2.2) ∧ GroupE (ω := ω) (U := U) (fun i => addGroup i.1 i.2.1 i.2.2.1 i.2.2.2) ∧
  MutexE (ω := ω) (U := U) (fun i => addMutex i.1 i.2) ∧ ContE W fun i => addContainer W i.1 i.2) ∧ TitlesLaw
theorem groupRow_proven : GroupRow := ⟨fun _ _ _ W => ⟨initE, groupE, mutexE, contE W⟩, titlesLaw⟩
def ParserRow : Prop := (∀ (ω U : Type) [DecidableEq U] (W : World ω U) (S : Shop ω U), (ParserE W S fun i => newParser W S i.1 i.2) ∧ SubsE W S fun i => addSubparsers W S i.1 i.2) ∧ ActionsLaw (fun _ _ => optionalActions) (fun _ _ => positionalActions)
theorem parserRow_proven : ParserRow := ⟨fun _ _ _ W S => ⟨parserE W S, subsE W S⟩, actionsLaw⟩
def NameRow : Prop := ∀ (ω U : Type) [DecidableEq U] (text : Val U → Op ω U PStr) (make : Attrs U → Op ω U U) (check : U → Attrs U → Op ω U Unit), NameE text make check fun i => addParser text make check i.1 i.2.1 i.2.2.1 i.2.2.2
theorem nameRow_proven : NameRow := fun _ _ _ text make check => nameE text make check
def DefaultsRow : Prop := SetLaw (fun _ _ => setSt) ∧ GetLaw (fun _ _ => getDefault) ∧ RegLaw regFns
theorem defaultsRow_proven : DefaultsRow := ⟨setLaw, getLaw, regLaw⟩

/-! ### Wrong functions -/

abbrev B (α : Type) := BM Log Nat α
def SB : Shop Log Nat where
  make u o k := fun l => (.ok (k, o), note "make" l)
  formatArgs n := fun l => (if n.dest = cs "bad" then .error (.py "TypeError" []) else .ok (), note "args" l)
  expand n := fun l => (match attr n.attrs "help" with | .str [37] => .error (.py "KeyError" []) | .str [33] => .error (.py "RuntimeError" []) | _ => .ok (), note "expand" l)
  usage c a g := fun l => (.ok (cs "U"), (c :: a ++ 99 :: g) :: l)
  fileType u := u = 5
  known _ := none
def opt0 : Val Nat → List Nat | v => v.code
def codeNode (n : Node Nat) : List (List Nat) := codeA n.attrs :: [n.owner] :: n.opts
def codeSort : Sort_ → List Nat | .parser => [0] | .group => [1] | .mutex p r => [2, p, r.toNat]
def codeCont (c : Cont Nat) : List (List Nat) := [codeSort c.sort, [c.core], c.chars, c.handler, c.argDefault.code, (match c.title with | none => [0] | some t => 1 :: t), c.description.code, c.gacts, c.groups, [c.pos, c.opt, (c.sub.getD 98)]]
def codeCore (c : Core Nat) : List (List Nat) := [c.acts, c.optMap.map (·.2), (c.defaults.map fun q => q.1 ++ q.2.code).flatten, [c.neg.toNat, c.actions.length, c.types.length], c.mutex] ++ c.optMap.map (·.1)
def seeB {α : Type} (f : α → List Nat) (r : Out (Exc Nat) (BSt Log Nat) α) : (List Nat ⊕ Exc Nat) × List (List (List Nat)) :=
  ((match r.1 with | .ok a => .inl (f a) | .error e => .inr e), r.2.acts.map codeNode ++ [] :: r.2.conts.map codeCont ++ [] :: r.2.cores.map codeCore ++ [r.2.ext])
theorem noV {E σ ι α τ : Type} {S : ι → σ → Out E σ α → (α → σ → Prop) → Prop} {m m' : ι → XM E σ α} (h : ValB S m) (i : ι) (s : σ) (f : Out E σ α → τ) (hn : f (m' i s) ≠ f (m i s)) : ¬ ValB S m' :=
  fun g => hn (congrArg f (((h i s (m' i s)).1 ((g i s (m' i s)).2 rfl))))
theorem noU {E σ ι τ : Type} {S : ι → σ → Out E σ Unit → (σ → Prop) → Prop} {m m' : ι → XM E σ Unit} (h : UnitB S m) (i : ι) (s : σ) (f : Out E σ Unit → τ) (hn : f (m' i s) ≠ f (m i s)) : ¬ UnitB S m' :=
  fun g => hn (congrArg f (((h i s (m' i s)).1 ((g i s (m' i s)).2 rfl))))
def one (n : Nat) : List Nat := [n]
def after {α : Type} (m : B α) : BSt Log Nat := (m { ext := [] }).2
def flag : Attrs Nat := [("action", .str (cs "store_true"))]
/-- A parser 0 with its groups 1 and 2, an argument group 3, an exclusive group 4 in the parser and 5 in the group 3; the actions 0 (`-a`, `--all`) of 4, 1 (`-b`) of 5, 2 (`p`) and 3 (`-1`) of the parser; the action 4 (`-a`, `--new`) and 5 (`q`) are not added yet. -/
def world0 (handler : String) : B Unit := do
  let _ ← newParser T SB { addHelp := false, handler := cs handler } []
  let _ ← addGroup 0 (some (cs "g")) .none none
  let _ ← addMutex 0 true
  let _ ← addMutex 3 false
  let _ ← addArgument T SB 4 [cs "-a", cs "--all"] flag
  let _ ← addArgument T SB 5 [cs "-b"] flag
  let _ ← addArgument T SB 0 [cs "p"] []
  let _ ← addArgument T SB 0 [cs "-1"] flag
  setB fun s => { s with acts := s.acts ++ [{ opts := [cs "-a", cs "--new", cs "-b"], attrs := [("dest", .str (cs "a")), ("required", .bool false)] }, { attrs := [("dest", .str (cs "q")), ("required", .bool true)] }, { opts := [cs "-2"], attrs := [("dest", .str (cs "z"))] }] }
def se : BSt Log Nat := after (world0 "error")
def sr : BSt Log Nat := after (world0 "resolve")
theorem world0_ok : (world0 "error" { ext := [] }).1.toOption = some () ∧ (world0 "resolve" { ext := [] }).1.toOption = some () := by decide +kernel
/-- A second parser 6 with its groups 7 and 8, whose parent is the first one. -/
def child (handler : String) : B Unit := do
  world0 handler
  let _ ← newParser T SB { addHelp := false } []
  pure ()

/-- Wrong: never 'resolve'; an unknown name is 'error'; an unknown name is an AttributeError. -/
theorem handlerWrong : ¬ HandlerE (ω := Log) (U := Nat) (fun _ => pure false) ∧ ¬ HandlerE (ω := Log) (U := Nat) (fun h => pure (decide (h = cs "resolve"))) ∧
    ¬ HandlerE (ω := Log) (U := Nat) (fun h => if h = cs "error" ∨ h = cs "resolve" then getHandler h else errB "AttributeError" (cs "x")) :=
  ⟨noV handlerE (cs "resolve") se (seeB fun b => [b.toNat]) (by decide +kernel), noV handlerE (cs "x") se (seeB fun b => [b.toNat]) (by decide +kernel), noV handlerE (cs "x") se (seeB fun b => [b.toNat]) (by decide +kernel)⟩
def l2 : List (PStr × Nat) := [(cs "-a", 0), (cs "-b", 1)]
/-- Wrong: always the singular; only the first string; no name. -/
theorem confErrWrong : ¬ ConfErrE (ω := Log) (U := Nat) (fun i => raise (.arg (nodeName i.1) (cs "conflicting option string: " ++ join (cs ", ") (i.2.map (·.1))))) ∧ ¬ ConfErrE (ω := Log) (U := Nat) (fun i => conflictError i.1 (i.2.take 1)) ∧
    ¬ ConfErrE (ω := Log) (U := Nat) (fun i => raise (.arg none (cs (if i.2.length = 1 then "conflicting option string: " else "conflicting option strings: ") ++ join (cs ", ") (i.2.map (·.1))))) :=
  ⟨noU confErrE ({}, l2) se (seeB unit) (by decide +kernel), noU confErrE ({}, l2) se (seeB unit) (by decide +kernel), noU confErrE ({}, l2) se (seeB unit) (by decide +kernel)⟩
/-- Wrong: the action stays when its last option string goes; the dict stays; only the first conflict; the whole action goes at once. -/
theorem resolveWrong : ¬ ResolveE (ω := Log) (U := Nat) (fun i => eachX (fun q => setB fun s => (s.onAct q.2 fun n => { n with opts := without q.1 n.opts }).onCore i.1 fun k => { k with optMap := k.optMap.filter fun r => decide (r.1 ≠ q.1) }) i.2) ∧
    ¬ ResolveE (ω := Log) (U := Nat) (fun i => eachX (fun q => do
      let s ← getB
      setB fun s => s.onAct q.2 fun n => { n with opts := without q.1 n.opts }
      if (s.act q.2).opts.length = 1 then removeAction q.2 (s.act q.2).owner else pure ()) i.2) ∧
    ¬ ResolveE (ω := Log) (U := Nat) (fun i => eachX (resolveOne i.1) (i.2.take 1)) ∧ ¬ ResolveE (ω := Log) (U := Nat) (fun i => eachX (fun q => do
      let s ← getB
      removeAction q.2 (s.act q.2).owner) i.2) :=
  ⟨noU resolveE (2, l2) sr (seeB unit) (by decide +kernel), noU resolveE (2, l2) sr (seeB unit) (by decide +kernel), noU resolveE (2, l2) sr (seeB unit) (by decide +kernel), noU resolveE (2, l2) sr (seeB unit) (by decide +kernel)⟩
/-- Wrong: conflicts are not looked for; always an error; always resolved. -/
theorem conflictWrong : ¬ ConflictE (ω := Log) (U := Nat) (fun _ => pure ()) ∧ ¬ ConflictE (ω := Log) (U := Nat) (fun i => do
      let s ← getB
      let l := conflictsOf s i.1 i.2
      if l = [] then pure () else conflictError (s.act i.2) l) ∧ ¬ ConflictE (ω := Log) (U := Nat) (fun i => do
      let s ← getB
      eachX (resolveOne i.1) (conflictsOf s i.1 i.2)) :=
  ⟨noU conflictE (2, 4) se (seeB unit) (by decide +kernel), noU conflictE (2, 4) sr (seeB unit) (by decide +kernel), noU conflictE (2, 4) se (seeB unit) (by decide +kernel)⟩
/-- Wrong for a container of each of the three classes: nothing; only `_actions`; only the list of the group; `_actions` of a parser that has the action. -/
theorem removeWrong : (¬ RemoveE (ω := Log) (U := Nat) (fun i => if i.2 = 0 then pure () else removeAction i.1 i.2) ∧ ¬ RemoveE (ω := Log) (U := Nat) (fun i => if i.2 = 0 then dropGact i.1 i.2 else removeAction i.1 i.2) ∧
      ¬ RemoveE (ω := Log) (U := Nat) (fun i => if i.2 = 0 then setB fun s => s.onCore 0 fun k => { k with acts := k.acts.dropLast } else removeAction i.1 i.2)) ∧
    (¬ RemoveE (ω := Log) (U := Nat) (fun i => if i.2 = 2 then pure () else removeAction i.1 i.2) ∧ ¬ RemoveE (ω := Log) (U := Nat) (fun i => if i.2 = 2 then removeBase i.1 i.2 else removeAction i.1 i.2) ∧
      ¬ RemoveE (ω := Log) (U := Nat) (fun i => if i.2 = 2 then dropGact i.1 i.2 else removeAction i.1 i.2)) ∧
    (¬ RemoveE (ω := Log) (U := Nat) (fun i => if i.2 = 5 then pure () else removeAction i.1 i.2) ∧ ¬ RemoveE (ω := Log) (U := Nat) (fun i => if i.2 = 5 then removePlain i.1 3 else removeAction i.1 i.2) ∧
      ¬ RemoveE (ω := Log) (U := Nat) (fun i => if i.2 = 5 then (do
        removeBase i.1 i.2
        dropGact i.1 i.2) else removeAction i.1 i.2)) :=
  ⟨⟨noU removeE (0, 0) se (seeB unit) (by decide +kernel), noU removeE (0, 0) se (seeB unit) (by decide +kernel), noU removeE (0, 0) se (seeB unit) (by decide +kernel)⟩,
   ⟨noU removeE (0, 2) se (seeB unit) (by decide +kernel), noU removeE (0, 2) se (seeB unit) (by decide +kernel), noU removeE (0, 2) se (seeB unit) (by decide +kernel)⟩,
   noU removeE (1, 5) se (seeB unit) (by decide +kernel), noU removeE (1, 5) se (seeB unit) (by decide +kernel), noU removeE (1, 5) se (seeB unit) (by decide +kernel)⟩
/-- `m` at the containers of one class, given by one of them, and the right function elsewhere. -/
def at_ (c : Nat) (m : Nat × Nat → B Unit) (i : Nat × Nat) : B Unit := if i.2 = c then m i else addAction T i.1 i.2
/-- Wrong, for `_add_action` of `_ActionsContainer`: no look for conflicts; no flag; no container. Of an argument group: not in its list; first in its list; in the list alone. Of an exclusive group: a required action is taken; the group that it is in does not know; not in its own list. Of a parser: all are options;
all are positionals; in no group. -/
theorem addWrong : (¬ BaseAddE T (fun i => setB (joined T i.1 i.2)) ∧ ¬ BaseAddE T (fun i => baseAdd { T with digit := fun _ => false } i.1 i.2) ∧ ¬ BaseAddE T (fun i => do
        baseAdd T i.1 i.2
        setB fun s => s.onAct i.2 fun n => { n with owner := 0 })) ∧
    (¬ AddE T (at_ 3 fun i => baseAdd T i.2 i.1) ∧ ¬ AddE T (at_ 2 fun i => do
        baseAdd T i.2 i.1
        setB fun s => s.onCont i.2 fun g => { g with gacts := i.1 :: g.gacts }) ∧ ¬ AddE T (at_ 3 fun i => setB (pushGact i.1 i.2))) ∧
    (¬ AddE T (at_ 5 fun i => do
        addPlain T i.1 3
        setB (pushGact i.1 i.2)) ∧ ¬ AddE T (at_ 5 fun i => groupAdd T i.1 i.2) ∧ ¬ AddE T (at_ 4 fun i => addPlain T i.1 0)) ∧
    (¬ AddE T (at_ 0 fun i => groupAdd T i.1 2) ∧ ¬ AddE T (at_ 0 fun i => groupAdd T i.1 1) ∧ ¬ AddE T (at_ 0 fun i => baseAdd T i.2 i.1)) :=
  ⟨⟨noU (baseAddE T) (2, 4) se (seeB unit) (by decide +kernel), noU (baseAddE T) (2, 6) { se with cores := se.cores.map fun k => { k with neg := false } } (seeB unit) (by decide +kernel), noU (baseAddE T) (2, 6) se (seeB unit) (by decide +kernel)⟩,
   ⟨noU (addE T) (6, 3) se (seeB unit) (by decide +kernel), noU (addE T) (6, 2) se (seeB unit) (by decide +kernel), noU (addE T) (6, 3) se (seeB unit) (by decide +kernel)⟩,
   ⟨noU (addE T) (5, 5) se (seeB unit) (by decide +kernel), noU (addE T) (6, 5) se (seeB unit) (by decide +kernel), noU (addE T) (6, 4) se (seeB unit) (by decide +kernel)⟩,
   noU (addE T) (5, 0) se (seeB unit) (by decide +kernel), noU (addE T) (6, 0) se (seeB unit) (by decide +kernel), noU (addE T) (6, 0) se (seeB unit) (by decide +kernel)⟩
end PyLean.CoreLibs.ArgMod.Build
