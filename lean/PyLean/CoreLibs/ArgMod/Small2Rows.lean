import PyLean.CoreLibs.ArgMod.Small2

/-! The rows of the texts, `Namespace`, `FileType` and the printing methods, with wrong functions. -/

namespace PyLean.CoreLibs.ArgMod.Small

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSectionVars false

section
variable {ω U : Type} [DecidableEq U] (W : World ω U) (H : Host ω U) (E : Term ω U) (P : Printer U)
/-- The outcomes of `m` are those that the statement gives, and it gives no other. -/
def ValE {ι α : Type} (S : ι → St ω U → Out (Exc U) (St ω U) α → (α → St ω U → Prop) → Prop) (m : ι → M ω U α) : Prop := ∀ i, Exact (fun s R => S i s R fun v s => R = (.ok v, s)) (m i)
def UnitE {ι : Type} (S : ι → St ω U → Out (Exc U) (St ω U) Unit → (St ω U → Prop) → Prop) (m : ι → M ω U Unit) : Prop := ∀ i, Exact (fun s R => S i s R fun s => R = (.ok (), s)) (m i)
/-- For a function that never comes back. -/
def StopE {ι : Type} (S : ι → St ω U → Out (Exc U) (St ω U) Unit → Prop) (m : ι → M ω U Unit) : Prop := ∀ i, Exact (fun s R => S i s R) (m i)
theorem valE {ι α : Type} {S : ι → St ω U → Out (Exc U) (St ω U) α → (α → St ω U → Prop) → Prop} {m : ι → M ω U α} (h : ∀ i s R k, S i s R k ↔ Then (m i s) R k) : ValE S m := fun i => exact_of fun s R k => h i s R k
theorem unitE {ι : Type} {S : ι → St ω U → Out (Exc U) (St ω U) Unit → (St ω U → Prop) → Prop} {m : ι → M ω U Unit} (h : ∀ i s R k, S i s R k ↔ Then (m i s) R fun _ s => k s) : UnitE S m := fun i => exact_unit fun s R k => h i s R k

abbrev HolderArg (U : Type) := (PStr → Bool) × PStr × List (Val U) × List (PStr × Val U)
def HolderE (m : HolderArg U → M ω U PStr) : Prop := ValE (fun i => HolderIs W i.1 i.2.1 i.2.2.1 i.2.2.2) m
def NsEqE (m : NS U × Option (NS U) → M ω U (Option Bool)) : Prop := ValE (fun i => NsEqIs W i.1 i.2) m
def FileInitE (m : PStr × Int × Option PStr × Option PStr → M ω U FileTy) : Prop := ValE (fun i => FileInitIs H i.1 i.2.1 i.2.2.1 i.2.2.2) m
def FileCallE (m : FileTy × PStr → M ω U (Val U)) : Prop := ValE (fun i => FileCallIs W H i.1 i.2) m
def ProgE (m : Option PStr → M ω U PStr) : Prop := ValE (ProgIs H) m
def ModuleE (m : PStr → M ω U (Val U)) : Prop := ValE (ModuleIs H) m
def MessageE (m : PStr × Val U → M ω U Unit) : Prop := UnitE (fun i => MessageIs W E i.1 i.2) m
def ThemeE (m : Val U → M ω U Theme) : Prop := ValE (ThemeIs E P) m
def FormatterE (m : Val U → M ω U (Val U)) : Prop := ValE (FormatterIs E P) m
def ValidationE (m : Option (Val U) → M ω U (Val U × Option (Val U))) : Prop := ValE (ValidationIs E P) m
def UsageE (m : Option (Val U) → M ω U PStr) : Prop := ValE (UsageIs E P) m
def HelpE (m : Option (Val U) → M ω U PStr) : Prop := ValE (HelpIs E P) m
def PrintUsageE (m : Val U → M ω U Unit) : Prop := UnitE (PrintIs W E P (UsageIs E P) (formatUsage E P)) m
def PrintHelpE (m : Val U → M ω U Unit) : Prop := UnitE (PrintIs W E P (HelpIs E P) (formatHelp E P)) m
def ExitE (m : Int × PStr → M ω U Unit) : Prop := StopE (fun i => ExitIs W E i.1 i.2) m
def ErrE (m : PStr → M ω U Unit) : Prop := StopE (ErrorMIs W E P) m
def WarnE (m : PStr → M ω U Unit) : Prop := UnitE (WarningIs W E P) m
theorem holderE : HolderE W fun i => holderRepr W i.1 i.2.1 i.2.2.1 i.2.2.2 := valE fun i s R k => holder_iff W _ _ _ _ s R k
theorem nsEqE : NsEqE W fun i => nsEq W i.1 i.2 := valE fun i s R k => nsEq_iff W _ _ s R k
theorem fileInitE : FileInitE H fun i => fileInit H i.1 i.2.1 i.2.2.1 i.2.2.2 := valE fun i s R k => fileInit_iff H _ _ _ _ s R k
theorem fileCallE : FileCallE W H fun i => fileCall W H i.1 i.2 := valE fun i s R k => fileCall_iff W H _ _ s R k
theorem progE : ProgE H (progName H) := valE fun i s R k => prog_iff H i s R k
theorem moduleE : ModuleE H (moduleAttr H) := valE fun i s R k => module_iff H i s R k
theorem messageE : MessageE W E fun i => printMessage W E i.1 i.2 := unitE fun i s R k => message_iff W E _ _ s R k
theorem themeE : ThemeE E P (getTheme E P) := valE fun i s R k => theme_iff E P i s R k
theorem formatterE : FormatterE E P (getFormatter E P) := valE fun i s R k => formatter_iff E P i s R k
theorem validationE : ValidationE E P (validation E P) := valE fun i s R k => validation_iff E P i s R k
theorem usageE : UsageE E P (formatUsage E P) := valE fun i s R k => usage_iff E P i s R k
theorem helpE : HelpE E P (formatHelp E P) := valE fun i s R k => help_iff E P i s R k
theorem printUsageE : PrintUsageE W E P (printUsage W E P) := unitE fun i s R k => print_iff W E P _ _ (usage_iff E P) i s R k
theorem printHelpE : PrintHelpE W E P (printHelp W E P) := unitE fun i s R k => print_iff W E P _ _ (help_iff E P) i s R k
theorem exitE : ExitE W E fun i => exit W E i.1 i.2 := fun i s R => (exit_iff W E _ _ s R _).trans (then_last ..)
theorem errE : ErrE W E P (errorM W E P) := fun i s R => (errorM_iff W E P i s R _).trans (then_last ..)
theorem warnE : WarnE W E P (warningM W E P) := unitE fun i s R k => warning_iff W E P i s R k
end

/-! ### Rows -/

def kwNames : List String := ["option_strings", "dest", "nargs", "const", "default", "type", "choices", "required", "help", "metavar", "deprecated"]
def parserNames : List String := ["prog", "usage", "description", "formatter_class", "conflict_handler", "add_help"]
abbrev KwFn := ∀ U, Attrs U → String → Except (Exc U) (List (String × Val U))
/-- `FileType.__repr__`: the mode; the size if it is not -1; `encoding` and `errors` if they are not None. -/
def FileReprE (g : PStr → FileTy → PStr) : Prop := ∀ cls m b, (∀ (e r : Option PStr), ∃ l, l = (e.map (fun x => cs "encoding=" ++ repr x)).toList ++ (r.map (fun x => cs "errors=" ++ repr x)).toList ∧
  g cls ⟨m, b, e, r⟩ = cls ++ cs "(" ++ join (cs ", ") (if b = -1 then repr m :: l else repr m :: intText b :: l) ++ cs ")")
theorem fileReprE : FileReprE fileRepr := by
  intro cls m b e r
  refine ⟨_, rfl, ?_⟩
  unfold fileRepr; dsimp only
  have h : ∀ (n : String) (n' : PStr) (v : Option PStr), cs n ++ cs "=" = n' → (v.toList.map fun x => cs n ++ cs "=" ++ repr x) = (v.map (fun x => n' ++ repr x)).toList := by
    intro n n' v h; subst h; cases v <;> rfl
  rw [h "encoding" (cs "encoding=") e (by decide), h "errors" (cs "errors=") r (by decide)]
  split <;> rfl
def UsageTextE (g : ∀ U, List PStr → Except (Exc U) PStr) (b : List PStr → PStr) : Prop := (∀ U, g U [] = .error (.py "IndexError" (cs "list index out of range")) ∧ ∀ o l, g U (o :: l) = .ok o) ∧
  b [] = [] ∧ (∀ o, b [o] = o) ∧ ∀ o p l, b (o :: p :: l) = o ++ cs " | " ++ b (p :: l)
theorem usageTextE : UsageTextE (fun _ => usage) booleanUsage := ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩, rfl, fun _ => rfl, fun _ _ _ => by unfold booleanUsage; simp [join]⟩
/-- `ArgumentError.__str__`: the message alone without a name. -/
def ErrTextE (g : Option PStr → PStr → PStr) : Prop := ∀ m, g none m = m ∧ ∀ n, g (some n) m = cs "argument " ++ n ++ cs ": " ++ m
/-- Wrong: always the message alone; None as a name; the name after the message. -/
theorem errTextWrong : ¬ ErrTextE (fun _ m => m) ∧ ¬ ErrTextE (fun n m => cs "argument " ++ nameText n ++ cs ": " ++ m) ∧ ¬ ErrTextE (fun n m => match n with | none => m | some n => m ++ cs ": argument " ++ n) :=
  ⟨fun h => absurd ((h [1]).2 [2]) (by decide +kernel), fun h => absurd (h [1]).1 (by decide +kernel), fun h => absurd ((h [1]).2 [2]) (by decide +kernel)⟩
def TextRow : Prop := ErrTextE argText ∧ PickE kwNames (fun _ => actionKwargs) ∧ PickE parserNames (fun _ => parserKwargs) ∧ UsageTextE (fun _ => usage) booleanUsage ∧
  ∀ (ω U : Type) [DecidableEq U] (W : World ω U), HolderE W fun i => holderRepr W i.1 i.2.1 i.2.2.1 i.2.2.2
theorem textRow_proven : TextRow := ⟨fun _ => ⟨rfl, fun _ => rfl⟩, pickE _, pickE _, usageTextE, fun _ _ _ W => holderE W⟩
def NamespaceRow : Prop := NsE (fun _ => nsInit) (fun _ => nsHas) ∧ ∀ (ω U : Type) [DecidableEq U] (W : World ω U), NsEqE W fun i => nsEq W i.1 i.2
theorem namespaceRow_proven : NamespaceRow := ⟨nsE, fun _ _ _ W => nsEqE W⟩
def FileRow : Prop := FileReprE fileRepr ∧ ∀ (ω U : Type) [DecidableEq U] (W : World ω U) (H : Host ω U), (FileInitE H fun i => fileInit H i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ FileCallE W H fun i => fileCall W H i.1 i.2
theorem fileRow_proven : FileRow := ⟨fileReprE, fun _ _ _ W H => ⟨fileInitE H, fileCallE W H⟩⟩
def ProgRow : Prop := (∀ (ω U : Type) [DecidableEq U] (H : Host ω U), ProgE H (progName H) ∧ ModuleE H (moduleAttr H)) ∧
  ∀ s, (∀ t, s = t ++ cs ".__main__" → noMain s = t) ∧ ((∀ t, s ≠ t ++ cs ".__main__") → noMain s = s)
theorem progRow_proven : ProgRow := ⟨fun _ _ _ H => ⟨progE H, moduleE H⟩, noMain_spec⟩
def PrintRow : Prop := ∀ (ω U : Type) [DecidableEq U] (W : World ω U) (E : Term ω U) (P : Printer U), (MessageE W E fun i => printMessage W E i.1 i.2) ∧ ThemeE E P (getTheme E P) ∧ FormatterE E P (getFormatter E P) ∧
  ValidationE E P (validation E P) ∧ UsageE E P (formatUsage E P) ∧ HelpE E P (formatHelp E P) ∧ PrintUsageE W E P (printUsage W E P) ∧ PrintHelpE W E P (printHelp W E P)
theorem printRow_proven : PrintRow := fun _ _ _ W E P => ⟨messageE W E, themeE E P, formatterE E P, validationE E P, usageE E P, helpE E P, printUsageE W E P, printHelpE W E P⟩
def ExitRow : Prop := ∀ (ω U : Type) [DecidableEq U] (W : World ω U) (E : Term ω U) (P : Printer U), (ExitE W E fun i => exit W E i.1 i.2) ∧ ErrE W E P (errorM W E P) ∧ WarnE W E P (warningM W E P)
theorem exitRow_proven : ExitRow := fun _ _ _ W E P => ⟨exitE W E, errE W E P, warnE W E P⟩

/-! ### Constant bodies -/

/-- Bodies that are constant or give one part of an object: `_AttributeHolder._get_kwargs` gives the attributes in their order, `_get_args` an empty list; `_copy_items` a new empty list for None, the same items for a list, and else what `copy.copy` gives; `_identity` its
argument; `Action.__call__` a NotImplementedError; `convert_arg_line_to_args` a list of the line alone; `_SubParsersAction._get_subactions` the attribute `_choices_actions`; `_ColorlessTheme.__getattr__` an empty text, and an AttributeError with the name for one that begins with `_`. -/
structure Consts where
  kwargs : ∀ U, Attrs U → List (String × Val U)
  args : ∀ U, Attrs U → List (Val U)
  copy : ∀ ω U, World ω U → Val U → M ω U (Val U)
  identity : ∀ U, Val U → Val U
  call : ∀ ω U, Val U → M ω U (Val U)
  convert : PStr → List PStr
  subactions : ∀ U, Attrs U → Option (Val U)
  colorless : ∀ U, PStr → Except (Exc U) PStr
def consts : Consts where
  kwargs _ o := o
  args _ _ := []
  copy _ _ W := copyItems W
  identity _ v := v
  call _ _ _ := err "NotImplementedError" ".__call__() not defined"
  convert s := [s]
  subactions _ o := o.lookup "_choices_actions"
  colorless _ := colorless
def ConstRow (c : Consts) : Prop := (∀ U o, c.kwargs U o = o) ∧ (∀ U o, c.args U o = []) ∧
  (∀ ω U (W : World ω U) s, c.copy ω U W .none s = (.ok (.list []), s) ∧ (∀ v, v ≠ .none → (∀ u, v ≠ .other u) → c.copy ω U W v s = (.ok v, s)) ∧ ∀ u, c.copy ω U W (.other u) s = run (W.copy u) s) ∧
  (∀ U v, c.identity U v = v) ∧ (∀ ω U v s, c.call ω U v s = (.error (.py "NotImplementedError" (cs ".__call__() not defined")), s)) ∧ (∀ s, c.convert s = [s]) ∧
  (∀ U (a : Args U) p k m l d, c.subactions U (subParsers a p k m l d) = some (.other l)) ∧
  ∀ U, (∀ t, c.colorless U (95 :: t) = .error (.py "AttributeError" (95 :: t))) ∧ c.colorless U [] = .ok [] ∧ ∀ x t, x ≠ 95 → c.colorless U (x :: t) = .ok []
theorem constRow_proven : ConstRow consts := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, fun v h1 h2 => by cases v with | none => exact absurd rfl h1 | other u => exact absurd rfl (h2 u) | _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ _ _ => rfl,
  fun _ => ⟨fun _ => rfl, rfl, fun x t h => by show Small.colorless (x :: t) = _; unfold Small.colorless; rw [if_neg (by simpa using h)]⟩⟩
def ConstBodies : Prop := ConstRow consts
theorem constBodies : ConstBodies := constRow_proven
theorem constWrong : ¬ ConstRow { consts with kwargs := fun _ _ => [] } ∧ ¬ ConstRow { consts with args := fun _ o => o.map (·.2) } ∧ ¬ ConstRow { consts with copy := fun _ _ _ v => pure v } ∧ ¬ ConstRow { consts with copy := fun _ _ W v => match v with | .str _ | .int _ => err "TypeError" "x" | v => copyItems W v } ∧ ¬ ConstRow { consts with identity := fun _ _ => .none } ∧
    ¬ ConstRow { consts with call := fun _ _ _ => pure .none } ∧ ¬ ConstRow { consts with convert := fun s => s.splitOn 32 } ∧ ¬ ConstRow { consts with subactions := fun _ o => o.lookup "choices" } ∧ ¬ ConstRow { consts with colorless := fun _ _ => .ok [] } := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.1 Nat [("a", .none)]) (by simp)
  · exact absurd (h.2.1 Nat [("a", .none)]) (by simp)
  · exact absurd (congrArg (see Val.code) (h.2.2.1 Log Nat T e0).1) (by decide +kernel)
  · exact absurd (congrArg (see Val.code) ((h.2.2.1 Log Nat T e0).2.1 (.str [120]) (by simp) (by simp))) (by decide +kernel)
  · exact absurd (h.2.2.2.1 Nat (.int 1)) (by simp)
  · exact absurd (congrArg (see Val.code) (h.2.2.2.2.1 Log Nat .none e0)) (by decide +kernel)
  · exact absurd (h.2.2.2.2.2.1 [97, 32, 98]) (by decide +kernel)
  · exact absurd (congrArg (fun o : Option (Val Nat) => (o.getD .none).code) (h.2.2.2.2.2.2.1 Nat {} .none .none 1 2 3)) (by decide +kernel)
  · exact absurd ((h.2.2.2.2.2.2.2 Nat).1 []) (by simp)

/-! ### Wrong functions -/

def HT : Host Log Nat where
  warn t c n := fun l => (.ok (), t :: note c (cs (toString n) :: l))
  stdio b := fun l => (.ok (.other b.toNat), note "std" l)
  buffer _ := fun l => (.ok (.other 9), note "buffer" l)
  open_ n _ _ _ _ := fun l => (if n = cs "no" then .error (.py "OSError" (cs "gone")) else if n = cs "bad" then .error (.py "ValueError" (cs "v")) else .ok (.other 5), note "open" l)
  text _ := fun l => (.ok (cs "gone"), note "text" l)
  argv0 := fun l => (.ok (match l with | [] => cs "/a/b" | _ => cs "/o"), note "argv" l)
  executable := fun l => (.ok (cs "/usr/py"), note "exe" l)
  spec := fun l => (.ok (some (cs "m.__main__", some (cs "/a/b"))), note "spec" l)
  base p := (p.reverse.takeWhile (· ≠ 47)).reverse
def ET (broken : String) : Term Log Nat where
  stdout := fun l => (.ok (.other 1), note "stdout" l)
  stderr := fun l => (.ok (.other 2), note "stderr" l)
  truth v := fun l => (.ok (match v with | .other 7 => false | _ => true), note "bool" l)
  write f t := fun l => (match f with | .other 3 => .error (.py "OSError" []) | .other 4 => .error (.py "ValueError" []) | _ => .ok (), (t ++ f.code) :: note "write" l)
  can _ := fun l => (.ok true, note "can" l)
  theme := fun l => (.ok ⟨[1], [2], [3], [4]⟩, note "theme" l)
  new p := fun l => (.ok (.other 8), p :: note "new" l)
  setColor _ b f := fun l => (.ok (), (b.toNat :: (f.getD (.int 77)).code) :: note "color" l)
  addUsage _ v := fun l => (.ok (), v.code :: note "usage" l)
  addText _ v := fun l => (.ok (), v.code :: note "text" l)
  start _ v := fun l => (.ok (), v.code :: note "start" l)
  addArguments _ v := fun l => (.ok (), v :: note "arguments" l)
  stop _ := fun l => (.ok (), note "stop" l)
  format _ := fun l => (if l.length < 9 ∧ broken = "type" then .error (.py "TypeError" []) else .ok (cs "TEXT"), note "format" l)
def PT : Printer Nat := { groups := [(.int 1, .int 2, [3]), (.int 4, .int 5, [6])], description := .int 7, epilog := .int 8 }
theorem otherV {ι α : Type} {S : ι → St Log Nat → Out (Exc Nat) (St Log Nat) α → (α → St Log Nat → Prop) → Prop} {m m' : ι → M Log Nat α} (h : ValE S m) (i : ι) (s : St Log Nat) (f : α → List Nat) (hn : see f (m' i s) ≠ see f (m i s)) : ¬ ValE S m' :=
  fun g => other (h i) s (see f) hn (g i)
theorem otherU {ι : Type} {S : ι → St Log Nat → Out (Exc Nat) (St Log Nat) Unit → (St Log Nat → Prop) → Prop} {m m' : ι → M Log Nat Unit} (h : UnitE S m) (i : ι) (s : St Log Nat) (hn : see unit (m' i s) ≠ see unit (m i s)) : ¬ UnitE S m' :=
  fun g => other (h i) s (see unit) hn (g i)
theorem otherS {ι : Type} {S : ι → St Log Nat → Out (Exc Nat) (St Log Nat) Unit → Prop} {m m' : ι → M Log Nat Unit} (h : StopE S m) (i : ι) (s : St Log Nat) (hn : see unit (m' i s) ≠ see unit (m i s)) : ¬ StopE S m' :=
  fun g => other (h i) s (see unit) hn (g i)
def codeK (r : Except (Exc Nat) (List (String × Val Nat))) : List Nat ⊕ Exc Nat := match r with | .ok a => .inl (codeA a) | .error e => .inr e
theorem pickWrong (names : List String) (g : KwFn) (o : Attrs Nat) (h1 : ∀ n ∈ names, (o.lookup n).isSome) (h2 : codeK (g Nat o "A") ≠ codeK (pick o "A" names)) : ¬ PickE names g := by
  intro H
  have hf : ∀ n ∈ names, o.lookup n = some ((o.lookup n).getD .none) := fun n hn => by obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h1 n hn); rw [hv]; rfl
  have e := (pickE names Nat o "A").1 _ hf
  exact h2 (by rw [(H Nat o "A").1 _ hf]; exact congrArg codeK e.symm)
def parserO : Attrs Nat := [("x", .int 9), ("prog", .int 1), ("usage", .int 2), ("description", .int 3), ("formatter_class", .int 4), ("conflict_handler", .int 5), ("add_help", .int 6)]
/-- Wrong: all attributes; an empty list; two of them exchanged. -/
theorem kwargsWrong : (¬ PickE kwNames (fun _ o _ => .ok o) ∧ ¬ PickE kwNames (fun _ _ _ => .ok []) ∧ ¬ PickE kwNames (fun _ o c => pick o c ("dest" :: "option_strings" :: kwNames.drop 2))) ∧
    (¬ PickE parserNames (fun _ o _ => .ok o) ∧ ¬ PickE parserNames (fun _ _ _ => .ok []) ∧ ¬ PickE parserNames (fun _ o c => pick o c ("usage" :: "prog" :: parserNames.drop 2))) :=
  ⟨⟨pickWrong _ _ (("x", .int 9) :: action full) (by decide +kernel) (by decide +kernel), pickWrong _ _ (action full) (by decide +kernel) (by decide +kernel), pickWrong _ _ (action full) (by decide +kernel) (by decide +kernel)⟩,
   pickWrong _ _ parserO (by decide +kernel) (by decide +kernel), pickWrong _ _ parserO (by decide +kernel) (by decide +kernel), pickWrong _ _ parserO (by decide +kernel) (by decide +kernel)⟩
def ident (s : PStr) : Bool := decide (45 ∉ s)
def hArg : HolderArg Nat := (ident, cs "N", [.int 1], [(cs "a", .str (cs "q")), (cs "b-c", .int 2), (cs "d", .int 3)])
/-- Wrong: str() for repr(); every name as an identifier; only the identifiers; the usage of `format_usage`: all option strings, or the last one; the opposites joined by commas. -/
theorem textWrong : ¬ HolderE T (fun i => do
      let k ← mapX (fun q => do
        let r ← strM T q.2
        pure (q.1 ++ cs "=" ++ r)) i.2.2.2
      pure (i.2.1 ++ cs "(" ++ join (cs ", ") k ++ cs ")")) ∧ ¬ HolderE T (fun i => holderRepr T (fun _ => true) i.2.1 i.2.2.1 i.2.2.2) ∧ ¬ HolderE T (fun i => holderRepr T i.1 i.2.1 i.2.2.1 (i.2.2.2.filter fun q => i.1 q.1)) ∧
    ¬ UsageTextE (fun _ l => .ok (join (cs " | ") l)) booleanUsage ∧ ¬ UsageTextE (fun _ l => usage l.reverse) booleanUsage ∧ ¬ UsageTextE (fun _ l => .ok (l.headD [])) booleanUsage ∧
    ¬ UsageTextE (fun _ => usage) (join (cs ", ")) ∧ ¬ UsageTextE (fun _ => usage) (fun l => l.headD []) ∧ ¬ UsageTextE (fun _ => usage) (fun l => join (cs " | ") l.reverse) :=
  ⟨otherV (holderE T) hArg e0 id (by decide +kernel), otherV (holderE T) hArg e0 id (by decide +kernel), otherV (holderE T) hArg e0 id (by decide +kernel),
   fun h => absurd ((h.1 Nat).2 [1] [[2]]) (by simp [join, cs]), fun h => absurd ((h.1 Nat).2 [1] [[2]]) (by simp [usage]), fun h => absurd ((h.1 Nat).1) (by simp),
   fun h => absurd (h.2.2.2 [1] [2] []) (by decide +kernel), fun h => absurd (h.2.2.2 [1] [2] []) (by decide +kernel), fun h => absurd (h.2.2.2 [1] [2] []) (by decide +kernel)⟩
def obool : Option Bool → List Nat | none => [] | some b => [b.toNat]
/-- Wrong: only the names are compared; the order matters; False for an object that is no Namespace; the last attribute is lost; `in` looks at the values. -/
theorem namespaceWrong : ¬ NsEqE T (fun i => pure (i.2.map fun b => decide (i.1.map (·.1) = b.map (·.1)))) ∧ ¬ NsEqE T (fun i => if i.2.map (·.map (·.1)) = some (i.1.map (·.1)) then nsEq T i.1 i.2 else pure (some false)) ∧
    ¬ NsEqE T (fun i => match i.2 with | none => pure (some false) | b => nsEq T i.1 b) ∧
    ¬ NsE (fun _ l => nsInit l.dropLast) (fun _ => nsHas) ∧ ¬ NsE (fun _ l => (nsInit l).reverse) (fun _ => nsHas) ∧ ¬ NsE (fun _ _ => []) (fun _ => nsHas) ∧
    ¬ NsE (fun _ => nsInit) (fun _ _ _ => true) ∧ ¬ NsE (fun _ => nsInit) (fun _ _ _ => false) ∧ ¬ NsE (fun _ => nsInit) (fun _ ns k => match ns.lookup k with | some .none => false | some _ => true | none => false) :=
  ⟨otherV (nsEqE T) ([(cs "a", .other 1)], some [(cs "a", .other 2)]) e0 obool (by decide +kernel), otherV (nsEqE T) ([(cs "a", .other 1), (cs "b", .other 1)], some [(cs "b", .other 1), (cs "a", .other 1)]) e0 obool (by decide +kernel),
   otherV (nsEqE T) ([], none) e0 obool (by decide +kernel),
   fun h => absurd ((h Nat).1 [([1], .int 1)] (by decide)) (by simp [nsInit]), fun h => absurd (congrArg (List.map (·.1)) ((h Nat).1 [([1], .int 1), ([2], .int 1)] (by decide))) (by decide +kernel), fun h => absurd ((h Nat).1 [([1], .int 1)] (by decide)) (by simp),
   fun h => absurd (((h Nat).2 [] [1]).1 rfl) (by simp), fun h => absurd (((h Nat).2 [([1], .int 1)] [1]).2 ⟨.int 1, by simp⟩) (by simp), fun h => absurd (((h Nat).2 [([1], .none)] [1]).2 ⟨.none, by simp⟩) (by simp [List.lookup])⟩
def codeF (t : FileTy) : List Nat := t.mode ++ t.bufsize.toNat :: t.encoding.getD [0] ++ t.errors.getD [0]
/-- Wrong: `-` is always `sys.stdin`; no `buffer`; an OSError passes; every exception is an ArgumentTypeError; no warning; encoding and errors exchanged; the size always in the repr; no `encoding=`; no mode. -/
theorem fileWrong : ¬ FileCallE T HT (fun i => if i.2 = cs "-" then std HT true (decide (98 ∈ i.1.mode)) else fileCall T HT i.1 i.2) ∧
    ¬ FileCallE T HT (fun i => if i.2 = cs "-" then std HT (decide (114 ∈ i.1.mode)) false else fileCall T HT i.1 i.2) ∧ ¬ FileCallE T HT (fun i => run (HT.open_ i.2 i.1.mode i.1.bufsize i.1.encoding i.1.errors)) ∧
    ¬ FileCallE T HT (fun i => tryX (fileCall T HT i.1 i.2) fun _ => some (raise (.argType []))) ∧
    ¬ FileInitE HT (fun i => pure ⟨i.1, i.2.1, i.2.2.1, i.2.2.2⟩) ∧ ¬ FileInitE HT (fun i => fileInit HT i.1 i.2.1 i.2.2.2 i.2.2.1) ∧ ¬ FileInitE HT (fun i => fileInit HT i.1 (-1) i.2.2.1 i.2.2.2) ∧
    ¬ FileReprE (fun c t => c ++ cs "(" ++ repr t.mode ++ cs ", " ++ intText t.bufsize ++ cs ")") ∧ ¬ FileReprE (fun c t => fileRepr c { t with encoding := none }) ∧ ¬ FileReprE (fun c t => fileRepr c { t with bufsize := -1 }) := by
  have file : ∀ (g : PStr → FileTy → PStr) (t : FileTy), g [] t ≠ fileRepr [] t → ¬ FileReprE g := by
    rintro g ⟨m, b, e, r⟩ h H
    obtain ⟨l, h1, h2⟩ := H [] m b e r
    obtain ⟨l', g1, g2⟩ := fileReprE [] m b e r
    subst h1; subst g1; exact h (h2.trans g2.symm)
  exact ⟨otherV (fileCallE T HT) ({ mode := cs "w" }, cs "-") e0 Val.code (by decide +kernel), otherV (fileCallE T HT) ({ mode := cs "rb" }, cs "-") e0 Val.code (by decide +kernel), otherV (fileCallE T HT) ({}, cs "no") e0 Val.code (by decide +kernel),
    otherV (fileCallE T HT) ({}, cs "bad") e0 Val.code (by decide +kernel), otherV (fileInitE HT) (cs "r", 1, some [1], some [2]) e0 codeF (by decide +kernel), otherV (fileInitE HT) (cs "r", 1, some [1], some [2]) e0 codeF (by decide +kernel),
    otherV (fileInitE HT) (cs "r", 1, some [1], some [2]) e0 codeF (by decide +kernel), file _ {} (by decide +kernel), file _ { encoding := some [97] } (by decide +kernel), file _ { bufsize := 2 } (by decide +kernel)⟩
/-- A state in which `sys.argv[0]` is no longer the origin of the module. -/
def e3 : St Log Nat := { ext := [[]] }
/-- Wrong: always the last part of `sys.argv[0]`; the module without asking for the origin; `.__main__` stays; no warning for `__version__`; every other name None; the name without quotes. -/
theorem progWrong : ¬ ProgE HT (fun p => match p with | some p => pure p | none => do
      let a ← run HT.argv0
      pure (HT.base a)) ∧ ¬ ProgE HT (fun p => match p with | some p => pure p | none => do
      let _ ← run HT.argv0
      let _ ← run HT.spec
      let e ← run HT.executable
      pure (HT.base e ++ cs " -m m")) ∧ ¬ ProgE HT (fun p => match p with | some p => pure p | none => do
      let _ ← run HT.argv0
      let _ ← run HT.spec
      let e ← run HT.executable
      pure (HT.base e ++ cs " -m m.__main__")) ∧ ¬ ModuleE HT (fun n => if n = cs "__version__" then pure (.str (cs "1.1")) else moduleAttr HT n) ∧ ¬ ModuleE HT (fun n => if n = cs "__version__" then moduleAttr HT n else pure .none) ∧
    ¬ ModuleE HT (fun n => if n = cs "__version__" then moduleAttr HT n else raise (.py "AttributeError" (cs "module 'argparse' has no attribute " ++ n))) :=
  ⟨otherV (progE HT) none e0 id (by decide +kernel), otherV (progE HT) none e3 id (by decide +kernel), otherV (progE HT) none e0 id (by decide +kernel), otherV (moduleE HT) (cs "__version__") e0 Val.code (by decide +kernel),
   otherV (moduleE HT) (cs "x") e0 Val.code (by decide +kernel), otherV (moduleE HT) (cs "x") e0 Val.code (by decide +kernel)⟩
def codeT (t : Theme) : List Nat := t.error ++ 0 :: t.warning ++ 0 :: t.message ++ 0 :: t.reset
def codeV (v : Val Nat × Option (Val Nat)) : List Nat := v.1.code ++ (match v.2 with | none => [0] | some v => 1 :: v.code)
/-- Wrong, three for each method; see the bodies. -/
theorem printWrong : (¬ MessageE T (ET "") (fun i => run ((ET "").write i.2 i.1)) ∧ ¬ MessageE T (ET "") (fun i => if i.1 = [] then pure () else run ((ET "").write i.2 i.1)) ∧
      ¬ MessageE T (ET "") (fun i => tryX (printMessage T (ET "") i.1 i.2) fun _ => some (pure ()))) ∧
    (¬ ThemeE (ET "") { PT with color := false } (fun _ => run (ET "").theme) ∧ ¬ ThemeE (ET "") PT (fun _ => pure {}) ∧ ¬ ThemeE (ET "") PT (fun _ => run (ET "").theme)) ∧
    (¬ FormatterE (ET "") PT (fun _ => run ((ET "").new PT.prog)) ∧ ¬ FormatterE (ET "") PT (fun _ => getFormatter (ET "") PT .none) ∧ ¬ FormatterE (ET "") PT (fun f => getFormatter (ET "") { PT with color := false } f)) ∧
    (¬ ValidationE (ET "") PT (fun _ => validation (ET "") PT none) ∧ ¬ ValidationE (ET "") PT (fun c => do
        let r ← validation (ET "") PT c
        pure (r.1, c)) ∧ ¬ ValidationE (ET "") PT (fun c => match c with | some f => pure (f, c) | none => do
        let f ← getFormatter (ET "") PT .none
        pure (f, some f))) ∧
    (¬ UsageE (ET "") PT (fun _ => formatUsage (ET "") PT none) ∧ ¬ UsageE (ET "") PT (fun f => do
        let f ← given (ET "") PT f
        run ((ET "").format f)) ∧ ¬ UsageE (ET "") PT (formatHelp (ET "") PT)) ∧
    (¬ HelpE (ET "") PT (formatUsage (ET "") PT) ∧ ¬ HelpE (ET "") PT (formatHelp (ET "") { PT with groups := PT.groups.reverse }) ∧ ¬ HelpE (ET "") PT (formatHelp (ET "") { PT with epilog := .none })) ∧
    (¬ PrintUsageE T (ET "") PT (printHelp T (ET "") PT) ∧ ¬ PrintUsageE T (ET "") PT (fun _ => printUsage T (ET "") PT .none) ∧ ¬ PrintUsageE T (ET "type") PT (fun f => do
        let g ← getFormatter (ET "type") PT f
        let t ← formatUsage (ET "type") PT (some g)
        printMessage T (ET "type") t f)) ∧
    (¬ PrintHelpE T (ET "") PT (printUsage T (ET "") PT) ∧ ¬ PrintHelpE T (ET "") PT (fun _ => printHelp T (ET "") PT .none) ∧ ¬ PrintHelpE T (ET "") PT (fun f => do
        let g ← getFormatter (ET "") PT f
        let _ ← formatHelp (ET "") PT (some g)
        pure ())) :=
  ⟨⟨otherU (messageE T (ET "")) ([], .other 1) e0 (by decide +kernel), otherU (messageE T (ET "")) (cs "t", .other 7) e0 (by decide +kernel), otherU (messageE T (ET "")) (cs "t", .other 4) e0 (by decide +kernel)⟩,
   ⟨otherV (themeE (ET "") _) .none e0 codeT (by decide +kernel), otherV (themeE (ET "") PT) .none e0 codeT (by decide +kernel), otherV (themeE (ET "") PT) .none e0 codeT (by decide +kernel)⟩,
   ⟨otherV (formatterE (ET "") PT) (.other 1) e0 Val.code (by decide +kernel), otherV (formatterE (ET "") PT) (.other 1) e0 Val.code (by decide +kernel), otherV (formatterE (ET "") PT) (.other 1) e0 Val.code (by decide +kernel)⟩,
   ⟨otherV (validationE (ET "") PT) (some (.other 1)) e0 codeV (by decide +kernel), otherV (validationE (ET "") PT) none e0 codeV (by decide +kernel), otherV (validationE (ET "") PT) none e0 codeV (by decide +kernel)⟩,
   ⟨otherV (usageE (ET "") PT) (some (.other 1)) e0 id (by decide +kernel), otherV (usageE (ET "") PT) (some (.other 1)) e0 id (by decide +kernel), otherV (usageE (ET "") PT) (some (.other 1)) e0 id (by decide +kernel)⟩,
   ⟨otherV (helpE (ET "") PT) (some (.other 1)) e0 id (by decide +kernel), otherV (helpE (ET "") PT) (some (.other 1)) e0 id (by decide +kernel), otherV (helpE (ET "") PT) (some (.other 1)) e0 id (by decide +kernel)⟩,
   ⟨otherU (printUsageE T (ET "") PT) .none e0 (by decide +kernel), otherU (printUsageE T (ET "") PT) (.other 1) e0 (by decide +kernel), otherU (printUsageE T (ET "type") PT) (.other 1) e0 (by decide +kernel)⟩,
   ⟨otherU (printHelpE T (ET "") PT) .none e0 (by decide +kernel), otherU (printHelpE T (ET "") PT) (.other 1) e0 (by decide +kernel), otherU (printHelpE T (ET "") PT) (.other 1) e0 (by decide +kernel)⟩⟩
/-- Wrong: `exit` comes back; the message is lost; the status is always 0; `error` without the usage, with the status 1, or as an ArgumentError; a warning with the usage, to `sys.stdout`, or that ends the program. -/
theorem exitWrong : (¬ ExitE T (ET "") (fun i => printMessage T (ET "") i.2 .none) ∧ ¬ ExitE T (ET "") (fun i => raise (.exit i.1)) ∧ ¬ ExitE T (ET "") (fun i => exit T (ET "") 0 i.2)) ∧
    (¬ ErrE T (ET "") PT (fun t => exit T (ET "") 2 (line PT (cs "error") [1] ⟨[1], [2], [3], [4]⟩ t)) ∧ ¬ ErrE T (ET "") PT (fun t => tryX (errorM T (ET "") PT t) fun _ => some (raise (.exit 1))) ∧ ¬ ErrE T (ET "") PT (fun t => raise (.arg none t))) ∧
    (¬ WarnE T (ET "") PT (fun t => do
        printUsage T (ET "") PT .none
        warningM T (ET "") PT t) ∧ ¬ WarnE T (ET "") PT (fun t => do
        let f ← run (ET "").stdout
        printMessage T (ET "") t f) ∧ ¬ WarnE T (ET "") PT (errorM T (ET "") PT)) :=
  ⟨⟨otherS (exitE T (ET "")) (1, cs "t") e0 (by decide +kernel), otherS (exitE T (ET "")) (1, cs "t") e0 (by decide +kernel), otherS (exitE T (ET "")) (1, cs "t") e0 (by decide +kernel)⟩,
   ⟨otherS (errE T (ET "") PT) (cs "t") e0 (by decide +kernel), otherS (errE T (ET "") PT) (cs "t") e0 (by decide +kernel), otherS (errE T (ET "") PT) (cs "t") e0 (by decide +kernel)⟩,
   otherU (warnE T (ET "") PT) (cs "t") e0 (by decide +kernel), otherU (warnE T (ET "") PT) (cs "t") e0 (by decide +kernel), otherU (warnE T (ET "") PT) (cs "t") e0 (by decide +kernel)⟩
end PyLean.CoreLibs.ArgMod.Small
