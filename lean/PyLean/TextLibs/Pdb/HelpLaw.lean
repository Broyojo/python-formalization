import PyLean.TextLibs.Pdb.Help
import PyLean.TextLibs.Pdb.CmdText
import PyLean.TextLibs.Pdb.ReadLaw

/-! The laws of help and of completion -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `Get` for a name that is made from the arguments -/
def GetT {β : Type} (s : S) (n : T) (c : String) (y : R β) (K : V → Prop) : Prop := (s.attrs n = none → y = (.error (noAttr n c), s)) ∧ ∀ v, s.attrs n = some v → K v
theorem getT_iff {β : Type} {s : S} {n c} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : GetT s n c y K ↔ y = Then (getA n c w s) k := by
  unfold GetT getA
  cases s.attrs n with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some v => exact ⟨fun l => (h v).1 (l.2 v rfl), fun l => ⟨fun q => (by cases q), fun _ q => (by cases q; exact (h v).2 l)⟩⟩
def World.askT (w : World) (fn : T) (args : List V) (s : S) : R V := w.call ⟨fn, args, []⟩ s

/-! ### help -/
/-- The method help_ and the argument is called when there is one. When there is none, or the call raises an AttributeError, the command do_ and the argument is looked for. -/
def TopicAt (arg : T) (w : World) (s : S) (x : R (Option (V ⊕ V))) : Prop :=
  let Command (s : S) : Prop := (s.attrs (cs "self.do_" ++ arg) = none → x = (.ok none, s)) ∧ ∀ c, s.attrs (cs "self.do_" ++ arg) = some c → x = (.ok (some (.inr c)), s)
  (s.attrs (cs "self.help_" ++ arg) = none → Command s) ∧ (∀ v, s.attrs (cs "self.help_" ++ arg) = some v → Or (w.askT (cs "self.help_" ++ arg) [] s) ["AttributeError"] x (fun _ s => Command s) fun v s => x = (.ok (some (.inl v)), s))
theorem noAttr_is (n : T) (c : String) : ["AttributeError"].any (noAttr n c).is = true := by
  have h : (cs "AttributeError" == cs "AttributeError") = true := beq_self_eq_true _
  simp only [X.is, noAttr, builtinX, List.any_cons, List.any_nil, Bool.or_false, List.cons_append, List.contains_cons, h, Bool.true_or]
theorem topic_iff {arg w s x} : TopicAt arg w s x ↔ x = helpTopic arg w s := by
  have command : ∀ s : S, ((s.attrs (cs "self.do_" ++ arg) = none → x = (.ok none, s)) ∧ ∀ c, s.attrs (cs "self.do_" ++ arg) = some c → x = (.ok (some (.inr c)), s)) ↔
      x = Else (Then (getA (cs "self.do_" ++ arg) "Pdb" w s) fun c s => (.ok (some (.inr c)), s)) ["AttributeError"] (fun _ s => (.ok none, s)) fun a s => (.ok a, s) := fun s => by
    unfold getA
    cases s.attrs (cs "self.do_" ++ arg) with
    | none => simp only [then_error, Else, noAttr_is, if_true]; exact ⟨fun l => l.1 trivial, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
    | some c => simp only [then_ok, Else]; exact ⟨fun l => l.2 c rfl, fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact l⟩⟩
  have e : helpTopic arg w s = match s.attrs (cs "self.help_" ++ arg) with
      | none => Else (Then (getA (cs "self.do_" ++ arg) "Pdb" w s) fun c s => (.ok (some (.inr c)), s)) ["AttributeError"] (fun _ s => (.ok none, s)) fun a s => (.ok a, s)
      | some _ => Else (w.askT (cs "self.help_" ++ arg) [] s) ["AttributeError"] (fun _ s => Else (Then (getA (cs "self.do_" ++ arg) "Pdb" w s) fun c s => (.ok (some (.inr c)), s)) ["AttributeError"] (fun _ s => (.ok none, s)) fun a s => (.ok a, s))
          fun v s => (.ok (some (.inl v)), s) := by
    unfold helpTopic
    simp only [try_run, bind_run, pure_run, callT_run]
    conv => lhs; arg 1; arg 1; unfold getA
    cases s.attrs (cs "self.help_" ++ arg) with
    | none => simp only [then_error]; conv => lhs; arg 1; unfold Else
              simp only [noAttr_is, if_true]
    | some v =>
      simp only [then_ok]; unfold World.askT
      rcases w.call ⟨cs "self.help_" ++ arg, [], []⟩ s with ⟨er | a, s1⟩
      · simp only [then_error]
        conv => lhs; arg 1; unfold Else
        conv => rhs; unfold Else
        by_cases h : ["AttributeError"].any er.is = true
        · simp only [h, if_true]; rfl
        · simp only [h]; simp [Else, h]
      · rfl
  rw [e]; unfold TopicAt
  cases s.attrs (cs "self.help_" ++ arg) with
  | none => exact ⟨fun l => (command s).1 (l.1 rfl), fun l => ⟨fun _ => (command s).2 l, fun _ q => by cases q⟩⟩
  | some v =>
    have k := @or_iff V _ (w.askT (cs "self.help_" ++ arg) [] s) ["AttributeError"] x _ _ _ _ (fun _ s => command s) (fun v s => Iff.rfl (a := x = (.ok (some (.inl v)), s)))
    exact ⟨fun l => k.1 (l.2 v rfl), fun l => ⟨fun q => (by cases q), fun _ q => k.2 l⟩⟩
/-- `do_help`: for the empty text the help of cmd. Else what the topic gives; or, for a command, the error that says that Python runs with -OO, or that it has no text, or else the message made of its text; an error for neither of them. -/
def HelpAt (arg : T) (w : World) (s : S) (y : R V) : Prop := (arg = [] → y = w.ask "cmd.Cmd.do_help" [.str arg] s) ∧ (¬arg = [] → Step (TopicAt arg w s) y fun t s =>
  (t = none → On (w.ask "self.error" [.str (cs "No help for " ++ quoted arg)] s) y fun _ s => y = (.ok .none, s)) ∧ (∀ v, t = some (.inl v) → y = (.ok v, s)) ∧
  ∀ c, t = some (.inr c) → IsNumber (sysV s "sys.flags.optimize") s y fun o =>
    (o ≥ 2 → On (w.ask "self.error" [.str (cs "No help for " ++ quoted arg ++ cs "; please do not run Python with -OO if you need command help")] s) y fun _ s => y = (.ok .none, s)) ∧
    (¬o ≥ 2 → On (w.ask "__doc__" [c] s) y fun d s =>
      (d = .none → On (w.ask "self.error" [.str (cs "No help for " ++ quoted arg ++ cs "; __doc__ string missing")] s) y fun _ s => y = (.ok .none, s)) ∧
      (¬d = .none → On (w.ask "__doc__" [c] s) y fun d s => On (w.ask "self._help_message_from_doc" [d] s) y fun m s => On (w.ask "self.message" [m] s) y fun _ s => y = (.ok .none, s))))
theorem help_iff {arg w s y} : HelpAt arg w s y ↔ y = doHelp arg w s := by
  unfold doHelp; simp only [ite_run, bind_run, ask_run]
  refine if_iff Iff.rfl (step_iff (fun _ => topic_iff) fun t s => ?_)
  rcases t with _ | v | c
  · have k := @on_iff V V (w.ask "self.error" [.str (cs "No help for " ++ quoted arg)] s) y _ _ fun _ s => Iff.rfl (a := y = (.ok .none, s))
    exact ⟨fun l => k.1 (l.1 rfl), fun l => ⟨fun _ => k.2 l, fun _ q => (by cases q), fun _ q => by cases q⟩⟩
  · exact ⟨fun l => l.2.1 v rfl, fun l => ⟨fun q => (by cases q), fun _ q => (by cases q; exact l), fun _ q => by cases q⟩⟩
  · simp only [bind_run, getS, then_ok, ite_run, ask_run, pure_run]
    constructor
    · intro l
      exact (isNumber_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl))).1 (l.2.2 c rfl)
    · intro l
      refine ⟨fun q => (by cases q), fun _ q => (by cases q), fun _ q => ?_⟩
      cases q
      exact (isNumber_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl))).2 l
/-- `help_exec`: its own text without the blanks at both ends is told, an empty one when Python has taken it away. -/
def HelpExecAt (w : World) (s : S) (y : R V) : Prop := Get s "self.help_exec" "Pdb" y fun h => On (w.ask "__doc__" [h] s) y fun d s =>
  (d.truth = true → IsText d s y fun t => On (w.ask "self.message" [.str (Bd.strip t)] s) y fun _ s => y = (.ok .none, s)) ∧ (¬d.truth = true → On (w.ask "self.message" [.str []] s) y fun _ s => y = (.ok .none, s))
theorem helpExec_iff {w s y} : HelpExecAt w s y ↔ y = helpExec w s := by
  unfold helpExec; simp only [bind_run, ite_run, ask_run, pure_run, then_ite, then_ok]
  exact get_iff fun _ => on_iff fun _ _ => if_iff (isText_iff fun _ => on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)
/-- `help_pdb`: help of the module, whose answer is dropped -/
def HelpPdbAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "help" [] s) y fun _ s => y = (.ok .none, s)
theorem helpPdb_iff {w s y} : HelpPdbAt w s y ↔ y = helpPdb w s := on_iff fun _ _ => Iff.rfl

/-! ### Completion -/
def IsTexts {β : Type} (v : V) (s : S) (y : R β) (K : List T → Prop) : Prop := (∀ l, textsOf v = some l → K l) ∧ (textsOf v = none → y = (.error badShape, s))
theorem Eq.congr_right_iff {α : Type} {a b c : α} (h : b = c) : a = b ↔ a = c := by rw [h]
theorem isTexts_iff {β : Type} {v} {s : S} {y : R β} {K} {k : List T → S → R β} {w} (h : ∀ l, K l ↔ y = k l s) : IsTexts v s y K ↔ y = Then (textsM v w s) k := by
  unfold IsTexts textsM
  cases textsOf v with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some m => exact ⟨fun l => (h m).1 (l.1 m rfl), fun l => ⟨fun _ q => (by cases q; exact (h m).2 l), fun q => by cases q⟩⟩
/-- `for a in l:` with a variable b; P says what a turn makes of it. -/
def Each {α β : Type} (P : β → α → World → S → R β → Prop) (w : World) : List α → β → S → R β → Prop
  | [], b, s, r => r = (.ok b, s)
  | a :: l, b, s, r => Step (P b a w s) r fun b s => Each P w l b s r
theorem each_iff {α β : Type} {P : β → α → World → S → R β → Prop} {f : β → α → M β} (h : ∀ b a w s r, P b a w s r ↔ r = f b a w s) (w) : ∀ l b s r, Each P w l b s r ↔ r = forL f l b w s
  | [], _, _, _ => Iff.rfl
  | _ :: l, _, _, _ => by unfold Each forL; rw [bind_run]; exact step_iff (fun _ => h _ _ _ _ _) fun _ _ => each_iff h w l _ _ _
/-- `import readline`, with K true when it is there and false for an ImportError -/
theorem readline_then {β : Type} (k : Bool → S → R β) (w s) : Then ((tryX (do let _ ← call "import readline"; return true) ["ImportError"] fun _ => return false : M Bool) w s) k = Else (w.ask "import readline" [] s) ["ImportError"] (fun _ s => k false s) fun _ s => k true s := by
  rw [try_run, bind_run, ask_run]
  rcases w.ask "import readline" [] s with ⟨e | a, s⟩
  · simp only [then_error, Else]; split <;> rfl
  · rfl
/-- `rlcompleter`: the class that was found before; else Completer of the module rlcompleter, which is kept; with readline, the completer that it had before the import is set again. -/
def ClassAt (w : World) (s : S) (y : R V) : Prop := (s.attrs (cs "self._rlcompleter") = none → Or (w.ask "import readline" [] s) ["ImportError"] y
    (fun _ s => On (w.ask "from rlcompleter import Completer" [] s) y fun c s => y = (.ok c, s.put [(cs "self._rlcompleter", c)]))
    fun _ s => On (w.ask "readline.get_completer" [] s) y fun old s => On (w.ask "from rlcompleter import Completer" [] s) y fun c s =>
      On (w.ask "readline.set_completer" [old] (s.put [(cs "self._rlcompleter", c)])) y fun _ s => Get s "self._rlcompleter" "Pdb" y fun c => y = (.ok c, s)) ∧
  ∀ c, s.attrs (cs "self._rlcompleter") = some c → y = (.ok c, s)
theorem self_iff {s : S} {n c} {y : R V} {w} : Get s n c y (fun v => y = (.ok v, s)) ↔ y = getA (cs n) c w s := by
  have : getA (cs n) c w s = Then (getA (cs n) c w s) fun v s => (.ok v, s) := by rcases getA (cs n) c w s with ⟨_ | _, _⟩ <;> rfl
  rw [this]; exact get_iff fun _ => Iff.rfl
theorem class_iff {w s y} : ClassAt w s y ↔ y = rlcompleterP w s := by
  unfold rlcompleterP ClassAt; simp only [bind_run, attr_run, then_ok]
  cases h : s.attrs (cs "self._rlcompleter") with
  | none =>
    simp only [if_true, bind_run, readline_then, ite_run, setCompleter, ask_run, set_run, then_ok, get_put, then_then, Bool.true_eq_false, if_false]
    have k := @or_iff V V (w.ask "import readline" [] s) ["ImportError"] y _ _ _ _ (fun _ s => on_iff (r := w.ask "from rlcompleter import Completer" [] s) fun c s => Iff.rfl (a := y = (.ok c, s.put [(cs "self._rlcompleter", c)])))
      (fun _ s => on_iff (r := w.ask "readline.get_completer" [] s) fun old s => on_iff (r := w.ask "from rlcompleter import Completer" [] s) fun c s =>
        on_iff (r := w.ask "readline.set_completer" [old] (s.put [(cs "self._rlcompleter", c)])) fun _ s => self_iff (w := w) (s := s) (n := "self._rlcompleter") (c := "Pdb"))
    exact ⟨fun l => k.1 (l.1 trivial), fun l => ⟨fun _ => k.2 l, fun _ q => by cases q⟩⟩
  | some c =>
    have e : (if some c = none then (do
          if (← (tryX (do let _ ← call "import readline"; return true) ["ImportError"] fun _ => return false : M Bool)) = false then (do setCompleter; getA (cs "self._rlcompleter")) else (do
            let prev ← call "readline.get_completer"; setCompleter; let _ ← call "readline.set_completer" [prev]; getA (cs "self._rlcompleter")) : M V) else getA (cs "self._rlcompleter")) w s = (.ok c, s) := by
      rw [if_neg (by simp)]; unfold getA; rw [h]
    exact ⟨fun l => (l.2 c rfl).trans e.symm, fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact l.trans e⟩⟩
/-- `completenames`: the commands of cmd, and the aliases that begin with the text; when there are none, the expressions, and when there are none of these, what completedefault gives. -/
def NamesAt (t line b e : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "cmd.Cmd.completenames" [t, line, b, e] s) y fun l s => IsList l s y fun l => Get s "self.aliases" "Pdb" y fun a => IsNames a s y fun a => IsText t s y fun p =>
  ∀ all, all = l ++ ((names a).filter fun n => starts p n).map .str → (all ≠ [] → y = (.ok (V.list all), s)) ∧ (¬all ≠ [] → On (w.ask "self._complete_expression" [t, line, b, e] s) y fun x s =>
    (x.truth = true → y = (.ok x, s)) ∧ (¬x.truth = true → y = w.ask "self.completedefault" [t, line, b, e] s))
theorem names_iff {t l b e w s y} : NamesAt t l b e w s y ↔ y = completenamesP t l b e w s := by
  unfold completenamesP; simp only [bind_run, ite_run, ask_run, pure_run]
  refine on_iff fun _ _ => isList_iff fun _ => get_iff fun _ => isNames_iff fun _ => isText_iff fun _ => ?_
  exact ⟨fun l => (if_iff Iff.rfl (on_iff fun _ _ => if_iff Iff.rfl Iff.rfl)).1 (l _ rfl), fun l _ h => by subst h; exact (if_iff Iff.rfl (on_iff fun _ _ => if_iff Iff.rfl Iff.rfl)).2 l⟩
/-- A file of the pattern: a directory gets '/', a file with the ending .py or .pyw, in letters of any case, ':'. -/
def FileAt (ret : List V) (fn : T) (w : World) (s : S) (r : R (List V)) : Prop := On (w.ask "os.path.isdir" [.str fn] s) r fun d s =>
  (d.truth = true → r = (.ok (ret ++ [.str (fn ++ cs "/")]), s)) ∧ (¬d.truth = true → On (w.ask "os.path.isfile" [.str fn] s) r fun f s =>
    (f.truth = true → (((ends (cs ".py") (fn.map low) || ends (cs ".pyw") (fn.map low)) = true) → r = (.ok (ret ++ [.str (fn ++ cs ":")]), s)) ∧ (¬(ends (cs ".py") (fn.map low) || ends (cs ".pyw") (fn.map low)) = true → r = (.ok ret, s))) ∧
    (¬f.truth = true → r = (.ok ret, s)))
theorem file_iff {ret fn w s r} : FileAt ret fn w s r ↔ r = fileTurn ret fn w s := by
  unfold fileTurn; simp only [bind_run, ite_run, ask_run, pure_run]
  exact on_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => if_iff (if_iff Iff.rfl Iff.rfl) Iff.rfl)
/-- `_complete_location`: nothing behind a ':' or ','; else the expressions, none when they raise an Exception, and the files whose names begin with the text. -/
def LocationAt (t : V) (line : T) (b e : V) (w : World) (s : S) (y : R V) : Prop := ((ends (cs ":") (Bd.strip line) || ends (cs ",") (Bd.strip line)) = true → y = (.ok (V.list []), s)) ∧ (¬(ends (cs ":") (Bd.strip line) || ends (cs ",") (Bd.strip line)) = true →
  Step (fun x : R V => Or (w.ask "self._complete_expression" [t, .str line, b, e] s) ["Exception"] x (fun _ s => x = (.ok .nil, s)) fun v s => x = (.ok v, s)) y fun ret s =>
  On (w.ask "glob.escape" [t] s) y fun g s => IsText g s y fun g => On (w.ask "glob.glob" [.str (g ++ cs "*")] s) y fun f s => IsTexts f s y fun f => IsList ret s y fun ret =>
  Step (Each FileAt w f ret s) y fun ret s => y = (.ok (V.list ret), s))
theorem location_iff {t l b e w s y} : LocationAt t l b e w s y ↔ y = completeLocation t l b e w s := by
  unfold completeLocation; simp only [bind_run, ite_run, ask_run, pure_run, try_run]
  exact if_iff Iff.rfl (step_iff (fun _ => or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => on_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => isTexts_iff fun _ => isList_iff fun _ => step_iff (fun _ => each_iff (P := FileAt) (f := fileTurn) (fun _ _ _ _ _ => file_iff) w _ _ _ _) fun _ _ => Iff.rfl)
/-- `_complete_bpnumber`: l has at place i the breakpoint i; the numbers in their order whose digits begin with the text -/
def NumberAt (t : T) (s : S) (y : R V) : Prop := Get s "Breakpoint.bpbynumber" "Pdb" y fun l => IsList l s y fun l =>
  ∃ out : List Nat, y = (.ok (V.list (out.map fun i => .str (cs (toString i)))), s) ∧ out.Pairwise (· < ·) ∧ ∀ i, i ∈ out ↔ (∃ v, l[i]? = some v ∧ v ≠ .none) ∧ starts t (cs (toString i)) = true
theorem sorted_one : ∀ {a b : List Nat}, a.Pairwise (· < ·) → b.Pairwise (· < ·) → (∀ i, i ∈ a ↔ i ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => absurd ((h y).2 (by simp)) (by simp)
  | x :: a, [], _, _, h => absurd ((h x).1 (by simp)) (by simp)
  | x :: a, y :: b, ha, hb, h => by
    have ha := List.pairwise_cons.1 ha; have hb := List.pairwise_cons.1 hb
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 (by simp)) with q | q
      · exact q
      · rcases List.mem_cons.1 ((h y).2 (by simp)) with p | p
        · exact p.symm
        · have := ha.1 y p; have := hb.1 x q; omega
    subst e
    rw [sorted_one ha.2 hb.2 fun i => ⟨fun q => ?_, fun q => ?_⟩]
    · rcases List.mem_cons.1 ((h i).1 (by simp [q])) with p | p
      · have := ha.1 i q; omega
      · exact p
    · rcases List.mem_cons.1 ((h i).2 (by simp [q])) with p | p
      · have := hb.1 i q; omega
      · exact p
theorem number_iff {t w s y} : NumberAt t s y ↔ y = completeBpnumber t w s := by
  unfold completeBpnumber; simp only [bind_run, pure_run]
  refine get_iff fun l => isList_iff fun l => ?_
  let out := (l.zipIdx.filter fun x => x.1 != .none && starts t (cs (toString x.2))).map (·.2)
  have e : ((l.zipIdx.filter fun x => x.1 != .none && starts t (cs (toString x.2))).map fun x => V.str (cs (toString x.2))) = out.map fun i => .str (cs (toString i)) := by simp [out, Function.comp_def]
  have h1 : out.Pairwise (· < ·) := by
    have : (l.zipIdx.map (·.2)).Pairwise (· < ·) := by rw [List.zipIdx_map_snd]; exact List.pairwise_lt_range'
    exact this.sublist (List.Sublist.map _ List.filter_sublist)
  have h2 : ∀ i, i ∈ out ↔ (∃ v, l[i]? = some v ∧ v ≠ .none) ∧ starts t (cs (toString i)) = true := fun i => by
    simp only [out, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
    constructor
    · rintro ⟨⟨v, j⟩, ⟨a, b, c⟩, rfl⟩; exact ⟨⟨v, by simpa using List.mem_zipIdx_iff_getElem?.1 a, b⟩, c⟩
    · rintro ⟨⟨v, a, b⟩, c⟩; exact ⟨(v, i), ⟨List.mem_zipIdx_iff_getElem?.2 (by simpa using a), b, c⟩, rfl⟩
  rw [e]
  constructor
  · rintro ⟨o, h, p, q⟩; rw [h, sorted_one p h1 fun i => (q i).trans (h2 i).symm]
  · intro h; exact ⟨out, h, h1, h2⟩
/-- The convenience variables, those of the globals, that begin with the text behind '$', with '$' -/
def ConvAt (t : T) (w : World) (s : S) (y : R V) : Prop := FrameAt "f_globals" w s y fun g s => IsNames g s y fun g => IsNames ((g.lookup (cs "__pdb_convenience_variables")).getD (.dict .nil)) s y fun c =>
  y = (.ok (V.list (((names c).filter fun n => starts (t.drop 1) n).map fun n => .str (cs "$" ++ n))), s)
theorem conv_iff {t w s y} : ConvAt t w s y ↔ y = convNames t w s := by
  unfold convNames; simp only [bind_run, pure_run]
  exact frame_iff fun _ _ => isNames_iff fun _ => isNames_iff fun _ => Iff.rfl
def ItemAt (l : Names) (n : T) (s : S) (x : R V) (K : V → Prop) : Prop := (l.lookup n = none → x = (.error (noKey n), s)) ∧ ∀ v, l.lookup n = some v → K v
theorem itemAt_iff {l : Names} {n} {s : S} {x : R V} {K} {k : V → S → R V} {w} (h : ∀ v, K v ↔ x = k v s) : ItemAt l n s x K ↔ x = Then (item1 l n w s) k := by
  unfold ItemAt item1
  cases l.lookup n with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some v => exact ⟨fun l => (h v).1 (l.2 v rfl), fun l => ⟨fun q => (by cases q), fun _ q => (by cases q; exact (h v).2 l)⟩⟩
/-- The object that the first part names: with '$' a convenience variable, else a name of the frame; a KeyError without it -/
def HeadAt (ns : Names) (head : T) (w : World) (s : S) (x : R V) : Prop := (starts (cs "$") head = true → FrameAt "f_globals" w s x fun g s => IsNames g s x fun g => ItemAt g (cs "__pdb_convenience_variables") s x fun c => IsNames c s x fun c =>
    ItemAt c (head.drop 1) s x fun v => x = (.ok v, s)) ∧ (¬starts (cs "$") head = true → ItemAt ns head s x fun v => x = (.ok v, s))
theorem then_self {α : Type} (r : R α) : Then r (fun v s => (.ok v, s)) = r := by rcases r with ⟨_ | _, _⟩ <;> rfl
theorem head_iff {ns h w s x} : HeadAt ns h w s x ↔ x = headOf ns h w s := by
  unfold headOf; simp only [ite_run, bind_run]
  refine if_iff (frame_iff fun _ _ => isNames_iff fun _ => itemAt_iff fun _ => isNames_iff fun _ => ?_) ?_
  · exact (itemAt_iff (w := w) fun _ => Iff.rfl).trans (by rw [then_self])
  · exact (itemAt_iff (w := w) fun _ => Iff.rfl).trans (by rw [then_self])
/-- `_complete_expression`: nothing without a frame. A text with a dot is a chain of parts p, ps without dots, a dot, and a last part without a dot: p names an object, each of ps an attribute of it, none for a KeyError or an AttributeError; then come, in the order of dir, the names of dir that begin with the last part, each behind the chain and a dot. Else the convenience variables for '$', and the names of the globals and then the locals that begin with the text. -/
def ExprAt (t : T) (w : World) (s : S) (y : R V) : Prop := Get s "self.curframe" "Pdb" y fun f => (f.truth = false → y = (.ok (V.list []), s)) ∧ (¬f.truth = false →
  FrameAt "f_globals" w s y fun g s => IsNames g s y fun g => FrameAt "f_locals" w s y fun l s => IsNames l s y fun l =>
  (t.contains 46 = true → ∀ p ps last chain, (∀ q ∈ p :: ps, 46 ∉ q) → 46 ∉ last → chain = glueC 46 (p :: ps) → t = chain ++ cs "." ++ last →
    ∀ x : R V, Step (HeadAt (merged g l) p w s) x (fun o s => Each (fun o part w s r => r = w.ask "getattr" [o, .str part] s) w ps o s x) →
    Or x ["KeyError", "AttributeError"] y (fun _ s => y = (.ok (V.list []), s)) fun o s => On (w.ask "dir" [o] s) y fun d s => IsTexts d s y fun d =>
      y = (.ok (V.list ((d.filter fun n => last.isPrefixOf n).map fun n => .str (chain ++ cs "." ++ n))), s)) ∧
  (¬t.contains 46 = true → (starts (cs "$") t = true → ConvAt t w s y) ∧ (¬starts (cs "$") t = true → y = (.ok (V.list (((names (merged g l)).filter fun n => starts t n).map .str)), s))))
theorem glueC_snoc (c : Nat) (last : T) : ∀ (p : T) ps, glueC c (p :: ps ++ [last]) = glueC c (p :: ps) ++ c :: last
  | p, [] => rfl
  | p, q :: ps => by
    have := glueC_snoc c last q ps
    simp only [List.cons_append] at this ⊢
    simp only [glueC, List.append_assoc, List.cons_append]; rw [← this]
theorem inter_glue : ∀ l : List T, List.intercalate [46] l = glueC 46 l
  | [] => rfl
  | [a] => by simp [List.intercalate, glueC]
  | a :: b :: r => by
    have := inter_glue (b :: r)
    simp only [List.intercalate, List.intersperse, List.flatten_cons, glueC, List.singleton_append] at this ⊢; rw [this]
theorem starts_prefix (p t : T) : starts p t = p.isPrefixOf t := by
  rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]; unfold starts; rw [beq_iff_eq]; exact eq_comm
theorem last_snoc {α : Type} (a : α) : ∀ (l : List α) d, (l ++ [a]).getLastD d = a
  | [], _ => rfl
  | _ :: l, _ => by rw [List.cons_append, List.getLastD_cons]; exact last_snoc a l _
/-- A text with a dot has such parts, and the mirror finds them. -/
theorem chain_split {t p : T} {ps last} (h1 : ∀ q ∈ p :: ps, 46 ∉ q) (h2 : 46 ∉ last) (h3 : t = glueC 46 (p :: ps) ++ cs "." ++ last) : splitC 46 t = p :: ps ++ [last] :=
  splitC_iff.2 ⟨by simp, by rw [glueC_snoc, h3, List.append_assoc]; rfl, fun q hq => by rcases List.mem_append.1 hq with q | q; exact h1 _ q; rw [List.mem_singleton.1 q]; exact h2⟩
theorem chain_is {t : T} (h : t.contains 46 = true) : ∃ p ps last, (∀ q ∈ p :: ps, 46 ∉ q) ∧ 46 ∉ last ∧ t = glueC 46 (p :: ps) ++ cs "." ++ last := by
  obtain ⟨a, b, c⟩ := splitC_iff.1 (rfl : splitC 46 t = splitC 46 t)
  rcases List.eq_nil_or_concat (splitC 46 t) with e | ⟨i, last, e⟩
  · exact absurd e a
  · rw [List.concat_eq_append] at e; rw [e] at b c
    have hl : 46 ∉ last := c last (by simp)
    cases i with
    | nil => exfalso; simp only [List.nil_append, glueC] at b; rw [b] at hl; exact hl (by simpa using h)
    | cons p ps => exact ⟨p, ps, last, fun q hq => c q (List.mem_append_left _ hq), hl, by rw [← b, glueC_snoc, List.append_assoc]; rfl⟩
theorem expr_iff {t w s y} : ExprAt t w s y ↔ y = completeExpression t w s := by
  unfold completeExpression; simp only [bind_run, ite_run, pure_run]
  refine get_iff fun f => if_iff Iff.rfl (frame_iff fun _ _ => isNames_iff fun g => frame_iff fun _ s => isNames_iff fun l => if_iff2 (fun hd => ?_) fun _ => if_iff conv_iff Iff.rfl)
  obtain ⟨p, ps, last, h1, h2, h3⟩ := chain_is hd
  have es := chain_split h1 h2 h3
  have e : ∀ (m : M V) (k : Option V → S → R V), Then ((tryX (do return some (← m)) ["KeyError", "AttributeError"] fun _ => return none : M (Option V)) w s) k = Else (m w s) ["KeyError", "AttributeError"] (fun _ s => k none s) fun a s => k (some a) s := fun m k => by
    rw [try_run, bind_run]
    rcases m w s with ⟨e | a, s⟩
    · simp only [then_error, Else]; split <;> rfl
    · rfl
  have e1 := e (do forL (fun o part => call "getattr" [o, .str part]) (splitC 46 t).tail.dropLast (← headOf (merged g l) ((splitC 46 t).headD [])))
  have hx : ∀ x : R V, Step (HeadAt (merged g l) ((splitC 46 t).headD []) w s) x (fun o s => Each (fun o part w s r => r = w.ask "getattr" [o, .str part] s) w (splitC 46 t).tail.dropLast o s x) ↔
      x = (do forL (fun o part => call "getattr" [o, .str part]) (splitC 46 t).tail.dropLast (← headOf (merged g l) ((splitC 46 t).headD [])) : M V) w s := fun x => by
    rw [bind_run]; exact step_iff (fun _ => head_iff) fun _ _ => each_iff (fun _ _ _ _ _ => Iff.rfl) w _ _ _ _
  have he : (do return some (← forL (fun o part => call "getattr" [o, .str part]) (splitC 46 t).tail.dropLast (← headOf (merged g l) ((splitC 46 t).headD []))) : M (Option V)) =
      (do return some (← (do forL (fun o part => call "getattr" [o, .str part]) (splitC 46 t).tail.dropLast (← headOf (merged g l) ((splitC 46 t).headD [])) : M V))) := by
    funext w s; simp only [bind_run, then_then]
  rw [he, e1]
  have k : ∀ x : R V, Or x ["KeyError", "AttributeError"] y (fun _ s => y = (.ok (V.list []), s)) (fun o s => On (w.ask "dir" [o] s) y fun d s => IsTexts d s y fun d =>
      y = (.ok (V.list ((d.filter fun n => starts ((splitC 46 t).getLastD []) n).map fun n => .str (List.intercalate (cs ".") (splitC 46 t).dropLast ++ cs "." ++ n))), s)) ↔ _ := fun x =>
    or_iff (fun _ _ => Iff.rfl) fun _ _ => on_iff fun _ _ => isTexts_iff (w := w) fun _ => Iff.rfl
  have d1 : (p :: ps ++ [last]).headD [] = p := rfl
  have d2 : (p :: ps ++ [last]).tail.dropLast = ps := by show (ps ++ [last]).dropLast = ps; exact List.dropLast_concat
  have d3 : (p :: ps ++ [last]).getLastD [] = last := last_snoc last _ []
  have d4 : (p :: ps ++ [last]).dropLast = p :: ps := List.dropLast_concat
  have d5 : cs "." = [46] := rfl
  have d6 : starts last = fun n => last.isPrefixOf n := funext fun n => starts_prefix last n
  rw [es, d1, d2] at hx
  simp only [es, d3, d4, d5, inter_glue, starts_prefix] at k
  constructor
  · intro h
    have := h p ps last _ h1 h2 rfl h3 _ ((hx _).2 rfl)
    simp only [es, d1, d2, d3, d4, inter_glue, d6]
    exact (k _).1 this
  · intro h p' ps' last' chain a b c d x q
    subst c
    have e' := (chain_split a b d).symm.trans es
    obtain ⟨e1, e2⟩ := List.append_inj' e' rfl
    cases e1; cases e2
    rw [(hx x).1 q]
    simp only [es, d1, d2, d3, d4, inter_glue, d6] at h
    exact (k _).2 h
/-- `_complete_indentation`: nothing without readline; else one text of 1 to 4 blanks, up to the next place that is a multiple of 4 -/
def FillAt (w : World) (s : S) (y : R V) : Prop := Or (w.ask "import readline" [] s) ["ImportError"] y (fun _ s => y = (.ok (V.list []), s)) fun _ s => On (w.ask "readline.get_begidx" [] s) y fun i s => IsNumber i s y fun i =>
  ∃ n : Nat, 1 ≤ n ∧ n ≤ 4 ∧ (i + n) % 4 = 0 ∧ y = (.ok (V.list [.str (List.replicate n 32)]), s)
theorem fill_iff {w s y} : FillAt w s y ↔ y = completeIndentation w s := by
  unfold completeIndentation; rw [bind_run, readline_then]
  simp only [ite_run, bind_run, ask_run, pure_run, if_true, Bool.true_eq_false, if_false]
  refine or_iff (fun _ _ => Iff.rfl) fun _ _ => on_iff fun _ _ => isNumber_iff fun i => ⟨?_, fun h => ⟨(4 - i % 4).toNat, by omega, by omega, by omega, h⟩⟩
  rintro ⟨n, a, b, c, h⟩
  rw [h, show (4 - i % 4).toNat = n by omega]
/-- `complete_multiline_names`: blanks alone are filled up, for another text completedefault is asked, with all arguments. -/
def MultiNamesAt (t : T) (line b e : V) (w : World) (s : S) (y : R V) : Prop := (Bd.strip t = [] → y = w.ask "self._complete_indentation" [.str t, line, b, e] s) ∧ (¬Bd.strip t = [] → y = w.ask "self.completedefault" [.str t, line, b, e] s)
theorem multiNames_iff {t l b e w s y} : MultiNamesAt t l b e w s y ↔ y = completeMultiline t l b e w s := by
  unfold completeMultiline; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- One more match, asked for with the number of those that are there; None is the end. -/
def MatchTurn (c : V) (t : T) (found : List V) (w : World) (s : S) (r : R (List V ⊕ V)) : Prop := On (w.ask "complete" [c, .str t, .int found.length] s) r fun v s =>
  (v = .none → r = (.ok (.inr (V.list found)), s)) ∧ (¬v = .none → r = (.ok (.inl (found ++ [v])), s))
theorem matchTurn_iff {c t f w s r} : MatchTurn c t f w s r ↔ r = matchTurn c t f w s := by
  unfold matchTurn; simp only [bind_run, ask_run, ite_run, pure_run]; exact on_iff fun _ _ => if_iff Iff.rfl Iff.rfl
/-- `completedefault`: for '$' the convenience variables; else a completer of the class of rlcompleter, made with the globals and the locals, is asked until it gives None. -/
def DefaultsAt (t : T) (w : World) (s : S) (y : R V) : Prop := (starts (cs "$") t = true → ConvAt t w s y) ∧ (¬starts (cs "$") t = true →
  On (w.ask "rlcompleter" [] s) y fun c s => FrameAt "f_globals" w s y fun g s => FrameAt "f_locals" w s y fun l s => On (w.ask "|" [g, l] s) y fun ns s => On (w.ask "Completer" [c, ns] s) y fun c s =>
  ∃ z r, Turns (MatchTurn c t) w [] s z r ∧ y = r)
def DefaultsLaw (p : Nat → T → World → S → Option (R V)) : Prop := ∀ t w s, Fin (fun n => p n t w s) (DefaultsAt t w s)
theorem fin_frame {β : Type} {what w s} {f : Nat → V → S → Option (R β)} {K : R β → V → S → Prop} (h : ∀ v s, Fin (fun n => f n v s) (fun y => K y v s)) : Fin (fun n => ThenO (ofFrame what w s) (f n)) (fun y => FrameAt what w s y (K y)) := by
  unfold ofFrame; simp only [bind_run, thenO_then]
  refine thenO_get fun v => ?_
  simp only [ite_run, raise_run, ask_run]
  by_cases c : v = .none
  · simp only [if_pos c]; exact fin_const fun y => ⟨fun l => l.1 c, fun l => ⟨fun _ => l, fun q => absurd c q⟩⟩
  · simp only [if_neg c]; exact ⟨fun y l => (fin_then h).1 y (l.2 c), fun n y e => ⟨fun q => absurd q c, fun _ => (fin_then h).2 n y e⟩⟩
theorem defaults_proven : DefaultsLaw completeDefault := fun t w s => by
  unfold completeDefault completeStart
  simp only [bind_run, ask_run, thenO_then]
  refine fin_if (fin_const fun _ => conv_iff) (fin_then fun c s => fin_frame fun g s => fin_frame fun l s => fin_then fun ns s => fin_then fun c s => ?_)
  exact fin_loop (k := fun _ r => r) (K := fun y _ r => y = r) (fun _ _ _ _ => matchTurn_iff) fun _ _ _ => Iff.rfl
/-- H for an exception, whatever it is, and K for an answer -/
def Any {α : Type} (r : R α) (H : S → Prop) (K : α → S → Prop) : Prop := (∀ e s, r = (.error e, s) → H s) ∧ ∀ a s, r = (.ok a, s) → K a s
def anyR {α β : Type} (r : R α) (g : S → R β) (k : α → S → R β) : R β := match r with | (.ok a, s) => k a s | (.error _, s) => g s
theorem any_iff {α β : Type} {r : R α} {y : R β} {H K} {g : S → R β} {k : α → S → R β} (h1 : ∀ s, H s ↔ y = g s) (h : ∀ a s, K a s ↔ y = k a s) : Any r H K ↔ y = anyR r g k := by
  rcases r with ⟨e | a, s⟩
  · exact ⟨fun l => (h1 s).1 (l.1 e s rfl), fun l => ⟨fun _ _ q => (by cases q; exact (h1 s).2 l), fun _ _ q => by cases q⟩⟩
  · exact ⟨fun l => (h a s).1 (l.2 a s rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (h a s).2 l⟩⟩
def notSet : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'old_completer' where it is not associated with a value")
/-- `_enable_rlcompleter`: without readline the body as it is. Else a completer for the names is set while the body runs, and behind it, whatever happened, the one that was there; when this could not be asked for, or the new one not be made, there is an UnboundLocalError. -/
def EnableAt (ns : V) (body : M V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "import readline" [] s) ["ImportError"] y (fun _ s => y = body w s) fun _ s =>
  Any (w.ask "rlcompleter" [] s) (fun s => y = (.error notSet, s)) fun c s => Any (w.ask "Completer" [c, ns] s) (fun s => y = (.error notSet, s)) fun c s => Any (w.ask "readline.get_completer" [] s) (fun s => y = (.error notSet, s)) fun old s =>
  ∀ r s2, On (w.ask "bound complete" [c] s) (r, s2) (fun m s => On (w.ask "readline.set_completer" [m] s) (r, s2) fun _ s => (r, s2) = body w s) → On (w.ask "readline.set_completer" [old] s2) y fun _ s => y = (r, s)
theorem enable_iff {ns body w s y} : EnableAt ns body w s y ↔ y = enableCompleter ns body w s := by
  unfold enableCompleter; rw [bind_run, readline_then]
  simp only [ite_run, if_true, Bool.true_eq_false, if_false]
  refine or_iff (fun _ _ => Iff.rfl) fun _ s => ?_
  have e : ∀ (F : V × V → S → R V), (match bothCompleters ns w s with | (.error _, s) => (.error unboundOld, s) | (.ok x, s) => F x s) =
      anyR (w.ask "rlcompleter" [] s) (fun s => (.error notSet, s)) fun c s => anyR (w.ask "Completer" [c, ns] s) (fun s => (.error notSet, s)) fun c s => anyR (w.ask "readline.get_completer" [] s) (fun s => (.error notSet, s)) fun old s => F (c, old) s := fun F => by
    unfold bothCompleters; simp only [bind_run, ask_run]
    rcases w.ask "rlcompleter" [] s with ⟨_ | c, s⟩
    · rfl
    · simp only [then_ok, anyR]
      rcases w.ask "Completer" [c, ns] s with ⟨_ | c, s⟩
      · rfl
      · simp only [then_ok]
        rcases w.ask "readline.get_completer" [] s with ⟨_ | c, s⟩ <;> rfl
  have e := e fun x s => finally_ (do let _ ← call "readline.set_completer" [← call "bound complete" [x.1]]; body) (do let _ ← call "readline.set_completer" [x.2]; return ()) w s
  refine Iff.trans ?_ (Eq.congr_right_iff (e.symm.trans (by rcases bothCompleters ns w s with ⟨_ | ⟨_, _⟩, _⟩ <;> rfl)))
  refine any_iff (fun _ => Iff.rfl) fun c s => any_iff (fun _ => Iff.rfl) fun c s => any_iff (fun _ => Iff.rfl) fun old s => ?_
  have hx : ∀ x : R V, On (w.ask "bound complete" [c] s) x (fun m s => On (w.ask "readline.set_completer" [m] s) x fun _ s => x = body w s) ↔ x = (do let _ ← call "readline.set_completer" [← call "bound complete" [c]]; body : M V) w s := fun x => by
    simp only [bind_run, ask_run]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
  unfold finally_
  rcases hm : (do let _ ← call "readline.set_completer" [← call "bound complete" [c]]; body : M V) w s with ⟨r, s2⟩
  simp only [bind_run, ask_run, pure_run, then_then, then_ok]
  exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l r s2 ((hx _).2 hm.symm)), fun l r' s' q => by have := ((hx _).1 q).trans hm; cases this; exact (on_iff fun _ _ => Iff.rfl).2 l⟩
end PyLean.TextLibs.Pdb.Out
