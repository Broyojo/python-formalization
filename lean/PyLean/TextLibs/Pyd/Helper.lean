import PyLean.TextLibs.Pyd.RenderWrong

/-! Lib/pydoc.py: _introdoc and the Helper up to intro (:1791-1830, 1991-2080), with the laws. The other methods of self are calls, and so are its properties input and output. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def hp (n : String) : M V := getA (cs ("self." ++ n)) "Helper"
def HP {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Get s ("self." ++ n) "Helper" y K
theorem hp_iff {β : Type} {s : S} {n} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : HP s n y K ↔ y = Then (hp n w s) k := get_iff h
/-- `self.output.write(t)`: the method is there before the text is made. -/
def sayM (t : M V) : M V := do let o ← call "self.output"; let f ← readP o "write"; let t ← t; call "call" [f, t]
def say (t : T) : M V := sayM (return .str t)
/-- The method for the text, and then K of it -/
def Writes (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := On (w.ask "self.output" [] s) y fun o s => ReadP o "write" w s y K
/-- The text is written, and K holds of the state behind it. -/
def Says (t : T) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := Writes w s y fun f s => On (w.ask "call" [f, .str t] s) y fun _ s => K s
theorem writes_iff {w s} {y : R V} {K : V → S → Prop} {k : V → S → R V} (h : ∀ f s, K f s ↔ y = k f s) : Writes w s y K ↔ y = Then (w.ask "self.output" [] s) fun o s => Then (readP o "write" w s) k := on_iff fun _ _ => readP_iff h
theorem say_run {t w s} : say t w s = Then (w.ask "self.output" [] s) fun o s => Then (readP o "write" w s) fun f s => w.ask "call" [f, .str t] s := rfl
theorem then_assoc {α β γ : Type} {r : R α} {k : α → S → R β} {l : β → S → R γ} : Then (Then r k) l = Then r fun a s => Then (k a s) l := by rcases r with ⟨_ | _, _⟩ <;> rfl
theorem says_iff {t w s} {y : R V} {K : S → Prop} {k : S → R V} (h : ∀ s, K s ↔ y = k s) : Says t w s y K ↔ y = Then (say t w s) fun _ s => k s := by
  rw [say_run]; simp only [then_assoc]; exact writes_iff fun _ _ => on_iff fun _ s => h s

/-! ### _introdoc (:1791-1827) -/
def introHead (ver : T) : T := cs "Welcome to Python " ++ (ver ++ (cs "'s help utility! If this is your first time using\nPython, you should definitely check out the tutorial at\nhttps://docs.python.org/" ++ (ver ++
  cs "/tutorial/.\n\nEnter the name of any module, keyword, or topic to get help on writing\nPython programs and using Python modules.  To get a list of available\nmodules, keywords, symbols, or topics, enter \"modules\", \"keywords\",\n\"symbols\", or \"topics\".\n\n")))
def introKeys : T := cs "You can use the following keyboard shortcuts at the main interpreter prompt.\nF1: enter interactive help, F2: enter history browsing mode, F3: enter paste\nmode (press again to exit).\n\n"
def introTail : T := cs "Each module also comes with a one-line summary of what it does; to list\nthe modules whose name or summary contain a given string such as \"spam\",\nenter \"modules spam\".\n\nTo quit this help utility and return to the interpreter,\nenter \"q\", \"quit\" or \"exit\".\n"
/-- The first two of the numbers -/
def firstTwo (l : List V) : M (Int × Int) := match l with | .int a :: .int b :: _ => return (a, b) | _ => raise badShape
def FirstTwo (l : List V) (s : S) (y : R V) (K : Int → Int → Prop) : Prop := (∀ a b r, l = .int a :: .int b :: r → K a b) ∧ ((∀ a b r, l ≠ .int a :: .int b :: r) → y = (.error badShape, s))
theorem firstTwo_iff {l w s} {y : R V} {K} {k : Int × Int → S → R V} (h : ∀ a b, K a b ↔ y = k (a, b) s) : FirstTwo l s y K ↔ y = Then (firstTwo l w s) k := by
  by_cases q : ∃ a b r, l = .int a :: .int b :: r
  · obtain ⟨a, b, r, rfl⟩ := q
    exact ⟨fun p => (h a b).1 (p.1 a b r rfl), fun p => ⟨fun _ _ _ e => (by cases e; exact (h _ _).2 p), fun n => absurd rfl (n a b r)⟩⟩
  · have n : ∀ a b r, l ≠ .int a :: .int b :: r := fun a b r e => q ⟨a, b, r, e⟩
    have e : firstTwo l = raise badShape := by
      unfold firstTwo; split
      · exact absurd rfl (n _ _ _)
      · rfl
    rw [e]
    exact ⟨fun p => p.2 n, fun p => ⟨fun a b r e => absurd e (n a b r), fun _ => p⟩⟩
def introDoc : M V := do
  let (a, b) ← firstTwo (← listM (← modA "sys" "version_info"))
  let a ← numT a
  let b ← numT b
  let ver := a ++ (46 :: b)
  let basic ← call "os.environ.get" [st "PYTHON_BASIC_REPL"]
  if basic.truth = true then return .str (introHead ver ++ introTail) else return .str (introHead ver ++ (introKeys ++ introTail))
/-- The first two numbers of the version stand in the text at two places; the keys of the new prompt are named unless PYTHON_BASIC_REPL is set. -/
def IntroDocAt (w : World) (s : S) (y : R V) : Prop := OfMod s "sys" "version_info" y fun v => IsList v s y fun l => FirstTwo l s y fun a b => IsNumT a s y fun a => IsNumT b s y fun b =>
  On (w.ask "os.environ.get" [.str (cs "PYTHON_BASIC_REPL")] s) y fun basic s =>
    (basic.truth = true → y = (.ok (.str (introHead (a ++ (cs "." ++ b)) ++ introTail)), s)) ∧ (¬basic.truth = true → y = (.ok (.str (introHead (a ++ (cs "." ++ b)) ++ (introKeys ++ introTail))), s))
theorem introDoc_iff {w s y} : IntroDocAt w s y ↔ y = introDoc w s := by
  unfold introDoc; simp only [bind_run, ite_run, ask_run]
  exact ofMod_iff fun _ => isList_iff fun l => firstTwo_iff fun _ _ => isNumT_iff fun _ => isNumT_iff fun _ => on_iff fun _ _ => if_iff Iff.rfl Iff.rfl

/-! ### Helper: __init__, input, output, __repr__ (:1991-2009) -/
def helperInit (input output : V) : M V := do set "self._input" input; set "self._output" output; return .none
def helperInitA (input output : Option V) : M V := helperInit (dflt input .none) (dflt output .none)
def HelperInitAt (input output : V) (s : S) (y : R V) : Prop := y = (.ok .none, (s.put [(cs "self._input", input)]).put [(cs "self._output", output)])
theorem helperInit_iff {i o w s y} : HelperInitAt i o s y ↔ y = helperInit i o w s := Iff.rfl
/-- `self.n or sys.m` -/
def orSys (n m : String) : M V := do let v ← hp n; if v.truth = true then return v else modA "sys" m
def helperInput : M V := orSys "_input" "stdin"
def helperOutput : M V := orSys "_output" "stdout"
/-- What the object keeps; the stream of sys, as it is at this time, for a false one -/
def OrSys (n m : String) (s : S) (y : R V) : Prop := HP s n y fun v => (v.truth = true → y = (.ok v, s)) ∧ (¬v.truth = true → OfMod s "sys" m y fun v => y = (.ok v, s))
theorem mod_run {m a} {w : World} {s} : Then (modA m a w s) (fun v s => (.ok v, s)) = modA m a w s := then_pure _
theorem orSys_iff {n m w s y} : OrSys n m s y ↔ y = orSys n m w s := by
  unfold orSys; simp only [bind_run, ite_run]; exact hp_iff fun _ => if_iff Iff.rfl (by rw [← mod_run]; exact ofMod_iff fun _ => Iff.rfl)
def indexX (kind : String) : X := builtinX "IndexError" ["LookupError"] (cs kind ++ cs " index out of range")
def nth (l : List V) (i : Nat) (kind : String) : M V := match l[i]? with | some v => return v | none => raise (indexX kind)
def Nth (l : List V) (i : Nat) (kind : String) (s : S) (y : R V) (K : V → Prop) : Prop := (l.length ≤ i → y = (.error (builtinX "IndexError" ["LookupError"] (cs kind ++ cs " index out of range")), s)) ∧ ∀ v, l[i]? = some v → K v
theorem nth_iff {l i kind w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v, K v ↔ y = k v s) : Nth l i kind s y K ↔ y = Then (nth l i kind w s) k := by
  unfold Nth nth
  cases e : l[i]? with
  | none => exact ⟨fun h => h.1 (List.getElem?_eq_none_iff.1 e), fun h => ⟨fun _ => h, fun _ q => by cases q⟩⟩
  | some v => exact ⟨fun q => (h v).1 (q.2 v rfl), fun q => ⟨fun c => absurd (List.getElem?_eq_none_iff.2 c) (by rw [e]; simp), fun _ p => by cases p; exact (h v).2 q⟩⟩
def helperRepr : M V := do
  let frame ← nth (← listM (← call "inspect.stack")) 1 "list"
  let caller ← nth (← listM frame) 3 "tuple"
  if caller = st "?" then do let _ ← call "self()"; return st ""
  else
    let m ← readP (← hp "__class__") "__module__"
    let m ← strM m
    let q ← readP (← hp "__class__") "__qualname__"
    let q ← strM q
    return .str (60 :: (m ++ (46 :: (q ++ cs " instance>"))))
/-- For a caller whose name is ? the help itself, and then the empty text; else the module and the qualified name of the class -/
def HelperReprAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "inspect.stack" [] s) y fun l s => IsList l s y fun l => Nth l 1 "list" s y fun f => IsList f s y fun f => Nth f 3 "tuple" s y fun c =>
  (c = .str (cs "?") → On (w.ask "self()" [] s) y fun _ s => y = (.ok (.str []), s)) ∧
  (¬c = .str (cs "?") → HP s "__class__" y fun c => ReadP c "__module__" w s y fun m s => Str m w s y fun m s => HP s "__class__" y fun c => ReadP c "__qualname__" w s y fun q s => Str q w s y fun q s =>
    y = (.ok (.str (cs "<" ++ (m ++ (cs "." ++ (q ++ cs " instance>"))))), s))
theorem helperRepr_iff {w s y} : HelperReprAt w s y ↔ y = helperRepr w s := by
  unfold helperRepr; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => isList_iff fun _ => nth_iff fun _ => isList_iff fun _ => nth_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl)
    (hp_iff fun _ => readP_iff fun _ _ => str_iff fun _ _ => hp_iff fun _ => readP_iff fun _ _ => str_iff fun _ _ => Iff.rfl)

/-! ### __call__, getline, intro (:2010-2025, 2049-2056, 2079-2080) -/
/-- The object that stands for no request -/
def goV : V := .meth (cs "_GoInteractive")
def leaving : T := cs "\nYou are now leaving help and returning to the Python interpreter.\nIf you want to ask for help on a particular object directly from the\ninterpreter, you can type \"help(object)\".  Executing \"help('string')\"\nhas the same effect as typing a particular string at the help> prompt.\n"
def helperCall (request : V) : M V := do
  if request ≠ (← hp "_GoInteractive") then
    let _ ← tryX (call "self.help" [request]) ["ImportError"] fun e => say (e.text ++ [10])
    return .none
  else
    let _ ← call "self.intro"
    let _ ← call "self.interact"
    let _ ← say leaving
    return .none
def helperCallA (request : Option V) : M V := helperCall (dflt request goV)
/-- Help for a request, or the text of an ImportError of it; without a request, the welcome, the questions, and a text behind them -/
def HelperCallAt (request : V) (w : World) (s : S) (y : R V) : Prop := HP s "_GoInteractive" y fun go =>
  (request ≠ go → Or (w.ask "self.help" [request] s) ["ImportError"] y (fun e s => Says (e.text ++ cs "\n") w s y fun s => y = (.ok .none, s)) fun _ s => y = (.ok .none, s)) ∧
  (¬request ≠ go → On (w.ask "self.intro" [] s) y fun _ s => On (w.ask "self.interact" [] s) y fun _ s => Says leaving w s y fun s => y = (.ok .none, s))
theorem else_then {r : R V} {c} {g : X → S → R V} {k : V → S → R V} : Then (Else r c g fun a s => (.ok a, s)) k = Else r c (fun e s => Then (g e s) k) k := by
  rcases r with ⟨_ | _, _⟩
  · unfold Else; simp only; split <;> rfl
  · rfl
theorem helperCall_iff {r w s y} : HelperCallAt r w s y ↔ y = helperCall r w s := by
  unfold helperCall; simp only [bind_run, ite_run, ask_run, try_else, else_then]
  exact hp_iff fun _ => if_iff (or_iff (fun _ _ => says_iff fun _ => Iff.rfl) fun _ _ => Iff.rfl) (on_iff fun _ _ => on_iff fun _ _ => says_iff fun _ => Iff.rfl)
def getLine (prompt : V) : M V := do
  let i ← call "self.input"
  if i = (← modA "sys" "stdin") then call "input" [prompt] else
  let _ ← sayM (return prompt)
  let _ ← call "call" [← readP (← call "self.output") "flush"]
  call "call" [← readP (← call "self.input") "readline"]
/-- For sys.stdin the function input; else the prompt is written and flushed, and a line is read. -/
def GetLineAt (prompt : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.input" [] s) y fun i s => OfMod s "sys" "stdin" y fun j =>
  (i = j → y = w.ask "input" [prompt] s) ∧ (¬i = j → Writes w s y fun f s => On (w.ask "call" [f, prompt] s) y fun _ s => On (w.ask "self.output" [] s) y fun o s => ReadP o "flush" w s y fun f s => On (w.ask "call" [f] s) y fun _ s =>
    On (w.ask "self.input" [] s) y fun i s => ReadP i "readline" w s y fun f s => y = w.ask "call" [f] s)
theorem getLine_iff {p w s y} : GetLineAt p w s y ↔ y = getLine p w s := by
  unfold getLine sayM; simp only [bind_run, ite_run, ask_run, then_assoc, pure_run, then_ok]
  exact on_iff fun _ _ => ofMod_iff fun _ => if_iff Iff.rfl (writes_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => Iff.rfl)
def helperIntro : M V := do let _ ← sayM (call "_introdoc"); return .none
def HelperIntroAt (w : World) (s : S) (y : R V) : Prop := Writes w s y fun f s => On (w.ask "_introdoc" [] s) y fun t s => On (w.ask "call" [f, t] s) y fun _ s => y = (.ok .none, s)
theorem helperIntro_iff {w s y} : HelperIntroAt w s y ↔ y = helperIntro w s := by
  unfold helperIntro sayM; simp only [bind_run, ask_run, then_assoc]; exact writes_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### interact (:2027-2047) -/
/-- What stands in quotes, when the same quote is at both ends and nowhere between -/
def unquoted (t : T) : T := match t with
  | q :: r => match r.getLast? with
    | some e => let m := r.dropLast; if m ≠ [] ∧ q = e ∧ (q = 39 ∨ q = 34) ∧ ¬q ∈ m then m else t
    | none => t
  | [] => t
def Unquoted (t u : T) : Prop := (∀ q m, t = q :: (m ++ [q]) → m ≠ [] → q = 39 ∨ q = 34 → ¬q ∈ m → u = m) ∧ ((¬∃ q m, t = q :: (m ++ [q]) ∧ m ≠ [] ∧ (q = 39 ∨ q = 34) ∧ ¬q ∈ m) → u = t)
theorem unquoted_iff {t u} : Unquoted t u ↔ u = unquoted t := by
  by_cases h : ∃ q m, t = q :: (m ++ [q]) ∧ m ≠ [] ∧ (q = 39 ∨ q = 34) ∧ ¬q ∈ m
  · obtain ⟨q, m, rfl, h1, h2, h3⟩ := h
    have e : unquoted (q :: (m ++ [q])) = m := by unfold unquoted; simp [h1, h2, h3]
    rw [e]
    exact ⟨fun k => k.1 q m rfl h1 h2 h3, fun k => ⟨fun a b c _ _ _ => by
      injection c with _ c; rw [k]; exact (List.append_inj' c rfl).1, fun n => absurd ⟨q, m, rfl, h1, h2, h3⟩ n⟩⟩
  · have e : unquoted t = t := by
      unfold unquoted
      split
      · rename_i q r
        split
        · rename_i e he
          simp only
          rw [if_neg]
          rintro ⟨h1, rfl, h2, h3⟩
          refine h ⟨q, r.dropLast, ?_, h1, h2, h3⟩
          obtain ⟨m, rfl⟩ := List.getLast?_eq_some_iff.1 he
          simp
        · rfl
      · rfl
    rw [e]
    exact ⟨fun k => k.2 h, fun k => ⟨fun q m a b c d => absurd ⟨q, m, a, b, c, d⟩ h, fun _ => k⟩⟩
/-- `t.lower() in ('q', 'quit', 'exit')` -/
def quits (t : T) : Bool := match UnicodeObj.unicodeLower t with | .ok l => decide (l ∈ [cs "q", cs "quit", cs "exit"]) | _ => false
def Quits (t : T) : Prop := ∃ l, UnicodeObj.unicodeLower t = .ok l ∧ (l = cs "q" ∨ l = cs "quit" ∨ l = cs "exit")
theorem quits_iff {t} : Quits t ↔ quits t = true := by
  unfold Quits quits; cases UnicodeObj.unicodeLower t <;> simp
/-- One question; true when another one follows -/
def interactTurn : M Bool := do
  let r ← tryX (do return some (← call "self.getline" [st "help> "])) ["KeyboardInterrupt", "EOFError"] fun _ => return none
  match r with
  | none => return false
  | some r =>
    let t := Bd.strip (← asText r "strip")
    if t = [] then return true else
    let t := unquoted t
    if quits t = true then return false else
    let _ ← if t = cs "help" then call "self.intro" else call "self.help" [.str t]
    return true
def interactLoop : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do if (← interactTurn) = true then interactLoop n else return .none
def interact (n : Nat) : M V := do let _ ← say (cs "\n"); interactLoop n
/-- The questions go on until the end of the input, a KeyboardInterrupt at the prompt, or a request to quit; the words quit and help count also when they stand in quotes. An exception of an answer ends it, a KeyboardInterrupt too. y is what comes at the end. -/
inductive Asking (w : World) (y : R V) : S → Prop
  | stop {s e s'} : w.ask "self.getline" [.str (cs "help> ")] s = (.error e, s') → e.is "KeyboardInterrupt" = true ∨ e.is "EOFError" = true → y = (.ok .none, s') → Asking w y s
  | error {s e s'} : w.ask "self.getline" [.str (cs "help> ")] s = (.error e, s') → ¬(e.is "KeyboardInterrupt" = true ∨ e.is "EOFError" = true) → y = (.error e, s') → Asking w y s
  | wrong {s r s' e} : w.ask "self.getline" [.str (cs "help> ")] s = (.ok r, s') → (∀ t, r ≠ .str t) → (plain r = true → e = noAttrOf r "strip") → (¬plain r = true → e = badShape) → y = (.error e, s') → Asking w y s
  | empty {s t s'} : w.ask "self.getline" [.str (cs "help> ")] s = (.ok (.str t), s') → Inner t [] → Asking w y s' → Asking w y s
  | quit {s t s' u v} : w.ask "self.getline" [.str (cs "help> ")] s = (.ok (.str t), s') → Inner t u → u ≠ [] → Unquoted u v → Quits v → y = (.ok .none, s') → Asking w y s
  | failed {s t s' u v e s''} : w.ask "self.getline" [.str (cs "help> ")] s = (.ok (.str t), s') → Inner t u → u ≠ [] → Unquoted u v → ¬Quits v →
      (v = cs "help" → w.ask "self.intro" [] s' = (.error e, s'')) → (v ≠ cs "help" → w.ask "self.help" [.str v] s' = (.error e, s'')) → y = (.error e, s'') → Asking w y s
  | next {s t s' u v x s''} : w.ask "self.getline" [.str (cs "help> ")] s = (.ok (.str t), s') → Inner t u → u ≠ [] → Unquoted u v → ¬Quits v →
      (v = cs "help" → w.ask "self.intro" [] s' = (.ok x, s'')) → (v ≠ cs "help" → w.ask "self.help" [.str v] s' = (.ok x, s'')) → Asking w y s'' → Asking w y s
def InteractAt (w : World) (s : S) (y : R V) : Prop := Says (cs "\n") w s y fun s => Asking w y s
/-- When the questions have an end, enough turns reach it; and what a number of turns has reached is the end. -/
def InteractLaw (p : Nat → M V) : Prop := (∀ w s y, InteractAt w s y → ∃ n, ∀ m, n ≤ m → p m w s = y) ∧ ∀ n w s, (p n w s).1 ≠ .error fuelX → InteractAt w s (p n w s)
theorem turn_run {w s} : interactTurn w s = match w.ask "self.getline" [.str (cs "help> ")] s with
    | (.error e, s') => if e.is "KeyboardInterrupt" = true ∨ e.is "EOFError" = true then (.ok false, s') else (.error e, s')
    | (.ok r, s') => match r with
      | .str t => if Bd.strip t = [] then (.ok true, s') else if quits (unquoted (Bd.strip t)) = true then (.ok false, s') else
        Then (if unquoted (Bd.strip t) = cs "help" then w.ask "self.intro" [] s' else w.ask "self.help" [.str (unquoted (Bd.strip t))] s') fun _ s => (.ok true, s)
      | r => (.error (if plain r = true then noAttrOf r "strip" else badShape), s') := by
  unfold interactTurn; simp only [bind_run]
  have a : (tryX (do return some (← call "self.getline" [st "help> "])) ["KeyboardInterrupt", "EOFError"] fun _ => return none : M (Option V)) w s =
      Else (w.ask "self.getline" [.str (cs "help> ")] s) ["KeyboardInterrupt", "EOFError"] (fun _ s => (.ok none, s)) fun v s => (.ok (some v), s) := by
    unfold tryX Else; rw [bind_run, ask_run]
    simp only [st]
    rcases w.ask "self.getline" [.str (cs "help> ")] s with ⟨_ | _, _⟩ <;> rfl
  rw [a]
  rcases w.ask "self.getline" [.str (cs "help> ")] s with ⟨e | r, s'⟩
  · unfold Else; simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
    split <;> rfl
  · unfold Else; simp only [Then, bind_run]
    cases r with
    | str t =>
      simp only [asText, pure_run, ite_run, bind_run, ask_run, Then]
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
    | _ => first | rfl | (unfold asText; simp only [ite_run]; split <;> rfl)
theorem loop_run {n w s} : interactLoop (n + 1) w s = Then (interactTurn w s) fun b s => if b = true then interactLoop n w s else (.ok .none, s) := by
  show (interactTurn >>= _) w s = _; rw [bind_run]; congr 1; funext b s; rw [ite_run]; rfl
theorem strip_nil {t} : Inner t [] ↔ Bd.strip t = [] := inner_iff.trans eq_comm
theorem asking_reach {w y s} (h : Asking w y s) : ∃ n, ∀ m, n ≤ m → interactLoop m w s = y := by
  have up : ∀ {s} {k : S → R V}, (∀ m, interactLoop (m + 1) w s = k s) → ∃ n, ∀ m, n ≤ m → interactLoop m w s = k s := fun h => ⟨1, fun m hm => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [Nat.add_comm]; exact h k⟩
  have step : ∀ {s s'}, interactTurn w s = (.ok true, s') → (∃ n, ∀ m, n ≤ m → interactLoop m w s' = y) → ∃ n, ∀ m, n ≤ m → interactLoop m w s = y := fun h ⟨n, k⟩ =>
    ⟨n + 1, fun m hm => by obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [show n + 1 + j = (n + j) + 1 by omega, loop_run, h]; exact k _ (by omega)⟩
  induction h with
  | stop h c e => exact up (k := fun _ => y) fun m => by rw [loop_run, turn_run, h]; simp only [if_pos c]; exact e.symm
  | error h c e => exact up (k := fun _ => y) fun m => by rw [loop_run, turn_run, h]; simp only [if_neg c]; exact e.symm
  | @wrong s r s' e h n p q z =>
      refine up (k := fun _ => y) fun m => ?_
      have : e = if plain r = true then noAttrOf r "strip" else badShape := by by_cases c : plain r = true <;> simp [c, p, q]
      rw [loop_run, turn_run, h, z, this]
      cases r with
      | str t => exact absurd rfl (n t)
      | _ => rfl
  | empty h i _ ih => exact step (by rw [turn_run, h]; simp only [if_pos (strip_nil.1 i)]) ih
  | quit h i n u q e =>
      refine up (k := fun _ => y) fun m => ?_
      cases inner_iff.1 i; cases unquoted_iff.1 u
      rw [loop_run, turn_run, h]; simp only [if_neg n, if_pos (quits_iff.1 q)]; exact e.symm
  | failed h i n u q a b e =>
      refine up (k := fun _ => y) fun m => ?_
      cases inner_iff.1 i; cases unquoted_iff.1 u
      rw [loop_run, turn_run, h]; simp only [if_neg n, if_neg fun c => q (quits_iff.2 c)]
      split
      · rename_i c; rw [a c]; exact e.symm
      · rename_i c; rw [b c]; exact e.symm
  | next h i n u q a b _ ih =>
      cases inner_iff.1 i; cases unquoted_iff.1 u
      refine step ?_ ih
      rw [turn_run, h]; simp only [if_neg n, if_neg fun c => q (quits_iff.2 c)]
      split
      · rename_i c; rw [a c]; rfl
      · rename_i c; rw [b c]; rfl
theorem loop_asking {w} : ∀ n s, (interactLoop n w s).1 ≠ .error fuelX → Asking w (interactLoop n w s) s
  | 0, _, h => absurd rfl h
  | n + 1, s, h => by
    rw [loop_run, turn_run] at h ⊢
    generalize g : w.ask "self.getline" [.str (cs "help> ")] s = r at h ⊢
    rcases r with ⟨e | r, s'⟩
    · simp only at h ⊢
      by_cases c : e.is "KeyboardInterrupt" = true ∨ e.is "EOFError" = true
      · rw [if_pos c]; exact .stop g c rfl
      · rw [if_neg c]; exact .error g c rfl
    · cases r with
      | str t =>
        simp only at h ⊢
        by_cases c1 : Bd.strip t = []
        · rw [if_pos c1] at h ⊢; exact .empty g (strip_nil.2 c1) (loop_asking n s' h)
        · rw [if_neg c1] at h ⊢
          have i : Inner t (Bd.strip t) := inner_iff.2 rfl
          have u : Unquoted (Bd.strip t) (unquoted (Bd.strip t)) := unquoted_iff.2 rfl
          by_cases c2 : quits (unquoted (Bd.strip t)) = true
          · rw [if_pos c2]; exact .quit g i c1 u (quits_iff.2 c2) rfl
          · rw [if_neg c2] at h ⊢
            have q : ¬Quits (unquoted (Bd.strip t)) := fun c => c2 (quits_iff.1 c)
            generalize g2 : (if unquoted (Bd.strip t) = cs "help" then w.ask "self.intro" [] s' else w.ask "self.help" [.str (unquoted (Bd.strip t))] s') = r2 at h ⊢
            have a : unquoted (Bd.strip t) = cs "help" → w.ask "self.intro" [] s' = r2 := fun c => by rw [← g2, if_pos c]
            have b : unquoted (Bd.strip t) ≠ cs "help" → w.ask "self.help" [.str (unquoted (Bd.strip t))] s' = r2 := fun c => by rw [← g2, if_neg c]
            rcases r2 with ⟨e | x, s2⟩
            · exact .failed g i c1 u q a b rfl
            · exact .next g i c1 u q a b (loop_asking n s2 h)
      | _ => exact .wrong g (fun _ q => by cases q) (fun c => by simp only [if_pos c]) (fun c => by simp only [if_neg c]) rfl
/-- Each condition on the state is, for one result, that of a function. -/
theorem cond_fun (y : R V) (K : S → Prop) : ∃ k : S → R V, ∀ s, K s ↔ y = k s := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : R V, y ≠ z := by
    rcases y with ⟨e | v, s⟩
    · exact ⟨(.ok .none, s), fun h => by cases h⟩
    · exact ⟨(.error fuelX, s), fun h => by cases h⟩
  exact ⟨fun s => if K s then y else z, fun s => by by_cases h : K s <;> simp [h, hz]⟩
theorem says_on {t w s} {y : R V} {K : S → Prop} : Says t w s y K ↔ On (say t w s) y fun _ s => K s := by
  obtain ⟨k, h⟩ := cond_fun y K
  exact (says_iff h).trans (on_iff fun _ s => h s).symm
theorem interact_proven : InteractLaw interact := by
  have run : ∀ {n w s}, interact n w s = Then (say (cs "\n") w s) fun _ s => interactLoop n w s := rfl
  constructor
  · intro w s y h
    have h := says_on.1 h
    generalize g : say (cs "\n") w s = r at h
    rcases r with ⟨e | v, s'⟩
    · exact ⟨0, fun m _ => by rw [run, g]; exact (h.1 _ _ rfl).symm⟩
    · obtain ⟨n, k⟩ := asking_reach (h.2 _ _ rfl)
      exact ⟨n, fun m hm => by rw [run, g]; exact k m hm⟩
  · intro n w s h
    refine says_on.2 ?_
    rw [run] at h ⊢
    generalize say (cs "\n") w s = r at h ⊢
    rcases r with ⟨e | v, s'⟩
    · exact ⟨fun _ _ q => (by cases q; rfl), fun _ _ q => by cases q⟩
    · exact ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact loop_asking n s' h⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
