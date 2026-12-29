import PyLean.TextLibs.Pdb.HelpLaw
import PyLean.TextLibs.Pdb.ExecWrong

/-! Wrong functions for the laws of help and completion, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def HelpLaw (p : T → M V) : Prop := ∀ a w s, HelpAt a w s (p a w s)
def HelpExecLaw (p : M V) : Prop := ∀ w s, HelpExecAt w s (p w s)
def HelpPdbLaw (p : M V) : Prop := ∀ w s, HelpPdbAt w s (p w s)
def ClassLaw (p : M V) : Prop := ∀ w s, ClassAt w s (p w s)
def NamesLaw (p : V → V → V → V → M V) : Prop := ∀ a b c d w s, NamesAt a b c d w s (p a b c d w s)
def LocationLaw (p : V → T → V → V → M V) : Prop := ∀ a b c d w s, LocationAt a b c d w s (p a b c d w s)
def NumberLaw (p : T → M V) : Prop := ∀ a w s, NumberAt a s (p a w s)
def ExprLaw (p : T → M V) : Prop := ∀ a w s, ExprAt a w s (p a w s)
def FillLaw (p : M V) : Prop := ∀ w s, FillAt w s (p w s)
def MultiNamesLaw (p : T → V → V → V → M V) : Prop := ∀ a b c d w s, MultiNamesAt a b c d w s (p a b c d w s)
def EnableLaw (p : V → M V → M V) : Prop := ∀ n b w s, EnableAt n b w s (p n b w s)

/-! ### help -/
def helpS (l : Names) (opt : Int := 0) : S := (have_ [("sys.flags.optimize", .int opt)]).put l
def attrX : A := .error (builtinX "AttributeError" [] [])
def topicS : S := helpS [(cs "self.help_x", .obj 1)]
def cmdS (opt : Int := 0) : S := helpS [(cs "self.do_x", .obj 1)] opt
def helpW (quote : T → T) (opt : Bool) (arg : T) : M V := do
  match ← helpTopic arg with
  | none => let _ ← call "self.error" [.str (cs "No help for " ++ quote arg)]; return .none
  | some (.inl v) => return v
  | some (.inr c) =>
    if opt = true ∧ (← number (← getS "sys.flags.optimize")) ≥ 2 then
      let _ ← call "self.error" [.str (cs "No help for " ++ quote arg ++ cs "; please do not run Python with -OO if you need command help")]
      return .none
    else
      let _ ← call "__doc__" [c]
      let _ ← call "self.message" [← call "self._help_message_from_doc" [← call "__doc__" [c]]]
      return .none
/-- An AttributeError within the topic goes on. -/
theorem help_wrong1 : ¬HelpLaw (fun a => do if (← attr (cs "self.help_" ++ a)).isSome = true then callT (cs "self.help_" ++ a) else doHelp a) := fun L => off [] (help_iff.1 (L (cs "x") (tell [attrX]) topicS)) (by decide +kernel)
/-- The name comes without quotes. -/
theorem help_wrong2 : ¬HelpLaw (helpW id true) := fun L => off [] (help_iff.1 (L (cs "x") (tell []) (helpS []))) (by decide +kernel)
/-- -OO is not looked at. -/
theorem help_wrong3 : ¬HelpLaw (helpW quoted false) := fun L => off [] (help_iff.1 (L (cs "x") (tell [.ok (st "d"), .ok (st "d")]) (cmdS 2))) (by decide +kernel)
/-- A command without a text gives a message too. -/
theorem help_wrong4 : ¬HelpLaw (helpW quoted true) := fun L => off [] (help_iff.1 (L (cs "x") (tell []) cmdS)) (by decide +kernel)
def hexS : S := have_ [("self.help_exec", .obj 1)]
/-- The blanks at the ends stay. -/
theorem helpExec_wrong1 : ¬HelpExecLaw (do let _ ← call "self.message" [← call "__doc__" [← getA (cs "self.help_exec")]]; return .none) := fun L => off [] (helpExec_iff.1 (L (tell [.ok (st " x ")]) hexS)) (by decide +kernel)
/-- Nothing is told when Python has taken the text away. -/
theorem helpExec_wrong2 : ¬HelpExecLaw (do let d ← call "__doc__" [← getA (cs "self.help_exec")]; if d = .none then return .none else helpExec) := fun L => off [] (helpExec_iff.1 (L (tell []) hexS)) (by decide +kernel)
/-- The answer of message is given. -/
theorem helpExec_wrong3 : ¬HelpExecLaw (do let t ← text (← call "__doc__" [← getA (cs "self.help_exec")]); call "self.message" [.str (Bd.strip t)]) := fun L => off [] (helpExec_iff.1 (L (tell [.ok (st "x"), o 2]) hexS)) (by decide +kernel)
theorem helpPdb_wrong1 : ¬HelpPdbLaw (call "help") := fun L => off [] (helpPdb_iff.1 (L (tell [o 2]) ab)) (by decide +kernel)
theorem helpPdb_wrong2 : ¬HelpPdbLaw (return .none) := fun L => off [] (helpPdb_iff.1 (L (tell []) ab)) (by decide +kernel)
theorem helpPdb_wrong3 : ¬HelpPdbLaw (tryX helpPdb ["Exception"] fun _ => return .none) := fun L => off [] (helpPdb_iff.1 (L (tell [.error RT]) ab)) (by decide +kernel)

/-! ### Completion -/
/-- The class is imported each time. -/
theorem class_wrong1 : ¬ClassLaw (fun w s => rlcompleterP w { s with attrs := fun n => if n = cs "self._rlcompleter" then none else s.attrs n }) := fun L => off [] (class_iff.1 (L (tell []) (have_ [("self._rlcompleter", .obj 1)]))) (by decide +kernel)
/-- The completer that was there is not set again. -/
theorem class_wrong2 : ¬ClassLaw (do setCompleter; getA (cs "self._rlcompleter")) := fun L => off [] (class_iff.1 (L (tell []) ab)) (by decide +kernel)
/-- An ImportError of readline goes on. -/
theorem class_wrong3 : ¬ClassLaw (do let _ ← call "import readline"; rlcompleterP) := fun L => off [] (class_iff.1 (L (tell [.error noImp]) ab)) (by decide +kernel)
def aliS : S := have_ [("self.aliases", dictV [(cs "xy", .none), (cs "z", .none)])]
/-- The aliases are left out. -/
theorem names_wrong1 : ¬NamesLaw (fun a b c d => do let l ← call "cmd.Cmd.completenames" [a, b, c, d]; if l.truth = true then return l else completenamesP a b c d) := fun L => off [] (names_iff.1 (L (st "x") .none .none .none (tell [.ok (V.list [st "x1"])]) aliS)) (by decide +kernel)
/-- All aliases come. -/
theorem names_wrong2 : ¬NamesLaw (fun a b c d => do let l ← listM (← call "cmd.Cmd.completenames" [a, b, c, d]); let n ← namesM (← getA (cs "self.aliases")); return V.list (l ++ n.map fun x => .str x.1)) :=
  fun L => off [] (names_iff.1 (L (st "x") .none .none .none (tell [.ok .nil]) aliS)) (by decide +kernel)
/-- Expressions are not looked for. -/
theorem names_wrong3 : ¬NamesLaw (fun a b c d => do let l ← call "cmd.Cmd.completenames" [a, b, c, d]; if l.truth = true then return l else call "self.completedefault" [a, b, c, d]) :=
  fun L => off [] (names_iff.1 (L (st "q") .none .none .none (tell [.ok .nil]) aliS)) (by decide +kernel)
def locW (caught : List String) (more : List (T)) (turn : List V → T → M (List V)) (t : V) (line : T) (b e : V) : M V := do
  if (more.any fun m => ends m (Bd.strip line)) = true then return .nil else
  let ret ← tryX (call "self._complete_expression" [t, .str line, b, e]) caught fun _ => return .nil
  let globs ← textsM (← call "glob.glob" [.str ((← text (← call "glob.escape" [t])) ++ cs "*")])
  return V.list (← forL turn globs (← listM ret))
/-- An Exception of the expressions goes on. -/
theorem location_wrong1 : ¬LocationLaw (locW [] [cs ":", cs ","] fileTurn) := fun L => off [] (location_iff.1 (L (st "x") (cs "b x") .none .none (tell [.error RT]) ab)) (by decide +kernel)
/-- A condition is completed. -/
theorem location_wrong2 : ¬LocationLaw (locW ["Exception"] [cs ":"] fileTurn) := fun L => off [] (location_iff.1 (L (st "x") (cs "b x,") .none .none (tell []) ab)) (by decide +kernel)
def oneFile (n : String) (dir : Bool) : World := tell [.ok .nil, .ok (st "a"), .ok (V.list [st n]), .ok (.bool dir), .ok (.bool true)]
/-- Only small letters: A.PY is left out. -/
theorem location_wrong3 : ¬LocationLaw (locW ["Exception"] [cs ":", cs ","] fun r f => do let r1 ← fileTurn r f; if f.map low = f then return r1 else return r) := fun L => off [] (location_iff.1 (L (st "a") (cs "b a") .none .none (oneFile "a.PY" false) ab)) (by decide +kernel)
/-- A directory gets ':'. -/
theorem location_wrong4 : ¬LocationLaw (locW ["Exception"] [cs ":", cs ","] fun r f => do if (← call "os.path.isdir" [.str f]).truth = true then return r ++ [.str (f ++ cs ":")] else return r) :=
  fun L => off [] (location_iff.1 (L (st "a") (cs "b a") .none .none (oneFile "a" true) ab)) (by decide +kernel)
def bpS : S := have_ [("Breakpoint.bpbynumber", V.list [.none, .obj 1, .none, .obj 3])]
def bpW (f : V × Nat → Bool) (g : Nat → Nat) : M V := do let l ← listM (← getA (cs "Breakpoint.bpbynumber")); return V.list ((l.zipIdx.filter f).map fun x => .str (cs (toString (g x.2))))
/-- The numbers of deleted breakpoints come too. -/
theorem number_wrong1 : ¬NumberLaw (fun t => bpW (fun x => starts t (cs (toString x.2))) id) := fun L => off [] ((number_iff (w := tell [])).1 (L [] (tell []) bpS)) (by decide +kernel)
/-- All numbers come. -/
theorem number_wrong2 : ¬NumberLaw (fun _ => bpW (fun x => x.1 != .none) id) := fun L => off [] ((number_iff (w := tell [])).1 (L (cs "3") (tell []) bpS)) (by decide +kernel)
/-- They are counted from 1. -/
theorem number_wrong3 : ¬NumberLaw (fun t => bpW (fun x => x.1 != .none && starts t (cs (toString x.2))) (· + 1)) := fun L => off [] ((number_iff (w := tell [])).1 (L [] (tell []) bpS)) (by decide +kernel)
def exprS : S := have_ [("self.curframe", .obj 1)]
def gl : List A := [.ok (dictV [(cs "x1", .obj 5)]), .ok (dictV [(cs "x2", .obj 6)])]
/-- The locals are left out. -/
theorem expr_wrong1 : ¬ExprLaw (fun t => do let g ← namesM (← ofFrame "f_globals"); let _ ← ofFrame "f_locals"; return V.list (((names g).filter (starts t)).map .str)) := fun L => off [] (expr_iff.1 (L (cs "x") (tell gl) exprS)) (by decide +kernel)
/-- A name that is not there is an error. -/
theorem expr_wrong2 : ¬ExprLaw (fun t => do let g ← namesM (← ofFrame "f_globals"); let l ← namesM (← ofFrame "f_locals"); let o ← headOf (merged g l) ((splitC 46 t).headD []); let _ ← call "dir" [o]; return .nil) :=
  fun L => off [] (expr_iff.1 (L (cs "y.a") (tell gl) exprS)) (by decide +kernel)
/-- The attributes come without what stands before them. -/
theorem expr_wrong3 : ¬ExprLaw (fun t => do let _ ← completeExpression t; return V.list [st "ab"]) := fun L => off [] (expr_iff.1 (L (cs "x1.a") (tell (gl ++ [.ok (V.list [st "ab", st "b"])])) exprS)) (by decide +kernel)
/-- Without a frame there is an error. -/
theorem expr_wrong4 : ¬ExprLaw (fun t => do let _ ← ofFrame "f_globals"; completeExpression t) := fun L => off [] (expr_iff.1 (L (cs "x") (tell []) (have_ [("self.curframe", .none)]))) (by decide +kernel)
/-- The names of dir come without a look at the last part. -/
theorem expr_wrong5 : ¬ExprLaw (fun t => do let v ← completeExpression t; if v = V.list [st "x1.ab"] then return V.list [st "x1.ab", st "x1.b"] else return v) := fun L => off [] (expr_iff.1 (L (cs "x1.a") (tell (gl ++ [.ok (V.list [st "ab", st "b"])])) exprS)) (by decide +kernel)
/-- The first part alone stands before a name. -/
theorem expr_wrong6 : ¬ExprLaw (fun t => do let v ← completeExpression t; if t = cs "x1.y.a" then return V.list [st "x1.ab"] else return v) := fun L => off [] (expr_iff.1 (L (cs "x1.y.a") (tell (gl ++ [o 7, .ok (V.list [st "ab", st "b"])])) exprS)) (by decide +kernel)
def fillW (f : Int → Nat) : M V := do let _ ← call "import readline"; let i ← number (← call "readline.get_begidx"); return V.list [.str (List.replicate (f i) 32)]
/-- There are always 4 blanks. -/
theorem fill_wrong1 : ¬FillLaw (fillW fun _ => 4) := fun L => off [] (fill_iff.1 (L (tell [ok, .ok (.int 5)]) ab)) (by decide +kernel)
/-- As many as are too many -/
theorem fill_wrong2 : ¬FillLaw (fillW fun i => (i % 4).toNat) := fun L => off [] (fill_iff.1 (L (tell [ok, .ok (.int 5)]) ab)) (by decide +kernel)
/-- An ImportError goes on. -/
theorem fill_wrong3 : ¬FillLaw (fillW fun i => (4 - i % 4).toNat) := fun L => off [] (fill_iff.1 (L (tell [.error noImp]) ab)) (by decide +kernel)
theorem multiNames_wrong1 : ¬MultiNamesLaw (fun a b c d => call "self.completedefault" [.str a, b, c, d]) := fun L => off [] (multiNames_iff.1 (L [] .none .none .none (tell []) ab)) (by decide +kernel)
/-- Only the empty text is filled up. -/
theorem multiNames_wrong2 : ¬MultiNamesLaw (fun a b c d => if a = [] then call "self._complete_indentation" [.str a, b, c, d] else call "self.completedefault" [.str a, b, c, d]) := fun L => off [] (multiNames_iff.1 (L (cs " ") .none .none .none (tell []) ab)) (by decide +kernel)
/-- The places are dropped. -/
theorem multiNames_wrong3 : ¬MultiNamesLaw (fun a b _ _ => completeMultiline a b .none .none) := fun L => off [] (multiNames_iff.1 (L (cs "x") .none (.int 1) .none (tell []) ab)) (by decide +kernel)
theorem defaults_wrong {p : Nat → T → World → S → Option (R V)} (t w s) (h1 : (p 9 t w s).isSome = true) (h2 : (completeDefault 9 t w s).isSome = true) (d : (p 9 t w s).map (look []) ≠ (completeDefault 9 t w s).map (look [])) : ¬DefaultsLaw p := fun L => by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1; obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h2
  exact d (by rw [ha, hb, fin_one (L t w s) ((L t w s).2 9 a ha) ((defaults_proven t w s).2 9 b hb)])
def two : List A := [ok, ok, ok, ok, ok, .ok (st "x1"), .ok (st "x2")]
/-- '$' is not looked at. -/
theorem defaults_wrong1 : ¬DefaultsLaw (fun n t w s => ThenO (completeStart w s) fun c s => (iter (matchTurn c t) n [] w s).map (·.2)) := defaults_wrong (cs "$x") (tell (gl ++ [ok])) exprS (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- Only the first match comes. -/
theorem defaults_wrong2 : ¬DefaultsLaw (fun _ t w s => some ((do let c ← completeStart; let v ← call "complete" [c, .str t, .int 0]; return V.list [v] : M V) w s)) := defaults_wrong (cs "x") (tell two) exprS (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The None at the end comes too. -/
theorem defaults_wrong3 : ¬DefaultsLaw (fun n t w s => (completeDefault n t w s).map fun r => match r with | (.ok v, s) => (.ok (V.list ((v.members.getD []) ++ [.none])), s) | r => r) := defaults_wrong (cs "x") (tell two) exprS (by decide +kernel) (by decide +kernel) (by decide +kernel)
def enW (ns : V) (body : M V) : M V := do
  let _ ← call "import readline"; let c ← call "Completer" [← call "rlcompleter", ns]; let old ← call "readline.get_completer"
  let _ ← call "readline.set_completer" [← call "bound complete" [c]]; let v ← body; let _ ← call "readline.set_completer" [old]; return v
/-- There is no finally clause. -/
theorem enable_wrong1 : ¬EnableLaw enW := fun L => off [] (enable_iff.1 (L .none (call "body") (tell [ok, ok, ok, ok, ok, ok, .error RT]) ab)) (by decide +kernel)
/-- What the making of the completer raises comes out. -/
theorem enable_wrong2 : ¬EnableLaw (fun ns b => do let _ ← call "import readline"; let _ ← call "rlcompleter"; enableCompleter ns b) := fun L => off [] (enable_iff.1 (L .none (call "body") (tell [ok, .error RT]) ab)) (by decide +kernel)
/-- An ImportError goes on. -/
theorem enable_wrong3 : ¬EnableLaw (fun ns b => do let _ ← call "import readline"; enableCompleter ns b) := fun L => off [] (enable_iff.1 (L .none (call "body") (tell [.error noImp]) ab)) (by decide +kernel)

/-! ### The statements of the entries -/
def HelpHere : Prop := HelpLaw doHelp ∧ HelpExecLaw helpExec ∧ HelpPdbLaw helpPdb
theorem helpHere : HelpHere := ⟨fun _ _ _ => help_iff.2 rfl, fun _ _ => helpExec_iff.2 rfl, fun _ _ => helpPdb_iff.2 rfl⟩
def CompleteHere : Prop := ClassLaw rlcompleterP ∧ NamesLaw completenamesP ∧ LocationLaw completeLocation ∧ NumberLaw completeBpnumber ∧ ExprLaw completeExpression ∧ FillLaw completeIndentation ∧ MultiNamesLaw completeMultiline ∧
  DefaultsLaw completeDefault ∧ EnableLaw enableCompleter ∧ MergeLaw merged
theorem completeHere : CompleteHere := ⟨fun _ _ => class_iff.2 rfl, fun _ _ _ _ _ _ => names_iff.2 rfl, fun _ _ _ _ _ _ => location_iff.2 rfl, fun _ _ _ => number_iff.2 rfl, fun _ _ _ => expr_iff.2 rfl, fun _ _ => fill_iff.2 rfl,
  fun _ _ _ _ _ _ => multiNames_iff.2 rfl, defaults_proven, fun _ _ _ _ => enable_iff.2 rfl, merge_proven⟩
end PyLean.TextLibs.Pdb.Out
