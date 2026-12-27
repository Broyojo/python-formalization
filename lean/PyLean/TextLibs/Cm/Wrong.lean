import PyLean.TextLibs.Cm.Spec

/-! Functions that the statements about Lib/cmd.py refute. -/

namespace PyLean.TextLibs.Cm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))

/-- The steps so far, with what they get -/
abbrev L := List (String × T)
/-- A step that writes to the log; it raises AttributeError if its name, or its name and argument, is in `fail`. -/
def stp {α : Type} (fail : List String) (n : String) (x : T) (a : α) : M L α := fun s =>
  ((if fail.contains n = true ∨ fail.contains (n ++ " " ++ String.ofList (x.map Char.ofNat)) = true then .error (.named "AttributeError" n) else .ok a), s ++ [(n, x)])
def W0 (line : T := cs "a b") (names : List T := []) (fail : List String := []) (raw truth : Bool := true) (key : T := cs "tab") (parse : Option T × Option T × T := (some (cs "a"), some (cs "b"), cs "a b")) : World L T where
  none := cs "None"
  isNone o := o = cs "None"
  ofT t := 34 :: t
  nil := cs "[]"
  truth o := stp fail "truth" o truth
  text o := stp fail "text" o o
  attr n := stp fail "attr" n n
  set n v := stp fail "set" (n ++ v) ()
  txt n := stp fail "txt" n (if n = cs "completekey" then key else n)
  isAttr e := e.className = "AttributeError"
  isImport _ := false
  isIndex e := e.className = "AttributeError"
  isEof e := e.className = "AttributeError"
  sysIn := stp fail "sysin" [] (cs "in")
  sysOut := stp fail "sysout" [] (cs "out")
  out t := stp fail "out" t ()
  flush := stp fail "flush" [] ()
  readline := stp fail "readline" [] line
  input p := stp fail "input" p line
  raw := stp fail "raw" [] raw
  pop := stp fail "pop" [] none
  imp := stp fail "imp" [] ()
  getCompleter := stp fail "getcompleter" [] (cs "o")
  setCompleter o := stp fail "setcompleter" o ()
  backend := stp fail "backend" [] (cs "readline")
  bind t := stp fail "bind" t ()
  buffer := stp fail "buffer" [] (cs "  a b")
  beg := stp fail "beg" [] 4
  end_ := stp fail "end" [] 5
  preloop := stp fail "preloop" [] ()
  postloop := stp fail "postloop" [] ()
  precmd t := stp fail "precmd" t t
  onecmd t := stp fail "onecmd" t (cs "r")
  postcmd o t := stp fail "postcmd" (o ++ t) o
  parse t := stp fail "parse" t parse
  emptyline := stp fail "emptyline" [] (cs "e")
  default_ t := stp fail "default" t (cs "d")
  names := stp fail "names" [] names
  cnames l := stp fail "cnames" l.flatten [cs "a", cs "b"]
  topics h l _ _ := stp fail "topics" (h ++ l.flatten) ()
  columns l a := stp fail "columns" (a.toNat :: l.flatten) ()
  ident := cs "abcdefghijklmnopqrstuvwxyz"
  shell := stp fail "shell" [] true
  call o a := stp fail "call" (o ++ a.getD []) (cs "c")
  comp o a b c d := stp fail "comp" (o ++ a ++ b ++ [c.toNat, d.toNat]) (cs "m")
  call0 o := stp fail "call0" o ()
  item o i := stp fail "item" (i.toNat :: o) (cs "i")
  dir := stp fail "dir" [] names
  impInspect := stp fail "impinspect" [] ()
  doc o := stp fail "doc" o o
  clean o := stp fail "clean" o o
  nohelp t := stp fail "nohelp" t t
def w : World L T := W0
def wf : World L T := W0 (raw := false)
def none_ : T := cs "None"

/-- `sys.stdout` always; the queue last; no completekey. -/
theorem init_wrong : ¬Only (InitSteps w) (fun a => init w a.1 a.2.1 (cs "None")) ∧ ¬Only (InitSteps w) (fun a => do put w (cs "stdin") a.2.1 w.sysIn; put w (cs "stdout") a.2.2 w.sysOut; w.set (cs "completekey") a.1; w.set (cs "cmdqueue") w.nil) ∧
    ¬Only (InitSteps w) (fun a => do put w (cs "stdin") a.2.1 w.sysIn; put w (cs "stdout") a.2.2 w.sysOut; w.set (cs "cmdqueue") w.nil) :=
  ⟨bad init_only w, (cs "tab", none_, cs "x"), [], bad init_only w, (cs "tab", none_, cs "x"), [], bad init_only w, (cs "tab", none_, cs "x"), []⟩
def wp : World L T := W0 (fail := ["onecmd"])
def we : World L T := W0 (fail := ["input"])
def wn : World L T := W0 (line := cs " x\r\n\n") (raw := false)
/-- The old completer is not set again after an exception; EOFError goes out; blanks at the ends of a line go; `postcmd` does not count; the intro is not written; no `postloop`. -/
theorem cmdloop_wrong : ¬Only (CmdloopSteps wp 3) (fun i => do wp.preloop; let b ← rawKey wp; trySetup wp b; body wp 3 i; restore wp) ∧ ¬Only (CmdloopSteps we 3) (fun i => cmdloop { we with isEof := fun _ => false } 3 i) ∧
    ¬Only (CmdloopSteps wn 3) (fun i => cmdloop { wn with readline := do return strip (← wn.readline) } 3 i) ∧ ¬Only (CmdloopSteps w 3) (fun i => cmdloop { w with postcmd := fun x _ => return x } 3 i) ∧
    ¬Only (CmdloopSteps w 3) (fun i => cmdloop { w with text := fun _ => return [] } 3 i) ∧ ¬Only (CmdloopSteps w 3) (fun i => cmdloop { w with postloop := return () } 3 i) :=
  ⟨bad cmdloop_only wp 3, none_, [], bad cmdloop_only we 3, none_, [], bad cmdloop_only wn 3, none_, [], bad cmdloop_only w 3, none_, [], bad cmdloop_only w 3, cs "hi", [], bad cmdloop_only w 3, none_, []⟩
/-- One for each constant body: the line without its ends, None for `stop`, an exception, and a completion -/
theorem hooks_wrong : ¬Only (fun (l : T) (s : L) R => Ret R l s) (fun l => return strip l) ∧ ¬Only (fun (a : T × T) (s : L) R => Ret R a.1 s) (fun _ => return none_) ∧ ¬Only (fun (_ : Unit) (s : L) R => Ret R () s) (fun _ => raise .modelFuel) ∧
    ¬Only (fun (_ : Unit) (s : L) R => Ret R () s) (fun _ => w.postloop) ∧ ¬Only (fun (_ : Unit) (s : L) R => Ret R ([] : List T) s) (fun _ => return [[]]) :=
  ⟨bad (hooks_only (O := T)).1, cs " a", [], bad (hooks_only (O := T)).2.1, (cs "x", []), [], bad (hooks_only (O := T)).2.2.1, (), [], bad (hooks_only (O := T)).2.2.2.1, (), [], bad (hooks_only (O := T)).2.2.2.2, (), []⟩
/-- Blanks stay in the argument; `!` is not looked at; the third is the line as it was given; `?` is a command of its own. -/
theorem parseline_wrong : ¬Only (ParseSteps w) (fun l => return (some ((strip l).take (scan w.ident (strip l))), some ((strip l).drop (scan w.ident (strip l))), strip l)) ∧ ¬Only (ParseSteps w) (fun l => return cutAt w (strip l)) ∧
    ¬Only (ParseSteps w) (fun l => do let x ← parseline w l; return (x.1, x.2.1, l)) ∧ ¬Only (ParseSteps w) (fun l => if l.head? = some 63 then return cutAt w l else parseline w l) :=
  ⟨bad parseline_only w, cs "a  b", [], bad parseline_only w, cs "!ls", [], bad parseline_only w, cs " a b", [], bad parseline_only w, cs "?a", []⟩
def wq : World L T := W0 (parse := (some (cs "EOF"), some [], cs "EOF"))
def wz : World L T := W0 (fail := ["attr do_a"])
/-- EOF is kept as the last command; the last command is not stored; the method gets the whole line; AttributeError goes out. -/
theorem onecmd_wrong : ¬Only (OnecmdSteps wq) (fun _ => do let _ ← wq.parse []; wq.set (cs "lastcmd") (wq.ofT (cs "EOF")); wq.call (← getOr wq (cs "do_EOF")) (some [])) ∧
    ¬Only (OnecmdSteps w) (fun l => do let _ ← w.parse l; w.call (← getOr w (cs "do_a")) (some (cs "b"))) ∧ ¬Only (OnecmdSteps w) (fun l => do let _ ← w.parse l; w.set (cs "lastcmd") (w.ofT l); w.call (← getOr w (cs "do_a")) (some l)) ∧
    ¬Only (OnecmdSteps wz) (onecmd { wz with isAttr := fun _ => false }) :=
  ⟨bad onecmd_only wq (by decide), [], [], bad onecmd_only w (by decide), cs "a b", [], bad onecmd_only w (by decide), cs "a b", [], bad onecmd_only wz (by decide), cs "a b", []⟩
/-- Nothing is done; the empty line is given to `onecmd`; the outcome is None. -/
theorem emptyline_wrong : ¬Only (EmptySteps w) (fun _ => return none_) ∧ ¬Only (EmptySteps w) (fun _ => w.onecmd []) ∧ ¬Only (EmptySteps w) (fun _ => do let _ ← emptyline w; return none_) :=
  ⟨bad emptyline_only w, (), [], bad emptyline_only w, (), [], bad emptyline_only w, (), []⟩
/-- No line end; another text; nothing. -/
theorem default_wrong : ¬Only (DefaultSteps w) (fun l => w.out (cs "*** Unknown syntax: " ++ l)) ∧ ¬Only (DefaultSteps w) (fun l => w.out (cs "*** Unknown command: " ++ l ++ cs "\n")) ∧ ¬Only (DefaultSteps w) (fun _ => return ()) :=
  ⟨bad default_only w, cs "x", [], bad default_only w, cs "x", [], bad default_only w, cs "x", []⟩
def ns : List T := [cs "help_b", cs "do_ab", cs "x", cs "do_b", cs "do_ab", cs "do_a", cs "help_z"]
def wm : World L T := W0 (names := ns)
/-- The whole names; all commands; each once; sorted. -/
theorem completenames_wrong : ¬Only (CnamesSteps wm) (fun t => do return (← wm.names).filter fun a => (cs "do_" ++ t).isPrefixOf a) ∧ ¬Only (CnamesSteps wm) (fun _ => completenames wm []) ∧
    ¬Only (CnamesSteps wm) (fun t => do return dedup (← completenames wm t)) ∧ ¬Only (CnamesSteps wm) (fun t => do return sorted (← completenames wm t)) :=
  ⟨bad completenames_only wm, cs "a", [], bad completenames_only wm, cs "a", [], bad completenames_only wm, cs "a", [], bad completenames_only wm, cs "a", []⟩
def wi : World L T := W0 (fail := ["item"])
/-- The list is made for every state; the positions are not moved; IndexError goes out; the names are always completed. -/
theorem complete_wrong : ¬Only (CompleteSteps w) (fun a => do let _ ← complete w a.1 0; complete w a.1 a.2) ∧
    ¬Only (CompleteSteps w) (fun a => complete { w with comp := fun o a b c d => w.comp o a b (c + 2) (d + 2) } a.1 a.2) ∧ ¬Only (CompleteSteps wi) (fun a => complete { wi with isIndex := fun _ => false } a.1 a.2) ∧
    ¬Only (CompleteSteps w) (fun a => complete { w with beg := do let _ ← w.beg; return 0 } a.1 a.2) :=
  ⟨bad complete_only w, (cs "b", 1), [], bad complete_only w, (cs "b", 0), [], bad complete_only wi, (cs "b", 1), [], bad complete_only w, (cs "b", 0), []⟩
/-- `get_names` sorts, or gives the commands only, or asks `self.get_names`. -/
theorem getNames_wrong : ¬Only (NamesSteps wm) (fun _ => do return sorted (← wm.dir)) ∧ ¬Only (NamesSteps wm) (fun _ => do return (← wm.dir).filter fun a => (cs "do_").isPrefixOf a) ∧ ¬Only (NamesSteps wm) (fun _ => wm.names) :=
  ⟨bad getNames_only wm, (), [], bad getNames_only wm, (), [], bad getNames_only wm, (), []⟩
/-- The commands only; the topics only; one that is both comes twice. -/
theorem completeHelp_wrong : ¬Only (ChelpSteps wm) (fun a => do let c ← wm.cnames (a.1 :: a.2); let _ ← wm.names; return sorted (dedup c)) ∧
    ¬Only (ChelpSteps wm) (fun a => completeHelp { wm with cnames := fun l => do let _ ← wm.cnames l; return [] } a.1 a.2) ∧
    ¬Only (ChelpSteps wm) (fun a => do let c ← wm.cnames (a.1 :: a.2); let _ ← wm.names; return sorted (c ++ [cs "b", cs "z"])) :=
  ⟨bad completeHelp_only wm, ([], []), [], bad completeHelp_only wm, ([], []), [], bad completeHelp_only wm, ([], []), []⟩
def wh : World L T := W0 (names := ns) (fail := ["attr help_a"])
def wd : World L T := W0 (names := ns) (fail := ["attr help_a", "clean"])
/-- `help_<arg>` is not looked for; AttributeError for the docstring goes out; both texts are written; a command that has a topic is also a topic; commands with and without help are one list; the misc topics
come first. -/
theorem doHelp_wrong : ¬Only (HelpSteps w) (doHelp { w with call0 := fun o => w.out o }) ∧ ¬Only (HelpSteps wd) (doHelp { wd with clean := fun o => do let _ ← tryX (wd.clean o) (fun _ => some (return [])); raise (.named "Error" "clean") }) ∧
    ¬Only (HelpSteps wh) (fun a => do doHelp wh a; wh.out (cs "no")) ∧ ¬Only (HelpSteps wm) (doHelp { wm with topics := fun h l a b => wm.topics h (if h = cs "misc_header" then cs "b" :: l else l) a b }) ∧
    ¬Only (HelpSteps wm) (doHelp { wm with truth := fun o => do let _ ← wm.truth o; return false }) ∧ ¬Only (HelpSteps wm) (doHelp { wm with names := do return (← wm.names).filter fun n => n ≠ cs "do_a" }) :=
  ⟨bad doHelp_only w, cs "a", [], bad doHelp_only wd, cs "a", [], bad doHelp_only wh, cs "a", [], bad doHelp_only wm, [], [], bad doHelp_only wm, [], [], bad doHelp_only wm, [], []⟩
/-- The header also without items; the whole width; one ruler; no empty line behind. -/
theorem printTopics_wrong : ¬Only (TopicsSteps w) (fun a => do w.out (a.1 ++ cs "\n"); if a.2.1 ≠ [] then printTopics w a.1 a.2.1 a.2.2) ∧ ¬Only (TopicsSteps w) (fun a => printTopics w a.1 a.2.1 (a.2.2 + 1)) ∧
    ¬Only (TopicsSteps w) (fun a => do w.out (a.1 ++ cs "\n"); let r ← w.txt (cs "ruler"); w.out (r ++ cs "\n"); w.columns a.2.1 (a.2.2 - 1); w.out (cs "\n")) :=
  ⟨bad printTopics_only w, (cs "head", [], 80), [], bad printTopics_only w, (cs "head", [cs "x"], 80), [], bad printTopics_only w, (cs "head", [cs "x"], 80), []⟩
def items : List (Option T) := [some (cs "aa"), some (cs "b"), some (cs "c"), some (cs "dd"), some (cs "e")]
/-- One item on each line; the items go along the lines; a column is as wide as the longest item of all; blanks at the end of a line go; only the first item that is no text is named; nothing for no items. -/
theorem columnize_wrong : ¬Only (ColumnSteps w) (fun a => writeAll w (a.1.map (·.getD []))) ∧ ¬Only (ColumnSteps w) (fun a => writeAll w ((List.range 2).map fun r => row [cs "aa", cs "c", cs "e", cs "b", cs "dd"] 2 3 [2, 2, 1] r)) ∧
    ¬Only (ColumnSteps w) (fun a => writeAll w ((List.range 2).map fun r => row (a.1.map (·.getD [])) 2 3 [2, 2, 2] r)) ∧ ¬Only (ColumnSteps w) (fun a => writeAll w ((layout (a.1.map (·.getD [])) a.2).map fun l => (l.reverse.dropWhile (· = 32)).reverse)) ∧
    ¬Only (ColumnSteps w) (fun _ => raise (.typeError "list[i] not a string for i in 0")) ∧ ¬Only (ColumnSteps w) (fun a => if a.1 = [] then return () else columnize w a.1 a.2) :=
  ⟨bad columnize_only w, (items, 10), [], bad columnize_only w, (items, 10), [], bad columnize_only w, (items, 10), [], bad columnize_only w, (items ++ [some (cs "fff")], 11), [], bad columnize_only w, ([none, some [], none], 10), [], bad columnize_only w, ([], 10), []⟩
end PyLean.TextLibs.Cm
