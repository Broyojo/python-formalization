import PyLean.TextLibs.Pdb.Exec

/-! Lib/pdb.py: help, and what the Tab key completes -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### help -/
/-- The try statement of `do_help` (:2679-2687): what the topic gives, or the command; none for neither. What the topic raises is within the try statement too. -/
def helpTopic (arg : T) : M (Option (V ⊕ V)) := tryX (tryX (do
    let _ ← getA (cs "self.help_" ++ arg)
    return some (Sum.inl (← callT (cs "self.help_" ++ arg)))) ["AttributeError"] fun _ => do
  return some (Sum.inr (← getA (cs "self.do_" ++ arg)))) ["AttributeError"] fun _ => return none
/-- `do_help` (:2667-2693) -/
def doHelp (arg : T) : M V := do
  if arg = [] then call "cmd.Cmd.do_help" [.str arg] else
  match ← helpTopic arg with
  | none =>
    let _ ← call "self.error" [.str (cs "No help for " ++ quoted arg)]
    return .none
  | some (.inl v) => return v
  | some (.inr command) =>
    if (← number (← getS "sys.flags.optimize")) ≥ 2 then
      let _ ← call "self.error" [.str (cs "No help for " ++ quoted arg ++ cs "; please do not run Python with -OO if you need command help")]
      return .none
    else if (← call "__doc__" [command]) = .none then
      let _ ← call "self.error" [.str (cs "No help for " ++ quoted arg ++ cs "; __doc__ string missing")]
      return .none
    else
      let _ ← call "self.message" [← call "self._help_message_from_doc" [← call "__doc__" [command]]]
      return .none
/-- `help_exec` (:2697-2711) -/
def helpExec : M V := do
  let doc ← call "__doc__" [← getA (cs "self.help_exec")]
  let t ← if doc.truth = true then text doc else pure []
  let _ ← call "self.message" [.str (Bd.strip t)]
  return .none
/-- `help_pdb` (:2713-2714) -/
def helpPdb : M V := do let _ ← call "help"; return .none

/-! ### Completion -/
/-- `for a in l:` with a variable b -/
def forL {α β : Type} (f : β → α → M β) : List α → β → M β
  | [], b => return b
  | a :: l, b => do forL f l (← f b a)
def textsOf (v : V) : Option (List T) := match v.members with | some l => l.mapM (fun | .str t => some t | _ => none) | none => none
def textsM (v : V) : M (List T) := match textsOf v with | some l => pure l | none => raise badShape
def starts (p t : T) : Bool := t.take p.length == p
def ends (p t : T) : Bool := t.drop (t.length - p.length) == p
def setCompleter : M Unit := do set "self._rlcompleter" (← call "from rlcompleter import Completer")
/-- `rlcompleter` (:1294-1316) -/
def rlcompleterP : M V := do
  if (← attr (cs "self._rlcompleter")) = none then
    if (← tryX (do let _ ← call "import readline"; return true) ["ImportError"] fun _ => return false) = false then
      setCompleter
      getA (cs "self._rlcompleter")
    else
      let prev ← call "readline.get_completer"
      setCompleter
      let _ ← call "readline.set_completer" [prev]
      getA (cs "self._rlcompleter")
  else getA (cs "self._rlcompleter")
/-- `completenames` (:1318-1331) -/
def completenamesP (t line b e : V) : M V := do
  let commands ← listM (← call "cmd.Cmd.completenames" [t, line, b, e])
  let aliases ← namesM (← getA (cs "self.aliases"))
  let commands := commands ++ ((aliases.map (·.1)).filter (starts (← text t))).map .str
  if commands ≠ [] then return V.list commands else
  let expressions ← call "self._complete_expression" [t, line, b, e]
  if expressions.truth = true then return expressions else call "self.completedefault" [t, line, b, e]
/-- `str.lower` of a letter of the ending '.py' or '.pyw': no other character becomes one of these. -/
def low (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
def fileTurn (ret : List V) (fn : T) : M (List V) := do
  if (← call "os.path.isdir" [.str fn]).truth = true then return ret ++ [.str (fn ++ [47])] else
  if (← call "os.path.isfile" [.str fn]).truth = true then
    if (ends (cs ".py") (fn.map low) || ends (cs ".pyw") (fn.map low)) = true then return ret ++ [.str (fn ++ [58])] else return ret
  else return ret
/-- `_complete_location` (:1333-1350) -/
def completeLocation (t : V) (line : T) (b e : V) : M V := do
  if (ends [58] (Bd.strip line) || ends [44] (Bd.strip line)) = true then return .nil else
  let ret ← tryX (call "self._complete_expression" [t, .str line, b, e]) ["Exception"] fun _ => return .nil
  let globs ← textsM (← call "glob.glob" [.str ((← text (← call "glob.escape" [t])) ++ cs "*")])
  return V.list (← forL fileTurn globs (← listM ret))
/-- `_complete_bpnumber` (:1352-1357); its other arguments are not looked at. -/
def completeBpnumber (t : T) : M V := do
  let l ← listM (← getA (cs "Breakpoint.bpbynumber"))
  return V.list ((l.zipIdx.filter fun x => x.1 != .none && starts t (cs (toString x.2))).map fun x => .str (cs (toString x.2)))
def convName : T := cs "__pdb_convenience_variables"
def item1 (l : Names) (n : T) : M V := match l.lookup n with | some v => pure v | none => raise (noKey n)
/-- The first part of a dotted name (:1377-1380) -/
def headOf (ns : Names) (head : T) : M V := if starts [36] head = true then do
    let g ← namesM (← ofFrame "f_globals")
    item1 (← namesM (← item1 g convName)) (head.drop 1)
  else item1 ns head
/-- The names of the convenience variables that begin with the text behind '$' (:1386-1387, :1409-1410) -/
def convNames (t : T) : M V := do
  let g ← namesM (← ofFrame "f_globals")
  let conv ← namesM ((g.lookup convName).getD (.dict .nil))
  return V.list (((conv.map (·.1)).filter (starts (t.drop 1))).map fun n => .str (36 :: n))
/-- `_complete_expression` (:1359-1389); its other arguments are not looked at. -/
def completeExpression (t : T) : M V := do
  if (← getA (cs "self.curframe")).truth = false then return .nil else
  let g ← namesM (← ofFrame "f_globals")
  let l ← namesM (← ofFrame "f_locals")
  let ns := merged g l
  if t.contains 46 = true then
    let dotted := splitC 46 t
    match ← tryX (do return some (← forL (fun o part => call "getattr" [o, .str part]) dotted.tail.dropLast (← headOf ns (dotted.headD [])))) ["KeyError", "AttributeError"] fun _ => return none with
    | none => return .nil
    | some o =>
      let names ← textsM (← call "dir" [o])
      return V.list ((names.filter (starts (dotted.getLastD []))).map fun n => .str (List.intercalate [46] dotted.dropLast ++ [46] ++ n))
  else if starts [36] t = true then convNames t
  else return V.list (((ns.map (·.1)).filter (starts t)).map .str)
/-- `_complete_indentation` (:1391-1397); its arguments are not looked at. -/
def completeIndentation : M V := do
  if (← tryX (do let _ ← call "import readline"; return true) ["ImportError"] fun _ => return false) = false then return .nil else
  let i ← number (← call "readline.get_begidx")
  return V.list [.str (List.replicate (4 - i % 4).toNat 32)]
/-- `complete_multiline_names` (:1399-1404) -/
def completeMultiline (t : T) (line b e : V) : M V :=
  if Bd.strip t = [] then call "self._complete_indentation" [.str t, line, b, e] else call "self.completedefault" [.str t, line, b, e]
def matchTurn (completer : V) (t : T) (found : List V) : M (List V ⊕ V) := do
  let v ← call "complete" [completer, .str t, .int found.length]
  if v = .none then return .inr (V.list found) else return .inl (found ++ [v])
/-- `completedefault` (:1406-1418); its other arguments are not looked at. -/
def completeStart : M V := do
  let c ← call "rlcompleter"
  let g ← ofFrame "f_globals"
  call "Completer" [c, ← call "|" [g, ← ofFrame "f_locals"]]
def completeDefault (n : Nat) (t : T) (w : World) (s : S) : Option (R V) :=
  if starts [36] t = true then some (convNames t w s) else
  ThenO (completeStart w s) fun c s => (iter (matchTurn c t) n [] w s).map (·.2)
def unboundOld : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'old_completer' where it is not associated with a value")
/-- The new completer and the one that was there (:1428-1429) -/
def bothCompleters (ns : V) : M (V × V) := do
  let c ← call "Completer" [← call "rlcompleter", ns]
  return (c, ← call "readline.get_completer")
/-- `_enable_rlcompleter` (:1420-1434), body stands in the with statement. When the new completer cannot be made, or the old one not be asked for, the finally clause has nothing to give back. -/
def enableCompleter (ns : V) (body : M V) : M V := do
  if (← tryX (do let _ ← call "import readline"; return true) ["ImportError"] fun _ => return false) = false then body else
  fun w s => match bothCompleters ns w s with
  | (.error _, s) => (.error unboundOld, s)
  | (.ok (c, old), s) => finally_ (do
      let _ ← call "readline.set_completer" [← call "bound complete" [c]]
      body) (do let _ ← call "readline.set_completer" [old]; return ()) w s
end PyLean.TextLibs.Pdb.Out
