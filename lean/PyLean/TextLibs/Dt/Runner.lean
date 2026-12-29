import PyLean.TextLibs.Dt.CheckerLaw
import PyLean.TextLibs.Pdb.KeepLaw
import PyLean.UnicodeObj.Ctype

/-! Lib/doctest.py: DocTestRunner (:1270-1706). The frame is that of Pdb/Out.lean; sys.stdout, pdb.set_trace, linecache.getlines, sys.displayhook, sys.__displayhook__ and _colorize.can_colorize are attributes of the state, by their full names. -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def rn (n : String) : M V := getA (cs n) "DocTestRunner"
/-- An int that is not below 0 -/
def natM (v : V) : M Nat := match v with | .int (.ofNat n) => return n | _ => raise badShape
/-- `f(*args)` for a value f -/
def callV (f : V) (args : List V) : M V := call "call" (f :: args)
def sayOut (out : V) (t : T) : M V := do let _ ← callV out [.str t]; return .none
def indentV (v : V) : M T := do text (← call "_indent" [v])

/-! ### __init__ and the reports (:1270-1345) -/
def runnerInit (checker verbose flags : V) : M V := do
  let c ← (if checker.truth = true then return checker else call "OutputChecker")
  set "self._checker" c
  let v ← (if verbose = .none then do
    let l ← listM (← modA "sys" "argv")
    return .bool (decide (st "-v" ∈ l) : Bool) else return verbose)
  puts [(cs "self._verbose", v), (cs "self.optionflags", flags), (cs "self.original_optionflags", flags), (cs "self.tries", .int 0), (cs "self.failures", .int 0), (cs "self.skips", .int 0), (cs "self._stats", dictV [])]
  set "self._fakeout" (← call "_SpoofOut")
  return .none
def runnerInitA (checker verbose flags : Option V) : M V := runnerInit (dflt checker .none) (dflt verbose .none) (dflt flags (.int 0))
def reportSkip (_out _test _exampl : V) : M V := return .none
def reportStart (out _test exampl : V) : M V := do
  if (← rn "self._verbose").truth = true then
    if (← readA exampl "want").truth = true then
      let a ← indentV (← readA exampl "source")
      let b ← indentV (← readA exampl "want")
      sayOut out (cs "Trying:\n" ++ (a ++ (cs "Expecting:\n" ++ b)))
    else
      let a ← indentV (← readA exampl "source")
      sayOut out (cs "Trying:\n" ++ (a ++ cs "Expecting nothing\n"))
  else return .none
def reportSuccess (out _test _exampl _got : V) : M V := do
  if (← rn "self._verbose").truth = true then sayOut out (cs "ok\n") else return .none
def reportFailure (out test exampl got : V) : M V := do
  let h ← text (← call "self._failure_header" [test, exampl])
  let c ← rn "self._checker"
  let o ← rn "self.optionflags"
  let d ← text (← call "output_difference" [c, exampl, got, o])
  sayOut out (h ++ d)
def reportUnexpected (out test exampl info : V) : M V := do
  let h ← text (← call "self._failure_header" [test, exampl])
  let t ← indentV (← call "_exception_traceback" [info])
  sayOut out (h ++ (cs "Exception raised:\n" ++ t))

/-! ### _failure_header (:1347-1364) -/
def noneAdd : X := builtinX "TypeError" [] (cs "unsupported operand type(s) for +: 'NoneType' and 'int'")
/-- The line of the example in its file, or ? -/
def lineOf (test exampl : V) : M V := do
  if (← readA test "lineno") ≠ .none then
    if (← readA exampl "lineno") ≠ .none then
      let a ← number (← readA test "lineno")
      let b ← number (← readA exampl "lineno")
      return .int (a + b + 1)
    else return st "?"
  else return st "?"
/-- Each value is made a text before the next is read. -/
def headLine (test exampl : V) : M T := do
  if (← readA test "filename").truth = true then
    let l ← lineOf test exampl
    let f ← strM (← readA test "filename")
    let l ← strM l
    let n ← strM (← readA test "name")
    return cs "File \"" ++ (f ++ (cs "\", line " ++ (l ++ (cs ", in " ++ n))))
  else
    let l ← readA exampl "lineno"
    if l = .none then raise noneAdd else
    let l ← number l
    let l ← numT (l + 1)
    let n ← strM (← readA test "name")
    return cs "Line " ++ (l ++ (cs ", in " ++ n))
def restHeader (test exampl : V) (divider : T) : M V := do
  let h ← headLine test exampl
  let i ← indentV (← readA exampl "source")
  return .str (divider ++ (10 :: (h ++ (cs "\nFailed example:\n" ++ i))))
def failureHeader (test exampl : V) : M V := do
  if (← call "can_colorize").truth = true then
    let d ← shown (← rn "self.DIVIDER")
    restHeader test exampl (27 :: cs "[31m" ++ (d ++ 27 :: cs "[0m"))
  else
    let d ← shown (← rn "self.DIVIDER")
    restHeader test exampl d

/-! ### __run (:1370-1511) -/
/-- `flags & (1 << i)` -/
def has (o i : Nat) : Bool := o &&& 2 ^ i != 0
def flagsNow : M Nat := do natM (← rn "self.optionflags")
/-- One entry of example.options (:1400-1405) -/
def takeOption (flag val : V) : M V := do
  let f ← natM flag
  let o ← flagsNow
  set "self.optionflags" (.int ((if val.truth = true then o ||| f else o ^^^ (o &&& f) : Nat) : Int))
  return .none
def mergeOptions (original : Nat) (exampl : V) : M V := do
  set "self.optionflags" (.int original)
  if (← readA exampl "options").truth = true then
    eachM takeOption (← listM (← call "items" [← readA exampl "options"]))
  else return .none
/-- `type(exc), exc, exc.__traceback__.tb_next` -/
def excInfo (e : X) : V := V.list [.meth (e.mro.headD []), excObj e, .meth (cs "exc.__traceback__.tb_next")]
/-- :1426-1436 -/
def execute (test exampl flags : V) (filename : T) : M V := do
  let src ← readA exampl "source"
  let code ← call "compile" [src, .str filename, st "single", flags, .bool true]
  let _ ← call "exec" [code, ← readA test "globs"]
  let _ ← call "set_continue" [← rn "self.debugger"]
  return .none
/-- None, or the exception of the example -/
def runOne (test exampl flags : V) (filename : T) : M (Option X) := fun w s => match execute test exampl flags filename w s with
  | (.ok _, s) => (.ok none, s)
  | (.error e, s) => if e.is "KeyboardInterrupt" = true then (.error e, s) else
    (do let _ ← call "set_continue" [← rn "self.debugger"] (handling e); return some e : M (Option X)) w s
inductive Outcome | success | failure | boom deriving DecidableEq
def verdict (check want got : V) : M Outcome := do
  if (← callV check [want, got, ← rn "self.optionflags"]).truth = true then return .success else return .failure
/-- The lines of the exception from the one that names it on, for a SyntaxError; a StopIteration without such a line -/
def fromName (e : X) (l : List T) : M (List T) := do
  if e.is "SyntaxError" = true then
    let c := V.meth (e.mro.headD [])
    let a ← shown (← readA c "__qualname__")
    let m ← shown (← readA c "__module__")
    let q ← shown (← readA c "__qualname__")
    match l.dropWhile fun x => !((a ++ cs ":").isPrefixOf x || (m ++ (46 :: (q ++ cs ":"))).isPrefixOf x) with
    | [] => raise (builtinX "StopIteration" [])
    | r => return r
  else return l
/-- :1467-1485; msg is what stands for the exception. -/
def compareRaised (check exampl : V) (msg got : T) : M (Outcome × T) := do
  if (← readA exampl "exc_msg") = .none then return (.boom, got) else
  if (← verdict check (← readA exampl "exc_msg") (.str msg)) = .success then return (.success, got) else
  if has (← flagsNow) 5 = true then
    let a ← call "_strip_exception_details" [← readA exampl "exc_msg"]
    let b ← call "_strip_exception_details" [.str msg]
    return (← verdict check a b, got)
  else return (.failure, got)
/-- :1448-1485 -/
def judgeRaised (check exampl : V) (quiet : Bool) (got : T) (e : X) : M (Outcome × T) := do
  let l ← fromName e (← textsM (← call "traceback.format_exception_only" [.meth (e.mro.headD []), excObj e]))
  if quiet = true then compareRaised check exampl l.flatten got else
  compareRaised check exampl l.flatten (got ++ (← text (← call "_exception_traceback" [excInfo e])))
def judge (check exampl : V) (quiet : Bool) (raised : Option X) : M (Outcome × T) := do
  let got ← text (← call "getvalue" [← rn "self._fakeout"])
  let _ ← call "truncate" [← rn "self._fakeout", .int 0]
  match raised with
  | none => do return (← verdict check (← readA exampl "want") (.str got), got)
  | some e => judgeRaised check exampl quiet got e
/-- :1487-1503; whether it is a failure -/
def report (out test exampl : V) (quiet : Bool) (raised : Option X) (r : Outcome × T) : M Bool := do
  if quiet = true then return r.1 != .success else
  match r.1 with
  | .success => do let _ ← call "self.report_success" [out, test, exampl, .str r.2]; return false
  | .failure => do let _ ← call "self.report_failure" [out, test, exampl, .str r.2]; return true
  | .boom => do let _ ← call "self.report_unexpected_exception" [out, test, exampl, match raised with | some e => excInfo e | none => .none]; return true
/-- What is true behind an example: whether the loop ends, the failures and the skipped -/
abbrev After := Bool × Nat × Nat
def tryStarted (test flags out check exampl : V) (num : Nat) (quiet : Bool) (failures skips : Nat) : M After := do
  let name ← strM (← readA test "name")
  let filename := cs "<doctest " ++ (name ++ (91 :: (Bd.num num ++ cs "]>")))
  let raised ← runOne test exampl flags filename
  let r ← judge check exampl quiet raised
  let bad ← report out test exampl quiet raised r
  let failures := if bad = true then failures + 1 else failures
  if failures > 0 then return (has (← flagsNow) 10, failures, skips) else return (false, failures, skips)
def tryExample (test flags out check exampl : V) (num : Nat) (quiet : Bool) (failures skips : Nat) : M After := do
  if quiet = true then tryStarted test flags out check exampl num quiet failures skips else
  let _ ← call "self.report_start" [out, test, exampl]
  tryStarted test flags out check exampl num quiet failures skips
def oneExample (original : Nat) (test flags out check exampl : V) (num failures skips : Nat) : M After := do
  let o ← flagsNow
  let quiet := has o 9 && decide (failures > 0)
  let _ ← mergeOptions original exampl
  if has (← flagsNow) 4 = true then
    let _ ← (if quiet = true then return .none else call "self.report_skip" [out, test, exampl])
    return (false, failures, skips + 1)
  else tryExample test flags out check exampl num quiet failures skips
/-- The failures, the attempted and the skipped -/
def runLoop (original : Nat) (test flags out check : V) : List V → Nat → Nat → Nat → M (Nat × Nat × Nat)
  | [], num, f, k => return (f, num, k)
  | x :: l, num, f, k => do
    let r ← oneExample original test flags out check x num f k
    if r.1 = true then return (r.2.1, num + 1, r.2.2) else runLoop original test flags out check l (num + 1) r.2.1 r.2.2
def runInner (test flags out : V) : M V := do
  let original ← flagsNow
  let check ← readA (← rn "self._checker") "check_output"
  let l ← listM (← readA test "examples")
  let (f, a, k) ← runLoop original test flags out check l 0 0 0
  set "self.optionflags" (.int original)
  let _ ← call "self._DocTestRunner__record_outcome" [test, .int f, .int a, .int k]
  call "TestResults" [.int f, .int a] [(cs "skipped", .int k)]

/-! ### __record_outcome (:1513-1524) and merge (:1698-1706) -/
def add3 (a b : V) : M V := do
  let (f, t, k) ← triple a
  let (f2, t2, k2) ← triple b
  let f ← number f; let t ← number t; let k ← number k
  let f2 ← number f2; let t2 ← number t2; let k2 ← number k2
  return V.list [.int (f + f2), .int (t + t2), .int (k + k2)]
def zeros : V := V.list [.int 0, .int 0, .int 0]
def addTo (n : String) (i : Int) : M Unit := do
  let v ← number (← rn n)
  set n (.int (v + i))
/-- The dict old of self._stats, that a name was read from before, gets new contents; when self has another dict by now, this one stays as it is. -/
def putStats (old new : Names) : M Unit := fun _ s => (.ok (), if s.attrs (cs "self._stats") = some (dictV old) then s.put [(cs "self._stats", dictV new)] else s)
/-- A dict whose keys are texts, each of them once -/
def dictM (v : V) : M Names := match namesOf v with | some l => if (l.map (·.1)).Nodup then pure l else raise badShape | none => raise badShape
def recordOutcome (test : V) (failures tries skips : Int) : M V := do
  let d ← dictM (← rn "self._stats")
  let n ← text (← readA test "name")
  let v ← add3 (V.list [.int failures, .int tries, .int skips]) ((d.lookup n).getD zeros)
  let d ← dictM (← rn "self._stats")
  let n ← text (← readA test "name")
  putStats d (setOption d n v)
  addTo "self.failures" failures
  addTo "self.tries" tries
  addTo "self.skips" skips
  return .none
/-- Three ints, or the sums with those that are there -/
def sumWith (v : V) : Option V → M V
  | some u => add3 v u
  | none => do let (a, b, c) ← triple v; return V.list [a, b, c]
def mergeLoop : Names → Names → M Names
  | [], d => return d
  | (n, v) :: l, d => do
    let v ← sumWith v (d.lookup n)
    mergeLoop l (setOption d n v)
def merge (other : V) : M V := do
  let d ← dictM (← rn "self._stats")
  let l ← dictM (← readA other "_stats")
  putStats d (← mergeLoop l d)
  return .none

/-! ### __patched_linecache_getlines (:1526-1535) -/
def digitsEnd (t : T) : T := (t.reverse.takeWhile UnicodeObj.isDecimalDigit).reverse
/-- `<doctest (.+)\[(\d+)\]>$`: the name and the digits -/
def exampleName (t : T) : Option (T × T) :=
  let t := if t.getLast? = some 10 then t.dropLast else t
  if (cs "<doctest ").isPrefixOf t && (cs "]>").isSuffixOf t then
    let b := (t.drop 9).take (t.length - 11)
    let d := digitsEnd b
    let a := b.take (b.length - d.length)
    if d ≠ [] ∧ a.getLast? = some 91 ∧ a.dropLast ≠ [] ∧ 10 ∉ a.dropLast then some (a.dropLast, d) else none
  else none
def digitsVal (d : T) : Nat := d.foldl (fun a c => 10 * a + (UnicodeObj.toDecimalDigit c).toNat) 0
def tooMany (n : Nat) : X := builtinX "ValueError" [] (cs "Exceeds the limit (4300 digits) for integer string conversion: value has " ++ (Bd.num n ++ cs " digits; use sys.set_int_max_str_digits() to increase the limit"))
def patchedGetlines (filename : T) (globs : V) : M V := do
  let other : M V := do callV (← rn "self.save_linecache_getlines") [.str filename, globs]
  match exampleName filename with
  | none => other
  | some (name, d) =>
    if (← readA (← rn "self.test") "name") = .str name then
      let l ← listM (← readA (← rn "self.test") "examples")
      if d.length > 4300 then raise (tooMany d.length) else
      match l[digitsVal d]? with
      | some e => do return linesV (← text (← readA e "source"))
      | none => raise (builtinX "IndexError" ["LookupError"] (cs (if digitsVal d < 2 ^ 63 then "list index out of range" else "cannot fit 'int' into an index-sized integer")))
    else other
def patchedGetlinesA (filename : T) (globs : Option V) : M V := patchedGetlines filename (dflt globs .none)

/-! ### run (:1537-1613) -/
def isUtf8 (t : T) : Bool := t.map (fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c) == cs "utf-8"
/-- The writer that run makes for another encoding than UTF-8 -/
def writerV (encoding stdout : V) : V := V.list [.meth (cs "out"), encoding, stdout]
/-- Its body (:1569-1571) -/
def outWriter (encoding stdout s : V) : M V := do
  let b ← call "encode" [s, encoding, st "backslashreplace"]
  let t ← call "str" [b, encoding]
  let _ ← call "write" [stdout, t]
  return .none
def pickOut (out stdout : V) : M V := do
  if out = .none then
    let e ← readA stdout "encoding"
    if e = .none then readA stdout "write" else
    if isUtf8 (← text e) = true then readA stdout "write" else return writerV e stdout
  else return out
def putBack (n : String) (v : V) : M V := do
  if v ≠ .none then call "os.environ[]=" [st n, v] else return .none
def pickFlags (test flags : V) : M V := do
  if flags = .none then call "_extract_future_flags" [← readA test "globs"] else return flags
/-- The finally clause (:1600-1613) -/
def restore (test stdout setTrace trace hook color c1 c2 clear : V) : M Unit := do
  puts [(cs "sys.stdout", stdout), (cs "pdb.set_trace", setTrace)]
  let _ ← call "sys.settrace" [trace]
  let l ← rn "self.save_linecache_getlines"
  puts [(cs "linecache.getlines", l), (cs "sys.displayhook", hook), (cs "_colorize.can_colorize", color)]
  let _ ← putBack "PYTHON_COLORS" c1
  let _ ← putBack "FORCE_COLOR" c2
  if clear.truth = true then
    let _ ← call "clear" [← readA test "globs"]
    set "builtins._" .none
  else return ()
def runTest (test flags out clear : V) : M V := do
  set "self.test" test
  let flags ← pickFlags test flags
  let stdout ← modA "sys" "stdout"
  let out ← pickOut out stdout
  set "sys.stdout" (← rn "self._fakeout")
  let trace ← call "sys.gettrace"
  let setTrace ← modA "pdb" "set_trace"
  set "self.debugger" (← call "_OutputRedirectingPdb" [stdout])
  let _ ← call "reset" [← rn "self.debugger"]
  let mine ← readA (← rn "self.debugger") "set_trace"
  set "pdb.set_trace" mine
  let lines ← modA "linecache" "getlines"
  puts [(cs "self.save_linecache_getlines", lines), (cs "linecache.getlines", .meth (cs "__patched_linecache_getlines"))]
  let hook ← modA "sys" "displayhook"
  set "sys.displayhook" (← modA "sys" "__displayhook__")
  let color ← modA "_colorize" "can_colorize"
  set "_colorize.can_colorize" (.meth (cs "no color"))
  let c1 ← call "os.environ.pop" [st "PYTHON_COLORS", .none]
  let c2 ← call "os.environ.pop" [st "FORCE_COLOR", .none]
  finally_ (call "self._DocTestRunner__run" [test, flags, out]) (restore test stdout setTrace trace hook color c1 c2 clear)
def runTestA (test : V) (flags out clear : Option V) : M V := runTest test (dflt flags .none) (dflt out .none) (dflt clear (.bool true))

/-! ### summarize (:1618-1693) -/
abbrev Tally := T × Int × Int × Int
def talliesOf : Names → M (List Tally)
  | [] => return []
  | (n, v) :: l => do
    let (f, t, k) ← triple v
    let f ← number f; let t ← number t; let k ← number k
    return (n, f, t, k) :: (← talliesOf l)
def tallyV (x : Tally) : V := V.list [.str x.1, V.list [.int x.2.1, .int x.2.2.1, .int x.2.2.2]]
def sayP (t : T) : M V := call "print" [.str t]
/-- `f'{i:3d}'` -/
def threes (i : Int) : M T := do let t ← numT i; return List.replicate (3 - t.length) 32 ++ t
def plural (i : Int) : T := if i = 1 then [] else cs "s"
def eachP {α : Type} (f : α → M V) : List α → M V
  | [] => return .none
  | x :: l => do let _ ← f x; eachP f l
/-- In the order of the names, which are the keys of a dict -/
def inOrder (l : List Tally) : List Tally := (Op.sortT (l.map (·.1))).filterMap fun n => l.find? fun x => x.1 = n
def countOf (v : V) : M T := do text (← call "_n_items" [v])
structure Colors where (boldGreen boldRed green red reset yellow : T)
def colorsM : M Colors := do
  let a ← call "_colorize.get_colors"
  let bg ← text (← readA a "BOLD_GREEN")
  let br ← text (← readA a "BOLD_RED")
  let g ← text (← readA a "GREEN")
  let r ← text (← readA a "RED")
  let z ← text (← readA a "RESET")
  let y ← text (← readA a "YELLOW")
  return ⟨bg, br, g, r, z, y⟩
def sayNone (l : List Tally) : M V := do
  if l = [] then return .none else
  let _ ← sayP ((← countOf (V.list (l.map fun x => .str x.1))) ++ cs " had no tests:")
  eachP (fun x => sayP (cs "    " ++ x.1)) (inOrder l)
def passedLine (c : Colors) (x : Tally) : M V := do
  let n ← threes x.2.2.1
  sayP (32 :: (c.green ++ (n ++ (cs " test" ++ (plural x.2.2.1 ++ (cs " in " ++ (x.1 ++ c.reset)))))))
def sayPassed (c : Colors) (l : List Tally) : M V := do
  if l = [] then return .none else
  let n ← countOf (V.list (l.map fun x => V.list [.str x.1, .int x.2.2.1]))
  let _ ← sayP (c.green ++ (n ++ (cs " passed all tests:" ++ c.reset)))
  eachP (passedLine c) (inOrder l)
def failedLine (x : Tally) : M V := do
  let a ← threes x.2.1
  let b ← threes x.2.2.1
  sayP (32 :: (a ++ (cs " of " ++ (b ++ (cs " in " ++ x.1)))))
def sayFailed (c : Colors) (l : List Tally) : M V := do
  if l = [] then return .none else
  let d ← shown (← rn "self.DIVIDER")
  let _ ← sayP (c.red ++ (d ++ c.reset))
  let _ ← sayP ((← countOf (V.list (l.map tallyV))) ++ cs " had failures:")
  eachP failedLine (inOrder l)
def sayTotals (c : Colors) (tries failures : Int) : M V := do
  let t ← numT tries
  let n ← countOf (← rn "self._stats")
  let _ ← sayP (t ++ (cs " test" ++ (plural tries ++ (cs " in " ++ (n ++ cs ".")))))
  let f ← (if failures ≠ 0 then do return cs " and " ++ (c.red ++ ((← numT failures) ++ (cs " failed" ++ c.reset))) else return [])
  let p ← numT (tries - failures)
  sayP (c.green ++ (p ++ (cs " passed" ++ (c.reset ++ (f ++ cs ".")))))
def sayEnd (c : Colors) (verbose : V) (failures skips : Int) : M V := do
  if failures ≠ 0 then
    let f ← numT failures
    let k ← (if skips ≠ 0 then do return cs " and " ++ (c.yellow ++ ((← numT skips) ++ (cs " skipped test" ++ (plural skips ++ c.reset)))) else return [])
    sayP (c.boldRed ++ (cs "***Test Failed*** " ++ (f ++ (cs " failure" ++ (plural failures ++ (c.reset ++ (k ++ cs ".")))))))
  else if verbose.truth = true then sayP (c.boldGreen ++ (cs "Test passed." ++ c.reset)) else return .none
def summarize (verbose : V) : M V := do
  let verbose ← (if verbose = .none then rn "self._verbose" else return verbose)
  let l ← talliesOf (← dictM (← rn "self._stats"))
  if (l.all fun x => decide (x.2.1 ≤ x.2.2.1)) = false then raise (builtinX "AssertionError" []) else
  let tries := (l.map (·.2.2.1)).sum
  let failures := (l.map (·.2.1)).sum
  let skips := (l.map (·.2.2.2)).sum
  let c ← colorsM
  let _ ← (if verbose.truth = true then sayNone (l.filter fun x => x.2.2.1 = 0) else return .none)
  let _ ← (if verbose.truth = true then sayPassed c (l.filter fun x => x.2.2.1 ≠ 0 ∧ x.2.1 = 0) else return .none)
  let _ ← sayFailed c (l.filter fun x => x.2.2.1 ≠ 0 ∧ x.2.1 ≠ 0)
  let _ ← (if verbose.truth = true then sayTotals c tries failures else return .none)
  let _ ← sayEnd c verbose failures skips
  call "TestResults" [.int failures, .int tries] [(cs "skipped", .int skips)]
def summarizeA (verbose : Option V) : M V := summarize (dflt verbose .none)
end PyLean.TextLibs.Pdb.Out.Dt
