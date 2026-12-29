import PyLean.TextLibs.Fi.Demo
import PyLean.TextLibs.Fi.WrongHooks

/-! Lib/fileinput.py: the laws of Fi/Init.lean, Fi/Read.lean and Fi/Demo.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### __init__ -/
def InitL (p : Kinds × V × InArgs → M V) : Prop := Obeys InitAt p
theorem init_wrong {p : Kinds × V × InArgs → M V} (a w) (d : look [] (p a w s0) ≠ look [] (initM a w s0)) : ¬InitL p := not_obeys (f := initM) (fun _ _ _ _ => init_iff) [] a w s0 d
/-- sys.argv is ['p', 'a'] and nothing warns; l comes first. -/
def nW (l : List (String × A) := []) (r : List (String × List A) := []) : World := slW (l ++ [("argv", .ok (listV [st "p", st "a"])), ("flags", o 5), ("warn_default_encoding", no)]) (r ++ [("isinstance", [no]), ("callable", [yes]), ("os.fspath", [.ok (st "q")]), ("import", [o 6]), ("tuple", [.ok (V.list [st "t"])])])
def the (c : InArgs := {}) : Kinds × V × InArgs := (k0, me1, c)
/-- The function with other arguments -/
def with_ (g : InArgs → InArgs) (a : Kinds × V × InArgs) : M V := initM (a.1, a.2.1, g a.2.2)
/-- All of sys.argv -/
theorem init_wrong1 : ¬InitL (fun a => do initM (a.1, a.2.1, { a.2.2 with files := some (← match a.2.2.files with | none => readP (cls "sys") "argv" | some f => return f) })) := init_wrong the (nW) (by decide +kernel)
def noDash (a : Kinds × V × InArgs) : M V := reArg "setattr" (fun l => match l with | [o, n, v] => if n = st "_files" ∧ v = V.list [st "-"] then [o, n, .nil] else l | l => l) (initM a)
/-- No '-' for an empty list -/
theorem init_wrong2 : ¬InitL noDash := init_wrong (the { files := some .nil }) (nW) (by decide +kernel)
/-- A text is iterated over. -/
theorem init_wrong3 : ¬InitL (with_ fun c => match c.files with | some (.str t) => { c with files := some (V.list (t.map fun x => .str [x])) } | _ => c) := init_wrong (the { files := some (st "ab") }) (nW) (by decide +kernel)
/-- An object with a path is given as it is. -/
theorem init_wrong4 : ¬InitL (fun a => skip "os.fspath" (initM a)) := init_wrong (the { files := some (.obj 3) }) (nW [] [("isinstance", [yes])]) (by decide +kernel)
/-- Other defaults: of backup, of the mode, of inplace, of errors -/
theorem init_wrong5 : ¬InitL (with_ fun c => { c with backup := some (dflt c.backup (st ".bak")) }) := init_wrong the (nW) (by decide +kernel)
theorem init_wrong6 : ¬InitL (with_ fun c => { c with mode := some (dflt c.mode (st "rb")) }) := init_wrong the (nW) (by decide +kernel)
theorem init_wrong7 : ¬InitL (with_ fun c => { c with inplace := some (dflt c.inplace .none) }) := init_wrong the (nW) (by decide +kernel)
theorem init_wrong8 : ¬InitL (with_ fun c => { c with errors := some (dflt c.errors (st "strict")) }) := init_wrong the (nW) (by decide +kernel)
/-- No warning -/
theorem init_wrong9 : ¬InitL (fun a => skip "warn" (skip "import" (initM a))) := init_wrong the (nW [("warn_default_encoding", yes)]) (by decide +kernel)
/-- The warning also with a hook -/
theorem init_wrong10 : ¬InitL (fun a => do let r ← initM a; if a.2.2.encoding = none then do let _ ← meth (.obj 6) "warn" []; return r else return r) := init_wrong (the { hook := some (.obj 7) }) (nW [("warn_default_encoding", yes)]) (by decide +kernel)
/-- Another mode passes; the mode 'rb' is written as 'w'; a hook passes with inplace; a hook that cannot be called passes. -/
theorem init_wrong11 : ¬InitL (fun a => passes "ValueError" (initM a)) := init_wrong (the { mode := some (st "w") }) (nW) (by decide +kernel)
theorem init_wrong12 : ¬InitL (fun a => reArg "setattr" (fun l => match l with | [o, n, _] => if n = st "_write_mode" then [o, n, st "w"] else l | l => l) (initM a)) := init_wrong (the { mode := some (st "rb") }) (nW) (by decide +kernel)
theorem init_wrong13 : ¬InitL (fun a => passes "ValueError" (initM a)) := init_wrong (the { hook := some (.obj 7), inplace := some (.bool true) }) (nW) (by decide +kernel)
theorem init_wrong14 : ¬InitL (fun a => passes "ValueError" (initM a)) := init_wrong (the { hook := some (.obj 7) }) (nW [] [("callable", [no])]) (by decide +kernel)
/-- The checks come before the attributes. -/
theorem init_wrong15 : ¬InitL (fun a => if dflt a.2.2.mode (st "r") = st "w" then raise modeX else initM a) := init_wrong (the { mode := some (st "w") }) (nW) (by decide +kernel)
/-- The bytes of a name are the name, not its numbers. -/
theorem init_wrong16 : ¬InitL (with_ fun c => match c.files with | some v => if (rawIn v).isSome = true then { c with files := some (V.list [v]) } else c | none => c) := init_wrong (the { files := some (bytesV (cs "ab")) }) (nW) (by decide +kernel)
/-- 0.0 as inplace is true. -/
theorem init_wrong17 : ¬InitL (with_ fun c => { c with inplace := some (match c.inplace with | some v => if (fltOf v).isSome = true then .bool true else v | none => .bool false) }) := init_wrong (the { hook := some (.obj 7), inplace := some (fltV (.ofBits 0)) }) (nW) (by decide +kernel)

/-! ### _readline -/
def ReadlineML (p : V → M V) : Prop := Obeys ReadlineAt p
theorem readlineM_wrong {p : V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (readlineM a w s0)) : ¬ReadlineML p := not_obeys (f := readlineM) (fun _ _ _ _ => readline_iff) [] a w s0 d
/-- One name, "a", and one more; no encoding, no hook, not inplace -/
def rA : List (String × A) := [("_files", .ok (V.list [st "a", st "b"])), ("_mode", .ok (st "r")), ("_encoding", .ok .none), ("_errors", .ok (st "e")), ("_filename", .ok (st "a")), ("_inplace", no), ("_openhook", .ok .none), ("_file", o 13), ("_backup", .ok (st "")), ("_backupfilename", .ok (st "a.bak")),
  ("_write_mode", .ok (st "w")), ("st_mode", .ok (.int 33188)), ("O_CREAT", .ok (.int 64)), ("O_WRONLY", .ok (.int 1)), ("O_TRUNC", .ok (.int 512)), ("O_BINARY", oops "AttributeError"), ("stdin", o 30), ("buffer", o 31), ("stdout", o 32), ("_output", o 33)]
def rW (l : List (String × A) := []) (r : List (String × List A) := []) : World := slW (l ++ rA) (r ++ [("lineno", [.ok (.int 7)]), ("open", [o 20]), ("_readline", [.ok (st "x")]), ("os.fspath", [.ok (st "a")]), ("os.fstat", [o 21]), ("os.open", [.ok (.int 4)]), ("os.fdopen", [o 22]), ("fileno", [.ok (.int 3)])])
abbrev inp : List (String × A) := [("_inplace", yes)]
/-- An empty text at the end for the mode 'rb' too, and bytes for 'r' -/
theorem readlineM_wrong1 : ¬ReadlineML (fun o => swap (bytesV []) (st "") (readlineM o)) := readlineM_wrong me1 (rW [("_files", .ok .nil), ("_mode", .ok (st "rb"))]) (by decide +kernel)
theorem readlineM_wrong2 : ¬ReadlineML (fun o => swap (st "") (bytesV []) (readlineM o)) := readlineM_wrong me1 (rW [("_files", .ok .nil)]) (by decide +kernel)
/-- The name stays in _files; the lines of this file go on from the last one; the start is not set. -/
theorem readlineM_wrong3 : ¬ReadlineML (fun o => noSet "_files" (readlineM o)) := readlineM_wrong me1 (rW) (by decide +kernel)
theorem readlineM_wrong4 : ¬ReadlineML (fun o => noSet "_filelineno" (readlineM o)) := readlineM_wrong me1 (rW) (by decide +kernel)
theorem readlineM_wrong5 : ¬ReadlineML (fun o => noSet "_startlineno" (readlineM o)) := readlineM_wrong me1 (rW) (by decide +kernel)
/-- No "locale"; "locale" for a binary mode; errors are dropped. -/
theorem readlineM_wrong6 : ¬ReadlineML (fun o => altered (fun c => { c with kw := c.kw.map fun p => if p.2 = st "locale" then (p.1, .none) else p }) (readlineM o)) := readlineM_wrong me1 (rW) (by decide +kernel)
theorem readlineM_wrong7 : ¬ReadlineML (fun o => altered (fun c => { c with kw := c.kw.map fun p => if p.1 = cs "encoding" ∧ p.2 = .none then (p.1, st "locale") else p }) (readlineM o)) := readlineM_wrong me1 (rW [("_mode", .ok (st "rb"))]) (by decide +kernel)
theorem readlineM_wrong8 : ¬ReadlineML (fun o => noKw "open" (readlineM o)) := readlineM_wrong me1 (rW) (by decide +kernel)
/-- '-' is a file; the name stays '-'; sys.stdin itself in a binary mode; _isstdin stays False. -/
theorem readlineM_wrong9 : ¬ReadlineML (fun o => do let r ← readlineM o; let _ ← call "open" [st "-", st "r"]; return r) := readlineM_wrong me1 (rW [("_filename", .ok (st "-"))]) (by decide +kernel)
theorem readlineM_wrong10 : ¬ReadlineML (fun o => reArg "setattr" (fun l => match l with | [o, n, v] => if v = st "<stdin>" then [o, n, st "-"] else l | l => l) (readlineM o)) := readlineM_wrong me1 (rW [("_filename", .ok (st "-"))]) (by decide +kernel)
theorem readlineM_wrong11 : ¬ReadlineML (fun o => reArg "setattr" (fun l => match l with | [o, n, v] => if v = .obj 31 then [o, n, .obj 30] else l | l => l) (readlineM o)) := readlineM_wrong me1 (rW [("_filename", .ok (st "-")), ("_mode", .ok (st "rb"))]) (by decide +kernel)
theorem readlineM_wrong12 : ¬ReadlineML (fun o => reArg "setattr" (fun l => match l with | [o, n, v] => if n = st "_isstdin" ∧ v = .bool true then [o, n, .bool false] else l | l => l) (readlineM o)) := readlineM_wrong me1 (rW [("_filename", .ok (st "-"))]) (by decide +kernel)
/-- Another ending for the backup; the backup asked for is not used; an old one is not removed; the file is not renamed. -/
theorem readlineM_wrong13 : ¬ReadlineML (fun o => reArg "setattr" (fun l => match l with | [o, n, v] => if v = st "a.bak" then [o, n, st "a~"] else l | l => l) (readlineM o)) := readlineM_wrong me1 (rW inp) (by decide +kernel)
theorem readlineM_wrong14 : ¬ReadlineML (fun o => reArg "setattr" (fun l => match l with | [o, n, v] => if v = st "a.b" then [o, n, st "a.bak"] else l | l => l) (readlineM o)) := readlineM_wrong me1 (rW (("_backup", .ok (st ".b")) :: inp)) (by decide +kernel)
theorem readlineM_wrong15 : ¬ReadlineML (fun o => skip "os.unlink" (readlineM o)) := readlineM_wrong me1 (rW inp) (by decide +kernel)
theorem readlineM_wrong16 : ¬ReadlineML (fun o => skip "os.rename" (readlineM o)) := readlineM_wrong me1 (rW inp) (by decide +kernel)
/-- An OSError of the rename passes; one of unlink goes on; a ValueError of unlink passes; one of chmod goes on. -/
theorem readlineM_wrong17 : ¬ReadlineML (fun o => passes "OSError" (readlineM o)) := readlineM_wrong me1 (rW inp [("os.rename", [ose])]) (by decide +kernel)
theorem readlineM_wrong18 : ¬ReadlineML (fun o => do let r ← readlineM o; let _ ← call "os.unlink" [st "a.bak"]; return r) := readlineM_wrong me1 (rW inp [("os.unlink", [ose])]) (by decide +kernel)
theorem readlineM_wrong19 : ¬ReadlineML (fun o => passes "ValueError" (readlineM o)) := readlineM_wrong me1 (rW inp [("os.unlink", [oops "ValueError"])]) (by decide +kernel)
theorem readlineM_wrong20 : ¬ReadlineML (fun o => do let r ← readlineM o; let _ ← call "os.chmod" [st "a", .int 33188]; return r) := readlineM_wrong me1 (rW inp [("os.chmod", [ose])]) (by decide +kernel)
/-- An fstat() that raises goes on; the mode of the old file is lost; the flags have no O_TRUNC; O_BINARY is forgotten. -/
theorem readlineM_wrong21 : ¬ReadlineML (fun o => do let r ← readlineM o; let _ ← call "os.fstat" [.int 3]; return r) := readlineM_wrong me1 (rW inp [("os.fstat", [ose])]) (by decide +kernel)
theorem readlineM_wrong22 : ¬ReadlineML (fun o => reArg "os.open" (fun l => l.take 2) (readlineM o)) := readlineM_wrong me1 (rW inp) (by decide +kernel)
theorem readlineM_wrong23 : ¬ReadlineML (fun o => reArg "os.open" (fun l => match l with | [f, .int 577, p] => [f, .int 65, p] | l => l) (readlineM o)) := readlineM_wrong me1 (rW inp) (by decide +kernel)
theorem readlineM_wrong24 : ¬ReadlineML (fun o => reArg "os.open" (fun l => match l with | [f, .int 33345, p] => [f, .int 577, p] | l => l) (readlineM o)) := readlineM_wrong me1 (rW (("O_BINARY", .ok (.int 32768)) :: inp)) (by decide +kernel)
theorem readlineM_wrong25 : ¬ReadlineML (fun o => skip "os.chmod" (readlineM o)) := readlineM_wrong me1 (rW inp) (by decide +kernel)
/-- sys.stdout stays; the old one is not kept. -/
theorem readlineM_wrong26 : ¬ReadlineML (fun o => noSet "stdout" (readlineM o)) := readlineM_wrong me1 (rW inp) (by decide +kernel)
theorem readlineM_wrong27 : ¬ReadlineML (fun o => noSet "_savestdout" (readlineM o)) := readlineM_wrong me1 (rW inp) (by decide +kernel)
/-- The hook gets "locale" and errors when no encoding was given; it gets nothing when one was; it is not used. -/
theorem readlineM_wrong28 : ¬ReadlineML (fun o => altered (fun c => if c.fn = cs "()" ∧ c.args.head? = some (.obj 40) then { c with kw := kws [("encoding", st "locale"), ("errors", st "e")] } else c) (readlineM o)) := readlineM_wrong me1 (rW [("_openhook", .ok (.obj 40))]) (by decide +kernel)
theorem readlineM_wrong29 : ¬ReadlineML (fun o => altered (fun c => if c.fn = cs "()" ∧ c.args.head? = some (.obj 40) then { c with kw := [] } else c) (readlineM o)) := readlineM_wrong me1 (rW [("_openhook", .ok (.obj 40)), ("_encoding", .ok (st "utf-8"))]) (by decide +kernel)
theorem readlineM_wrong30 : ¬ReadlineML (fun o => do let _ ← readP o "_file"; readlineM o) := readlineM_wrong me1 (rW [("_openhook", .ok (.obj 40))]) (by decide +kernel)
/-- _readline is not bound anew; the readline of the file is called at once. -/
theorem readlineM_wrong31 : ¬ReadlineML (fun o => noSet "_readline" (readlineM o)) := readlineM_wrong me1 (rW) (by decide +kernel)
theorem readlineM_wrong32 : ¬ReadlineML (fun o => attrAs "readline" "_readline" (readlineM o)) := readlineM_wrong me1 (rW) (by decide +kernel)
/-- A file that is not there is passed over. -/
theorem readlineM_wrong33 : ¬ReadlineML (fun o => tryX (readlineM o) ["FileNotFoundError"] fun _ => return st "") := readlineM_wrong me1 (rW [] [("open", [.error (builtinX "FileNotFoundError" ["OSError"] [])])]) (by decide +kernel)

/-! ### _test -/
def DemoL (p : Kinds → Nat → World → S → Option (R V)) : Prop := ∀ k, LoopFrom (DemoAt k) .start (p k)
theorem demo_law : DemoL demo := fun _ => loop_from demo_iff _
theorem demo_wrong {p : Kinds → Nat → World → S → Option (R V)} (w) (d : (seen [] (p k0 4 w s0)).isSome = true ∧ (seen [] (demo k0 4 w s0)).isSome = true ∧ seen [] (p k0 4 w s0) ≠ seen [] (demo k0 4 w s0)) : ¬DemoL p := fun L =>
  loop_wrong (p := fun n _ => p k0 n) demo_iff [] 4 .start w s0 d (L k0)
/-- The options l and one line -/
def tW (l : List V := []) (line : V := st "x\r\n") (r : List (String × List A) := []) : World := slW [("argv", .ok (listV [st "p", st "f"]))]
  (r ++ [("import", [o 6]), ("getopt", [.ok (V.list [listV l, listV [st "f"]])]), ("input", [o 8]), ("iter", [o 9]), ("next", [.ok line, oops "StopIteration"]), ("lineno", [.ok (.int 3)]), ("filename", [.ok (st "f")]), ("filelineno", [.ok (.int 2)]), ("isfirstline", [yes])])
/-- The function with its calls seen otherwise -/
def again (f : Call → Call) (k : Kinds) (n : Nat) : World → S → Option (R V) := alteredN f (demo k) n
def argsAs (n : String) (g : List V → List V) (c : Call) : Call := if c.fn = cs n then { c with args := g c.args } else c
def kwAs (i b : V) (c : Call) : Call := if c.fn = cs "input" then { c with kw := kws [("inplace", i), ("backup", b)] } else c
theorem demo_wrong1 : ¬DemoL (again (argsAs "input" fun _ => [])) := demo_wrong (tW) (by decide +kernel)
/-- -i or -b is not known. -/
theorem demo_wrong2 : ¬DemoL (again (kwAs (.bool false) (.bool false))) := demo_wrong (tW [V.list [st "-i", st ""]]) (by decide +kernel)
theorem demo_wrong3 : ¬DemoL (again (kwAs (.bool false) (.bool false))) := demo_wrong (tW [V.list [st "-b", st ".x"]]) (by decide +kernel)
/-- backup is '' without -b. -/
theorem demo_wrong4 : ¬DemoL (again (kwAs (.bool false) (st ""))) := demo_wrong (tW) (by decide +kernel)
/-- '\r' stays; the '*' stands on each line; the last print is left out. -/
theorem demo_wrong5 : ¬DemoL (again (argsAs "print" fun l => if l = [st "3: f[2]* x"] then [st "3: f[2]* x\r"] else l)) := demo_wrong (tW) (by decide +kernel)
theorem demo_wrong6 : ¬DemoL (again (argsAs "print" fun l => if l = [st "3: f[2] x"] then [st "3: f[2]* x"] else l)) := demo_wrong (tW [] (st "x") [("isfirstline", [no])]) (by decide +kernel)
theorem demo_wrong7 : ¬DemoL (again (argsAs "print" fun l => if l = [st "3: f[2]"] then [] else l)) := demo_wrong (tW) (by decide +kernel)
/-- An OSError of the lines ends the loop only. -/
theorem demo_wrong8 : ¬DemoL (fun k n w s => (demo k n w s).map fun r => match r.1 with | .error _ => (.ok .none, r.2) | .ok _ => r) := demo_wrong (tW [] (st "x") [("next", [ose])]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi
