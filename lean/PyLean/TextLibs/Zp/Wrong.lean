import PyLean.TextLibs.Zp.Law

/-! Wrong functions for Lib/zipfile/_path/__init__.py, each refuted by one call in a small world, whose steps write what they get to a log; and the two laws that are false. -/

set_option linter.deprecated false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zp

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.UnicodeObj (unicodeRepr)
open PyLean.TextLibs.Wv (low self_ set_ lift within)

instance : DecidableEq (Kw T) := inferInstanceAs (DecidableEq (List (List Nat × List Nat)))
abbrev Lg := List (String × List T)
def tk {α : Type} (fail : List String) (n : String) (a : List T) (x : α) : M Lg α := fun s => (if fail.contains n = true then .error (.named "OSError" n) else .ok x, s ++ [(n, a)])
def wd (fail : List String := []) : PW Lg T where
  none := [78]
  zinit a k := do low (tk fail "zinit" (a ++ k.flatMap fun p => [p.1, p.2]) ()); set_ fun z => { z with mode := [114] }
  writestr n := low (tk fail "writestr" [n] ())
  zopen n m p := low (tk fail "zopen" [n, m, p] 5)
  impl := cs "pypy"
  pypy := (7, 3, 18)
  textEnc e n := tk fail "textenc" [e, [n.toNat]] (e ++ [33])
  wrap s e a k := tk fail "wrap" ([s] :: e :: a ++ k.flatMap fun p => [p.1, p.2]) 6
  enter s := tk fail "enter" [[s]] (s + 1)
  read s := tk fail "read" [[s]] [1, 2]
  exit s := tk fail "exit" [[s]] ()
  pure_ a := tk fail "pure" [a] [3]
  plib f := tk fail "plib" f.toList [4]
  pjoin o a := tk fail "pjoin" [o, a] [5]
  pattr o n := tk fail "pattr" [o, cs n] (cs n)
  pmatch o p := tk fail "pmatch" [o, p] true
  escape a := tk fail "escape" [a] (a ++ [33])
  trans s p := tk fail "trans" [s, p] (p ++ [36])
  compile p := tk fail "compile" [p] 9
  full f n := tk fail "full" [[f], n] (n.length == 2)
  relpath a b := tk fail "relpath" [a, b] [7]
  hash r a := tk fail "hash" [[r], a] 8
  clsName n := [80 + n]
def fa : Inf := ⟨some 0, cs "a/b", 0xA1FF0000⟩
def fc : Inf := ⟨some 1, cs "c/", 0⟩
def zc (c : Cls) (m : T := [114]) : Zip T := { cls := c, filename := some (cs "z"), mode := m, files := [fa, fc], names := [(cs "a/b", fa), (cs "c/", fc)] }
def sf : Zip T × Lg := (zc .fast, [])
def sc : Zip T × Lg := (zc .complete [119], [])
def sk : Zip T × Lg := ({ zc .fast with cnames := some [cs "k/"], cset := some [cs "k/"], saved := some ([[1]], []) }, [])
def sz : Zip T × Lg := (zc .zip, [])
/-- An archive with `a` and `a/b` -/
def sab : Zip T × Lg := ({ zc .fast with files := [⟨some 0, cs "a", 0⟩, fa] }, [])
local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))
local macro "no" h:term : term => `(absurd $h (by decide +kernel))
abbrev HT (α : Type) := H Lg T α
abbrev U1 {α : Type} (P : Zip T × Lg → HR Lg T α → Prop) (f : HT α) : Prop := Only (fun (_ : Unit) => P) fun _ => f

/-! ### Names -/

/-- `_ancestry`: without the path itself; the slash at the end stays; the path if it is only slashes. -/
theorem ancestry_wrong : ¬AncestrySpec parents ∧ ¬AncestrySpec (fun p => ancGo (p.length + 1) p) ∧ ¬AncestrySpec (fun p => if rsl p = [] then [p] else ancestry p) :=
  ⟨fun h => no (h (cs "a/b")), fun h => no (h (cs "a/")), fun h => no (h (cs "/"))⟩
/-- `_parents`: with the path itself; only the nearest; the farthest first. -/
theorem parents_wrong : ¬ParentsSpec ancestry ∧ ¬ParentsSpec (fun p => (parents p).take 1) ∧ ¬ParentsSpec (fun p => (parents p).reverse) :=
  ⟨fun h => no (h (cs "a")), fun h => no (h (cs "a/b/c")), fun h => no (h (cs "a/b/c"))⟩
/-- `_difference`: what is in both; each once; turned around. -/
theorem difference_wrong : ¬DifferenceSpec (fun m s => m.filter (· ∈ s)) ∧ ¬DifferenceSpec (fun m s => dedupe (difference m s)) ∧ ¬DifferenceSpec (fun m s => (difference m s).reverse) :=
  ⟨fun h => no (h.2.1 [1] [] [[1]] (by decide)), fun h => no (h.2.2 [1] [[1]] [] (by decide)), fun h => no (h.2.2 [1] [[2]] [] (by decide))⟩
/-- `_implied_dirs`: also directories that are names; without the slash; the farthest parent first; twice. -/
theorem implied_wrong : ¬ImpliedSpec (fun n => dedupe ((n.flatMap parents).map (· ++ [47]))) ∧ ¬ImpliedSpec (fun n => dedupe (difference (n.flatMap parents) n)) ∧ ¬ImpliedSpec (fun n => (implied n).reverse) ∧
    ¬ImpliedSpec (fun n => difference ((n.flatMap parents).map (· ++ [47])) n) :=
  ⟨fun h => absurd ((h [cs "a/", cs "a/b"]).1 (cs "a/")) (fun h => ((h.1 (by decide +kernel)).1) (by decide +kernel)),
   fun h => absurd (((h [cs "a/b"]).1 (cs "a")).1 (by decide +kernel)).2 (by rintro ⟨n, _, p, _, e⟩; have := congrArg List.getLast? e; simp at this; revert this; decide),
   fun h => no (h [cs "a/b/c"]).2, fun h => no (h [cs "a/b", cs "a/c"]).2⟩

/-! ### `InitializedState` -/

/-- `__init__`: nothing kept; kept only after `ZipFile.__init__`, so not if that raises; the keywords are lost. -/
theorem stateInit_wrong : ¬Only (StateInitSteps wd) (fun a => wd.zinit a.1 a.2) ∧ ¬Only (StateInitSteps (wd ["zinit"])) (fun a => do (wd ["zinit"]).zinit a.1 a.2; set_ fun z => { z with saved := some a }) ∧ ¬Only (StateInitSteps wd) (fun a => stateInit wd a.1 []) :=
  ⟨bad stateInit_only wd, ([[1]], []), sf, bad stateInit_only (wd ["zinit"]), ([[1]], []), sf, bad stateInit_only wd, ([[1]], [([2], [3])]), sf⟩
/-- `__getstate__`: nothing instead of the error; no keywords; the arguments are forgotten. -/
theorem getState_wrong : ¬GetStateSpec (U := Lg) (O := T) (fun s => (.ok (s.1.saved.getD ([], [])), s)) ∧ ¬GetStateSpec (U := Lg) (O := T) (do let r ← getState; return ([], r.2)) ∧
    ¬GetStateSpec (U := Lg) (O := T) (do let r ← getState; set_ (fun z => { z with saved := none }); return r) := ⟨fun h => no (h sf), fun h => no (h sk), fun h => no (h sk)⟩
/-- `__setstate__`: the arguments are kept, as `__init__` does; the keywords are lost; nothing is done. -/
theorem setState_wrong : ¬Only (SetStateSteps wd) (fun a => stateInit wd a.1 a.2) ∧ ¬Only (SetStateSteps wd) (fun a => setState wd (a.1, [])) ∧ ¬Only (SetStateSteps wd) (fun _ => pure ()) :=
  ⟨bad setState_only wd, ([[1]], []), sf, bad setState_only wd, ([[1]], [([2], [3])]), sf, bad setState_only wd, ([[1]], []), sf⟩

/-! ### `CompleteDirs` and `FastLookup` -/

abbrev NS3 := NamesSpec (U := Lg) (O := T)
/-- `CompleteDirs.namelist`: without the implied directories; those first; kept. -/
theorem cNames_wrong : ¬NS3 zfNames fNamesProp fNames ∧ ¬NS3 (do let n ← zfNames; return implied n ++ n) fNamesProp fNames ∧ ¬NS3 fNamesProp fNamesProp fNames :=
  ⟨fun h => no (h.1 sc), fun h => no (h.1 sc), fun h => no (h.1 sc)⟩
/-- `_namelist` and `FastLookup.namelist`: not kept; made anew although it is kept; without the implied directories. -/
theorem fNames_wrong : ¬NS3 cNames cNames cNames ∧ ¬NS3 cNames (do let l ← cNames; set_ (fun z => { z with cnames := some l }); return l) fNames ∧ ¬NS3 cNames (do let l ← zfNames; set_ (fun z => { z with cnames := some l }); return l) fNames ∧
    ¬NS3 cNames fNamesProp cNames ∧ ¬NS3 cNames fNamesProp zfNames ∧ ¬NS3 cNames fNamesProp (do let _ ← fNamesProp; return []) :=
  ⟨fun h => no (h.2.1 sf), fun h => no (h.2.1 sk), fun h => no (h.2.1 sf), fun h => no (h.2.2 sf), fun h => no (h.2.2 sf), fun h => no (h.2.2 sf)⟩
abbrev SS3 := SetSpec (U := Lg) (O := T)
/-- `CompleteDirs._name_set`: of the names without the implied ones; not by the class of the object, so not kept; the set is kept. -/
theorem cSet_wrong : ¬SS3 (do return dedupe (← zfNames)) fSetProp fSet ∧ ¬SS3 (do return dedupe (← cNames)) fSetProp fSet ∧ ¬SS3 fSetProp fSetProp fSet := ⟨fun h => no (h.1 sc), fun h => no (h.1 sf), fun h => no (h.1 sf)⟩
/-- `_name_set_prop` and `FastLookup._name_set`: not kept; made anew although it is kept; the list of names is not kept with it. -/
theorem fSet_wrong : ¬SS3 cSet cSet cSet ∧ ¬SS3 cSet (do let l ← cSet; set_ (fun z => { z with cset := some l }); return l) fSet ∧ ¬SS3 cSet (do let z ← self_; let l ← fSetProp; set_ (fun y => { y with cnames := z.cnames }); return l) fSet ∧
    ¬SS3 cSet fSetProp cSet ∧ ¬SS3 cSet fSetProp names ∧ ¬SS3 cSet fSetProp (pure []) :=
  ⟨fun h => no (h.2.1 sf), fun h => no (h.2.1 ({ zc .fast with cset := some [cs "k/"] }, [])), fun h => no (h.2.1 sf), fun h => no (h.2.2 sf), fun h => no (h.2.2 sf), fun h => no (h.2.2 sf)⟩
/-- `resolve_dir`: always a slash; a slash also if the name is there as a file; never one. -/
theorem resolve_wrong : ¬Only (ResolveSteps (U := Lg) (O := T)) (fun n => do let _ ← nameSet; return n ++ [47]) ∧ ¬Only (ResolveSteps (U := Lg) (O := T)) (fun n => do let l ← nameSet; return if n ++ [47] ∈ l then n ++ [47] else n) ∧
    ¬Only (ResolveSteps (U := Lg) (O := T)) (fun n => do let _ ← nameSet; return n) := ⟨bad resolve_only, cs "x", sf, bad resolve_only, cs "a", sab, bad resolve_only, cs "a", sf⟩
/-- `getinfo`: no new entry for an implied directory; one for every name with a slash; one without the slash too; the set is always asked for. -/
theorem getInfo_wrong : ¬Only (GetInfoSteps (U := Lg) (O := T)) (fun n => do match (← self_).names.lookup n with | some i => return i | none => raise (noItem n)) ∧
    ¬Only (GetInfoSteps (U := Lg) (O := T)) (fun n => do match (← self_).names.lookup n with | some i => return i | none => if n.getLast? = some 47 then return { id := none, name := n } else raise (noItem n)) ∧
    ¬Only (GetInfoSteps (U := Lg) (O := T)) (fun n => do getInfo (← resolveDir n)) ∧ ¬Only (GetInfoSteps (U := Lg) (O := T)) (fun n => do let _ ← nameSet; getInfo n) :=
  ⟨bad getInfo_only, cs "a/", sf, bad getInfo_only, cs "x/", sf, bad getInfo_only, cs "a", sf, bad getInfo_only, cs "c/", sf⟩
/-- `make`: the class asked for also for an archive that is written; a `CompleteDirs` gets the class too; an archive is not taken itself. -/
theorem make_wrong : ¬Only (MakeSteps wd) (fun a => match a.2 with | .zip z => pure (true, if z.cls = .zip then { z with cls := a.1 } else z) | x => make wd a.1 x) ∧ ¬Only (MakeSteps wd) (fun a => match a.2 with | .zip z => pure (true, { z with cls := a.1 }) | x => make wd a.1 x) ∧
    ¬Only (MakeSteps wd) (fun a => do return (false, (← make wd a.1 a.2).2)) :=
  ⟨bad make_only wd, (.fast, .zip (zc .zip [119])), [], bad make_only wd, (.fast, .zip (zc .complete)), [], bad make_only wd, (.fast, .zip (zc .zip)), []⟩
/-- `inject`: every name is written; nothing is; the last one first. -/
theorem inject_wrong : ¬U1 (InjectSteps wd) (do writeAll wd (← names)) ∧ ¬U1 (InjectSteps wd) (do let _ ← names) ∧ ¬U1 (InjectSteps wd) (do writeAll wd (implied (← names)).reverse) :=
  ⟨bad inject_only wd, (), sz, bad inject_only wd, (), sz, bad inject_only wd, (), ({ zc .zip with files := [⟨none, cs "a/b/c", 0⟩] }, [])⟩

/-! ### `Path` -/

/-- `_extract_text_encoding`: the level 3 for an old PyPy; the first argument stays; the keyword `encoding` stays; both given is no error. -/
theorem extract_wrong : ¬Only (ExtractSteps wd) (fun a => extract { wd with impl := [] } a.1 a.2) ∧ ¬Only (ExtractSteps wd) (fun a => do let r ← extract wd a.1 a.2; return (r.1, a.1, r.2.2)) ∧ ¬Only (ExtractSteps wd) (fun a => do let r ← extract wd a.1 a.2; return (r.1, r.2.1, a.2)) ∧
    ¬Only (ExtractSteps wd) (fun a => extract wd a.1 (if a.1 = [] then a.2 else a.2.filter (·.1 ≠ cs "encoding"))) :=
  ⟨bad extract_only wd, ([], []), [], bad extract_only wd, ([[1]], []), [], bad extract_only wd, ([], [(cs "encoding", [1])]), [], bad extract_only wd, ([[1]], [(cs "encoding", [1])]), []⟩
/-- `__init__`: `CompleteDirs` instead of `FastLookup`; `at` is lost; a slash is taken away. -/
theorem init_wrong : ¬Only (InitSteps wd) (fun a => do return (← make wd .complete a.1, a.2)) ∧ ¬Only (InitSteps wd) (fun a => initP wd a.1 []) ∧ ¬Only (InitSteps wd) (fun a => initP wd a.1 (rsl a.2)) :=
  ⟨bad init_only wd, (.zip (zc .zip), []), [], bad init_only wd, (.zip (zc .zip), [97]), [], bad init_only wd, (.zip (zc .zip), cs "a/"), []⟩
/-- `_next`: another class of path; the text is lost; the class of the archive stays. -/
theorem next_wrong : ¬NextSpec (U := Lg) (O := T) (fun _ a => next wd 0 a) ∧ ¬NextSpec (U := Lg) (O := T) (fun c _ => next wd c []) ∧ ¬NextSpec (U := Lg) (O := T) (fun c a => pure ⟨c, a⟩) := ⟨fun h => no (h 1 [] sf), fun h => no (h 1 [97] sf), fun h => no (h 1 [] sz)⟩
/-- `__str__`: only `at`; a slash behind the name for the root; None for an archive without a name. -/
theorem str_wrong : ¬StrSpec (U := Lg) (O := T) (fun a => pure a) ∧ ¬StrSpec (U := Lg) (O := T) (fun a => do return joinT ((← self_).filename.getD (cs ":zipfile:")) [a]) ∧ ¬StrSpec (U := Lg) (O := T) (fun a => do return strOf { (← self_) with filename := some ((← self_).filename.getD (cs "None")) } a) :=
  ⟨fun h => no (h [97] sf), fun h => no (h [] sf), fun h => no (h [] ({ zc .fast with filename := none }, []))⟩
/-- `__repr__`: always `Path`; `at` without quotes; the text of the path. -/
theorem repr_wrong : ¬ReprSpec wd (fun p => reprP wd { p with cls := 0 }) ∧ ¬ReprSpec wd (fun p => do return wd.clsName p.cls ++ cs "('z', " ++ p.at_ ++ cs ")") ∧ ¬ReprSpec wd (fun p => do return wd.clsName p.cls ++ cs "(" ++ unicodeRepr (← strP p.at_) ++ cs ")") :=
  ⟨fun h => no (h ⟨1, []⟩ sf), fun h => no (h ⟨1, [97]⟩ sf), fun h => no (h ⟨1, [97]⟩ sf)⟩
/-- `__eq__`: False for another class; the archive is not looked at; `at` is not. -/
theorem eq_wrong : ¬EqSpec (fun s o => some (decide (s = o))) ∧ ¬EqSpec (fun s o => eqP { s with root := 0 } { o with root := 0 }) ∧ ¬EqSpec (fun s o => eqP { s with at_ := [] } { o with at_ := [] }) := by
  refine ⟨fun h => no (h.1 ⟨0, 0, []⟩ ⟨1, 0, []⟩ (by decide)), fun h => ?_, fun h => ?_⟩
  · obtain ⟨b, h1, h2⟩ := h.2 ⟨0, 0, []⟩ ⟨0, 1, []⟩ rfl
    have : b = true := (Option.some.inj h1).symm.trans (by decide); exact no (h2.1 this)
  · obtain ⟨b, h1, h2⟩ := h.2 ⟨0, 0, []⟩ ⟨0, 0, [1]⟩ rfl
    have : b = true := (Option.some.inj h1).symm.trans (by decide); exact no (h2.1 this)
/-- `__hash__`: only of `at`; only of the archive; with the class. -/
theorem hash_wrong : ¬HashSpec wd (fun s => wd.hash 0 s.at_) ∧ ¬HashSpec wd (fun s => wd.hash s.root []) ∧ ¬HashSpec wd (fun s => wd.hash s.root (s.cls :: s.at_)) :=
  ⟨fun h => no (congrFun (h ⟨1, 1, [1]⟩) []), fun h => no (congrFun (h ⟨1, 1, [1]⟩) []), fun h => no (congrFun (h ⟨1, 1, [1]⟩) [])⟩
/-- `is_dir`: not the root; a slash anywhere; what is no slash at the end. -/
theorem isDir_wrong : ¬IsDirSpec (fun a => a.getLast? = some 47) ∧ ¬IsDirSpec (fun a => a = [] || a.contains 47) ∧ ¬IsDirSpec (fun a => !isDir a) :=
  ⟨fun h => no ((h []).2 (Or.inl rfl)), fun h => absurd ((h (cs "a/b")).1 (by decide +kernel)) (fun h => no ((isDir_proven _).2 h)), fun h => no ((h []).2 (Or.inl rfl))⟩
/-- `exists`: only names without the implied ones; with or without the slash; always for the root. -/
theorem exists_wrong : ¬Only (ExistsSteps (U := Lg) (O := T)) (fun a => do let _ ← nameSet; return decide (a ∈ (← zfNames))) ∧ ¬Only (ExistsSteps (U := Lg) (O := T)) (fun a => do exists_ (← resolveDir a)) ∧ ¬Only (ExistsSteps (U := Lg) (O := T)) (fun a => do return (← exists_ a) || decide (a = [])) :=
  ⟨bad exists_only, cs "a/", sf, bad exists_only, cs "a", sf, bad exists_only, [], sf⟩
/-- `is_file`: also if it is not there; also a directory; never. -/
theorem isFile_wrong : ¬Only (IsFileSteps (U := Lg) (O := T)) (fun a => do let _ ← nameSet; return !isDir a) ∧ ¬Only (IsFileSteps (U := Lg) (O := T)) exists_ ∧ ¬Only (IsFileSteps (U := Lg) (O := T)) (fun a => do let _ ← exists_ a; return false) :=
  ⟨bad isFile_only, cs "x", sf, bad isFile_only, cs "c/", sf, bad isFile_only, cs "a/b", sf⟩
abbrev OpArgs := T × T × List T × T × Kw T
def op_ (W : PW Lg T) (a : OpArgs) : HT Nat := openP W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
/-- `open`: the whole mode for the archive; the password is lost; arguments with b are no error; they are refused before the member is opened; the wrapper gets no arguments; a missing file is left to the archive; a missing one is looked for to write too. -/
theorem open_wrong : ¬Only (OpenSteps wd) (op_ { wd with zopen := fun n _ p => wd.zopen n (cs "rb") p }) ∧ ¬Only (OpenSteps wd) (fun a => op_ wd (a.1, a.2.1, a.2.2.1, [78], a.2.2.2.2)) ∧ ¬Only (OpenSteps wd) (fun a => op_ wd (a.1, a.2.1, if 98 ∈ a.2.1 then [] else a.2.2.1, a.2.2.2)) ∧
    ¬Only (OpenSteps wd) (fun a => if 98 ∈ a.2.1 ∧ a.2.2.1 ≠ [] then raise (.valueError "encoding args invalid for binary operation") else op_ wd a) ∧ ¬Only (OpenSteps wd) (op_ { wd with wrap := fun s e _ k => wd.wrap s e [] k }) ∧
    ¬Only (OpenSteps wd) (fun a => do let s ← wd.zopen a.1 (a.2.1.take 1) a.2.2.2.1; return s) ∧ ¬Only (OpenSteps wd) (fun a => do if (← exists_ a.1) = true then op_ wd a else raise (.named "FileNotFoundError" (str (← strP a.1)))) :=
  ⟨bad open_only wd, (cs "a/b", cs "rb", [], [78], []), sf, bad open_only wd, (cs "a/b", cs "rb", [], [1], []), sf, bad open_only wd, (cs "a/b", cs "rb", [[1]], [78], []), sf, bad open_only wd, (cs "a/b", cs "rb", [[1]], [78], []), sf,
   bad open_only wd, (cs "a/b", cs "r", [[1], [2]], [78], []), sf, bad open_only wd, (cs "x", cs "rb", [], [78], []), sf, bad open_only wd, (cs "x", cs "wb", [], [78], []), sc⟩
/-- `filename`: without `at`; the archive's name not made a path; not for the root. -/
theorem filename_wrong : ¬Only (FilenameSteps wd) (fun _ => do low (wd.plib (← self_).filename)) ∧ ¬Only (FilenameSteps wd) (fun a => do low (wd.pjoin ((← self_).filename.getD []) a)) ∧ ¬Only (FilenameSteps wd) (fun a => if a = [] then do low (wd.plib (← self_).filename) else filenameP wd a) :=
  ⟨bad filename_only wd, [97], sf, bad filename_only wd, [97], sf, bad filename_only wd, [], sf⟩
/-- `_base`: always `filename`; never; a directory without its slash. -/
theorem base_wrong : ¬Only (BaseSteps wd) (filenameP wd) ∧ ¬Only (BaseSteps wd) (fun a => low (wd.pure_ a)) ∧ ¬Only (BaseSteps wd) (fun a => base wd (rsl a)) := ⟨bad base_only wd, [97], sf, bad base_only wd, [], sf, bad base_only wd, cs "a/", sf⟩
/-- Of `name`, `suffix`, `suffixes` and `stem` each: the attribute of another; of `filename` always; the base without its attribute. -/
theorem attrs_wrong : let ask (n : String) (b : T → HT T) (a : T) : HT T := do low (wd.pattr (← b a) n)
    (¬AttrsSpec wd (stemP wd) (suffixP wd) (suffixesP wd) (stemP wd) ∧ ¬AttrsSpec wd (ask "name" (filenameP wd)) (suffixP wd) (suffixesP wd) (stemP wd) ∧ ¬AttrsSpec wd (base wd) (suffixP wd) (suffixesP wd) (stemP wd)) ∧
    (¬AttrsSpec wd (nameP wd) (suffixesP wd) (suffixesP wd) (stemP wd) ∧ ¬AttrsSpec wd (nameP wd) (ask "suffix" (filenameP wd)) (suffixesP wd) (stemP wd) ∧ ¬AttrsSpec wd (nameP wd) (base wd) (suffixesP wd) (stemP wd)) ∧
    (¬AttrsSpec wd (nameP wd) (suffixP wd) (suffixP wd) (stemP wd) ∧ ¬AttrsSpec wd (nameP wd) (suffixP wd) (ask "suffixes" (filenameP wd)) (stemP wd) ∧ ¬AttrsSpec wd (nameP wd) (suffixP wd) (base wd) (stemP wd)) ∧
    ¬AttrsSpec wd (nameP wd) (suffixP wd) (suffixesP wd) (nameP wd) ∧ ¬AttrsSpec wd (nameP wd) (suffixP wd) (suffixesP wd) (ask "stem" (filenameP wd)) ∧ ¬AttrsSpec wd (nameP wd) (suffixP wd) (suffixesP wd) (base wd) := by
  have h := attrs_proven wd
  refine ⟨⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩, ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩, ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
  · exact (bad h.1, [97], sf) h'.1
  · exact (bad h.1, [97], sf) h'.1
  · exact (bad h.1, [97], sf) h'.1
  · exact (bad h.2.1, [97], sf) h'.2.1
  · exact (bad h.2.1, [97], sf) h'.2.1
  · exact (bad h.2.1, [97], sf) h'.2.1
  · exact (bad h.2.2.1, [97], sf) h'.2.2.1
  · exact (bad h.2.2.1, [97], sf) h'.2.2.1
  · exact (bad h.2.2.1, [97], sf) h'.2.2.1
  · exact (bad h.2.2.2, [97], sf) h'.2.2.2
  · exact (bad h.2.2.2, [97], sf) h'.2.2.2
  · exact (bad h.2.2.2, [97], sf) h'.2.2.2
/-- `with`: the stream is not closed; not after an exception; what is read is the stream itself, not what `__enter__` gives. -/
theorem with_wrong : ¬Only (WithSteps wd) (withRead { wd with exit := fun _ => pure () }) ∧ ¬Only (WithSteps (wd ["read"])) (fun f => do let v ← wd.enter f; let r ← (wd ["read"]).read v; wd.exit f; return r) ∧ ¬Only (WithSteps wd) (fun f => do let _ ← wd.enter f; finallyX (wd.read f) (wd.exit f)) :=
  ⟨bad with_only wd, 5, [], bad with_only (wd ["read"]), 5, [], bad with_only wd, 5, []⟩
def rt (W : PW Lg T) (a : T × List T × Kw T) : HT T := readText W a.1 a.2.1 a.2.2
/-- `read_text`: the encoding is lost; `pwd` stays with the wrapper's arguments; `mode` is taken for the mode; in binary mode. -/
theorem readText_wrong : ¬Only (ReadTextSteps wd) (fun a => rt wd (a.1, [], a.2.2)) ∧ ¬Only (ReadTextSteps wd) (fun a => do let r ← low (extract wd a.2.1 a.2.2); let s ← openP wd a.1 (cs "r") (r.1 :: r.2.1) [78] r.2.2; low (withRead wd s)) ∧
    ¬Only (ReadTextSteps wd) (fun a => rt wd (a.1, a.2.1, a.2.2.filter (·.1 ≠ cs "mode"))) ∧ ¬Only (ReadTextSteps wd) (fun a => readBytes wd a.1) :=
  ⟨bad readText_only wd, (cs "a/b", [[1]], []), sf, bad readText_only wd, (cs "a/b", [], [(cs "pwd", [1])]), sf, bad readText_only wd, (cs "a/b", [], [(cs "mode", [1])]), sf, bad readText_only wd, (cs "a/b", [], []), sf⟩
/-- `read_bytes`: as text; the stream is not closed; the member is opened in a writing mode. -/
theorem readBytes_wrong : ¬Only (ReadBytesSteps wd) (fun a => rt wd (a, [], [])) ∧ ¬Only (ReadBytesSteps wd) (readBytes { wd with exit := fun _ => pure () }) ∧ ¬Only (ReadBytesSteps wd) (fun a => do let s ← openP wd a (cs "wb") [] [78] []; low (withRead wd s)) :=
  ⟨bad readBytes_only wd, cs "a/b", sf, bad readBytes_only wd, cs "a/b", sf, bad readBytes_only wd, cs "a/b", sf⟩
/-- `_is_child`: all below, not only one level; a directory is no child, as its slash stays; the other way round. -/
theorem isChild_wrong : ¬IsChildSpec (fun a p => a.isPrefixOf p) ∧ ¬IsChildSpec (fun a p => dirnameT p = rsl a) ∧ ¬IsChildSpec (fun a p => isChild p a) :=
  ⟨fun h => no ((h [] (cs "a/b")).1 (by decide +kernel)), fun h => no ((h [] (cs "a/")).2 (by decide +kernel)), fun h => no ((h [] (cs "a")).2 (by decide +kernel))⟩
/-- `iterdir`: a file gives an empty list; everything below; without the implied directories; another class of path. -/
theorem iterdir_wrong : ¬IterdirSpec (U := Lg) (O := T) (fun p => if isDir p.at_ = false then pure [] else iterdir wd p) ∧ ¬IterdirSpec (U := Lg) (O := T) (fun p => if isDir p.at_ = false then iterdir wd p else do return ((← names).filter (p.at_.isPrefixOf ·)).map (⟨p.cls, ·⟩)) ∧
    ¬IterdirSpec (U := Lg) (O := T) (fun p => if isDir p.at_ = false then iterdir wd p else do let _ ← names; children wd p.cls p.at_ (← zfNames)) ∧ ¬IterdirSpec (U := Lg) (O := T) (fun p => iterdir wd { p with cls := 0 }) :=
  ⟨fun h => no (h ⟨1, [97]⟩ sf), fun h => no (h ⟨1, []⟩ sf), fun h => no (h ⟨1, []⟩ sf), fun h => no (h ⟨1, []⟩ sf)⟩
/-- `match`: of the file name; without the slash; always True. -/
theorem match_wrong : ¬Only (MatchSteps wd) (fun a => do low (wd.pmatch (← filenameP wd a.1) a.2)) ∧ ¬Only (MatchSteps wd) (fun a => matchP wd (rsl a.1) a.2) ∧ ¬Only (MatchSteps wd) (fun _ => pure true) :=
  ⟨bad match_only wd, ([97], [98]), sf, bad match_only wd, (cs "a/", [98]), sf, bad match_only wd, ([97], [98]), sf⟩
/-- `is_symlink`: False for what is not there; the low bits; always False. -/
theorem link_wrong : ¬Only (LinkSteps (U := Lg) (O := T)) (fun a => do match (← self_).names.lookup a with | some i => return isLink i.attr | none => return false) ∧ ¬Only (LinkSteps (U := Lg) (O := T)) (fun a => do return isLink ((← getInfo a).attr <<< 16)) ∧ ¬Only (LinkSteps (U := Lg) (O := T)) (fun a => do let _ ← getInfo a; return false) :=
  ⟨bad link_only, [], sf, bad link_only, cs "a/b", sf, bad link_only, cs "a/b", sf⟩
def gl (W : PW Lg T) (a : Pth × T) : HT (List Pth) := glob W a.1 a.2
/-- `glob`: `at` is not escaped; the pattern alone; an empty pattern matches; only the first match. -/
theorem glob_wrong : ¬Only (GlobSteps wd) (gl { wd with escape := pure }) ∧ ¬Only (GlobSteps wd) (gl { wd with compile := fun p => wd.compile (p.drop 2) }) ∧ ¬Only (GlobSteps wd) (fun a => if a.2 = [] then pure [] else gl wd a) ∧ ¬Only (GlobSteps wd) (fun a => do return (← gl wd a).take 1) :=
  ⟨bad glob_only wd, (⟨0, [97]⟩, [98]), sf, bad glob_only wd, (⟨0, [97]⟩, [98]), sf, bad glob_only wd, (⟨0, [97]⟩, []), sf, bad glob_only wd, (⟨0, [97]⟩, [98]), sf⟩
/-- `rglob`: as `glob`; one star; an empty pattern is refused. -/
theorem rglob_wrong : ¬RglobSpec wd (glob wd) ∧ ¬RglobSpec wd (fun p t => glob wd p (42 :: 47 :: t)) ∧ ¬RglobSpec wd (fun p t => if t = [] then glob wd p [] else rglob wd p t) :=
  ⟨fun h => no (congrFun (h ⟨0, []⟩ [97]) sf), fun h => no (congrFun (h ⟨0, []⟩ [97]) sf), fun h => no (congrFun (h ⟨0, []⟩ []) sf)⟩
def jn (a : Pth × List T) : HT Pth := joinpath wd a.1 a.2
/-- `joinpath`: no slash for a directory; only the first part; the class is lost. -/
theorem join_wrong : ¬Only (JoinSteps (U := Lg) (O := T)) (fun a => do let _ ← nameSet; next wd a.1.cls (joinT a.1.at_ a.2)) ∧ ¬Only (JoinSteps (U := Lg) (O := T)) (fun a => jn (a.1, a.2.take 1)) ∧ ¬Only (JoinSteps (U := Lg) (O := T)) (fun a => jn ({ a.1 with cls := 0 }, a.2)) :=
  ⟨bad join_only wd, (⟨1, []⟩, [cs "a"]), sf, bad join_only wd, (⟨1, []⟩, [cs "a", cs "b"]), sf, bad join_only wd, (⟨1, []⟩, [cs "a"]), sf⟩
def rl (a : T × Option (Zip T) × Pth × List T) : HT (T × Option (Zip T)) := relativeTo wd a.1 a.2.1 a.2.2.1 a.2.2.2
/-- `relative_to`: the other way round; `extra` is lost; only the `at`s; another archive is taken for this one. -/
theorem rel_wrong : ¬Only (RelSteps wd) (fun a => relativeTo { wd with relpath := fun x y => wd.relpath y x } a.1 a.2.1 a.2.2.1 a.2.2.2) ∧ ¬Only (RelSteps wd) (fun a => rl (a.1, a.2.1, a.2.2.1, [])) ∧ ¬Only (RelSteps wd) (fun a => do let _ ← nameSet; return (← low (wd.relpath a.1 (joinT a.2.2.1.at_ a.2.2.2)), none)) ∧
    ¬Only (RelSteps wd) (fun a => rl (a.1, none, a.2.2)) :=
  ⟨bad rel_only wd, (cs "a/b", none, ⟨0, []⟩, []), sf, bad rel_only wd, (cs "a/b", none, ⟨0, []⟩, [cs "c"]), sf, bad rel_only wd, (cs "a/b", none, ⟨0, []⟩, []), sf, bad rel_only wd, (cs "a/b", some (zc .complete), ⟨0, []⟩, []), sf⟩
/-- `parent`: without the slash at the end; of a directory the directory itself; the root for the root. -/
theorem parent_wrong : ¬Only (ParentSteps wd) (fun p => do if p.at_ = [] then parent wd p else return .inr (← next wd p.cls (dirnameT (rsl p.at_)))) ∧ ¬Only (ParentSteps wd) (fun p => do if p.at_ = [] then parent wd p else return .inr (← next wd p.cls (dirnameT p.at_ ++ [47]))) ∧
    ¬Only (ParentSteps wd) (fun p => do if p.at_ = [] then return .inr p else parent wd p) :=
  ⟨bad parent_only wd, ⟨0, cs "a/b"⟩, sf, bad parent_only wd, ⟨0, cs "a/b/"⟩, sf, bad parent_only wd, ⟨0, []⟩, sf⟩

/-! ### Laws -/

theorem part_a : Part [97] := ⟨by decide, by decide⟩
theorem part_b : Part [98] := ⟨by decide, by decide⟩
/-- The archive with the one file `a/b` -/
def La : List Nm := [⟨[[97]], [98], false⟩]
def za : Zip T := { cls := .complete, files := [fa] }
theorem la_clean : ∀ n ∈ La, n.Clean := by intro n hn; rw [List.mem_singleton.1 hn]; exact ⟨fun y hy => by rw [List.mem_singleton.1 hy]; exact part_a, part_b⟩
theorem za_good : Good La za := ⟨by decide, by decide +kernel, Or.inl rfl, Or.inl rfl⟩
theorem one_a : ∀ y ∈ ([[97]] : List T), Part y := fun y hy => by rw [List.mem_singleton.1 hy]; exact part_a
/-- `exists` without the implied directories; `exists` with a slash put behind. -/
theorem existsLaw_wrong : ¬ExistsLaw (U := Lg) (O := T) (fun a => do return decide (a ∈ (← zfNames))) ∧ ¬ExistsLaw (U := Lg) (O := T) (fun a => do exists_ (← resolveDir a)) := by
  constructor
  · intro h
    obtain ⟨b, z', _, h1, h2⟩ := (h La za [] la_clean za_good).1 [[97]] (by decide) one_a
    have h3 := h2.2 (Or.inr ⟨_, List.mem_singleton.2 rfl, Or.inl List.prefix_rfl⟩); subst h3
    have h4 : ((do return decide (dirText [[97]] ∈ (← zfNames)) : HT Bool) (za, [])).1 = .ok true := congrArg Prod.fst h1
    exact absurd h4 (by decide +kernel)
  · intro h
    obtain ⟨b, z', _, h1, h2⟩ := (h La za [] la_clean za_good).2 [] [97] (by simp) part_a
    have h3 : b = true := by
      have h4 := congrArg Prod.fst h1
      cases b with
      | true => rfl
      | false =>
        have h5 : ((do exists_ (← resolveDir (dirText [] ++ [97])) : HT Bool) (za, [])).1 = .ok false := h4
        exact absurd h5 (by decide +kernel)
    obtain ⟨n, hn, _, h5⟩ := h2.1 h3
    rw [List.mem_singleton.1 hn] at h5; exact absurd h5 (by decide)
/-- `iterdir` without the implied directories: the directory `a` of `a/b` is missing. -/
theorem iterdirLaw_wrong : ¬IterdirLaw (U := Lg) (O := T) (fun p => do children wd p.cls p.at_ (← zfNames)) := by
  intro h
  obtain ⟨l, z', _, h1, h2, _⟩ := h La za [] 0 [] la_clean za_good (by simp)
  have h3 := (h2 ⟨0, dirText [[97]]⟩).2 ⟨[97], part_a, Or.inl ⟨Or.inr ⟨_, List.mem_singleton.2 rfl, Or.inl List.prefix_rfl⟩, rfl⟩⟩
  have h4 : (.ok [] : Except PyExc (List Pth)) = .ok l := (by decide +kernel : (.ok [] : Except PyExc (List Pth)) = ((do children wd 0 (dirText []) (← zfNames) : HT (List Pth)) (za, [])).1).trans (congrArg Prod.fst h1)
  rw [← Except.ok.inj h4] at h3; exact absurd h3 (by simp)
/-- `joinpath` without `resolve_dir`: `a` stays a file. -/
theorem joinLaw_wrong : ¬JoinLaw (U := Lg) (O := T) (fun p l => next wd p.cls (joinT p.at_ l)) isDir (parent wd) := by
  intro h
  obtain ⟨t, z', _, h1, h2, _⟩ := h La za [] 0 [] [] [97] la_clean za_good (by simp) (by simp) part_a
  have h3 : (.ok ⟨0, [97]⟩ : Except PyExc Pth) = .ok ⟨0, t⟩ := (by decide +kernel : (.ok ⟨0, [97]⟩ : Except PyExc Pth) = ((next wd 0 (joinT (dirText []) ([] ++ [[97]])) : HT Pth) (za, [])).1).trans (congrArg Prod.fst h1)
  have h4 : t = [97] := (congrArg Pth.at_ (Except.ok.inj h3)).symm; subst h4
  rcases h2 with ⟨_, _, h5, _⟩ | ⟨h5, _⟩
  · exact absurd h5 (by decide)
  · refine h5 ⟨Or.inr ⟨_, List.mem_singleton.2 rfl, Or.inl List.prefix_rfl⟩, ?_⟩
    rintro ⟨n, hn, _, h6⟩; rw [List.mem_singleton.1 hn] at h6; exact absurd h6 (by decide)
/-- The root is not in the set of names, so `exists()` is False for it. -/
theorem rootExists_not : ¬RootExists (U := Lg) (O := T) exists_ := by
  intro h
  obtain ⟨_, z', h1⟩ := h La za [] la_clean za_good
  have h2 : (exists_ [] (za, ([] : Lg))).1 = .ok true := congrArg Prod.fst h1
  exact absurd h2 (by decide +kernel)
/-- `__setstate__` does not keep the arguments, so an object that was unpickled cannot be pickled again. -/
theorem pickle_not : ¬PickleLaw (U := Lg) (O := T) stateInit getState setState := by
  intro h
  obtain ⟨st, h1, h2⟩ := h { wd with zinit := fun _ _ => pure () } .fast [[1]] [] [] (fun _ _ _ => rfl) _ _ rfl
  exact absurd (h2 _ _ rfl) (by intro h3; cases h3)
end PyLean.TextLibs.Zp
