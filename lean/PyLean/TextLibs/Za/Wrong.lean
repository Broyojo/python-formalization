import PyLean.TextLibs.Za.Spec

/-! Functions that the statements about Lib/zipapp.py refute. -/

namespace PyLean.TextLibs.Za

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

local macro "bad" h:term "," a:term "," s:term : term => `(Only.wrong $h $a $s (by decide +kernel))

abbrev L := List (String × T)
/-- A step that writes to the log, and raises if its name is in `fail` -/
def stp {α : Type} (fail : List String) (n : String) (x : T) (a : α) : M L α := fun s => ((if fail.contains n = true then .error (.named "OSError" n) else .ok a), s ++ [(n, x)])
/-- A name that starts with `f` is a file object; `two` is what the first read gives, `has` what `__main__.py` is, `args` what is parsed. -/
def W0 (two : T := cs "PK") (has : Bool := false) (fail : List String := []) (src : Bool := false) (args : Args := ⟨cs "s", some (cs "t"), some (cs "py"), none, false, false⟩) (isf : Bool := true) : World L T T where
  isPath a := a.head? ≠ some 102
  file a := a
  noneA := cs "fNone"
  open_ a m := stp fail "open" (a ++ m) (60 :: a)
  close f := stp fail "close" f ()
  read f n := stp fail "read" (n.toNat :: f) two
  readline f := stp fail "readline" f (cs " py \n")
  write f b := stp fail "write" (f ++ b) ()
  copy a b := stp fail "copy" (a ++ b) ()
  encode t := stp fail "encode" t t
  decode t := stp fail "decode" t t
  mode a := stp fail "mode" a 420
  chmod a n := stp fail "chmod" (n :: a) ()
  hasattr a n := stp fail "hasattr" (a ++ n) (decide (a.head? = some 102))
  path a := stp fail "path" a a
  isFile a := stp fail "isfile" a (if a = cs "m" then has else src)
  exists_ a := stp fail "exists" a true
  child a n := stp fail "child" (a ++ n) (cs "m")
  suffix a n := stp fail "suffix" (a ++ n) (cs "s.pyz")
  tree a := stp fail "tree" a [cs "a", cs "b", cs "a"]
  rel a b := stp fail "rel" (a ++ b) a
  posix a := stp fail "posix" a a
  text a := stp fail "text" a a
  same a b := a == b
  isIdent t := t ≠ []
  zip f b := stp fail "zip" ((if b = true then 1 else 0) :: f) (cs "z")
  zwrite z p n := stp fail "zwrite" (z ++ p ++ n) ()
  zstr z n t := stp fail "zstr" (z ++ n ++ t) ()
  zclose z := stp fail "zclose" z ()
  parse d := stp fail "parse" (d.flatMap fun d => d.names.flatten) args
  ofT t := t
  isfileT t := stp fail "isfileT" t isf
  existsT t := stp fail "existsT" t true
  samefile a b := stp fail "samefile" (a ++ b) false
  print t := stp fail "print" t ()
def w : World L T T := W0
def wb : World L T T := W0 (fail := ["read"])

/-- A path stays open after an exception, or in any case; a file object is closed; the mode is always the same. -/
theorem maybe_wrong : ¬Only (MaybeSteps wb fun f => wb.read f 2) (fun a => do let f ← wb.open_ a.1 a.2; let x ← wb.read f 2; wb.close f; return x) ∧ ¬Only (MaybeSteps w fun f => w.read f 2) (fun a => do w.read (← w.open_ a.1 a.2) 2) ∧
    ¬Only (MaybeSteps w fun f => w.read f 2) (fun a => finallyX (w.read a.1 2) (w.close a.1)) ∧ ¬Only (MaybeSteps w fun f => w.read f 2) (fun a => maybeOpen w a.1 (cs "rb") fun f => w.read f 2) :=
  ⟨bad maybe_only wb _, (cs "a", cs "rb"), [], bad maybe_only w _, (cs "a", cs "rb"), [], bad maybe_only w _, (cs "f", cs "rb"), [], bad maybe_only w _, (cs "a", cs "wb"), []⟩
/-- An empty interpreter is written; no line end; the text is not encoded. -/
theorem prefix_wrong : ¬Only (PrefixSteps w) (fun a => match a.2 with | none => return () | some i => do w.write a.1 (cs "#!" ++ (← w.encode i) ++ cs "\n")) ∧ ¬Only (PrefixSteps w) (fun a => do w.write a.1 (cs "#!" ++ (← w.encode (a.2.getD [])))) ∧
    ¬Only (PrefixSteps w) (fun a => w.write a.1 (cs "#!" ++ a.2.getD [] ++ cs "\n")) := ⟨bad prefix_only w, (cs "f", some []), [], bad prefix_only w, (cs "f", some (cs "py")), [], bad prefix_only w, (cs "f", some (cs "py")), []⟩
def ws : World L T T := W0 (two := cs "#!")
/-- The first two bytes are lost; the old first line stays; the target cannot be run; its mode is changed without an interpreter; the target is opened before the source is read. -/
theorem copy_wrong : ¬Only (CopySteps w) (fun a => copyArchive { w with read := fun f n => do let _ ← w.read f n; return [] } a.1 a.2.1 a.2.2) ∧ ¬Only (CopySteps ws) (fun a => copyArchive { ws with readline := fun _ => return [] } a.1 a.2.1 a.2.2) ∧
    ¬Only (CopySteps w) (fun a => copyArchive { w with chmod := fun _ _ => return (), mode := fun _ => return 0 } a.1 a.2.1 a.2.2) ∧ ¬Only (CopySteps w) (fun a => do copyArchive w a.1 a.2.1 a.2.2; makeExec w a.2.1) ∧
    ¬Only (CopySteps w) (fun a => maybeOpen w a.2.1 (cs "wb") fun dst => maybeOpen w a.1 (cs "rb") fun src => do let two ← skipLine w src; writePrefix w dst a.2.2; w.write dst two; w.copy src dst) :=
  ⟨bad copy_only w, (cs "a", cs "b", none), [], bad copy_only ws, (cs "a", cs "b", none), [], bad copy_only w, (cs "a", cs "b", some (cs "py")), [], bad copy_only w, (cs "a", cs "b", none), [], bad copy_only w, (cs "a", cs "b", none), []⟩
/-- Blanks at the ends stay; every first line counts; an empty text for no interpreter. -/
theorem get_wrong : ¬Only (GetSteps ws) (fun a => maybeOpen ws a (cs "rb") fun f => do let _ ← ws.read f 2; return some (← ws.decode (← ws.readline f))) ∧
    ¬Only (GetSteps w) (fun a => maybeOpen w a (cs "rb") fun f => do let _ ← w.read f 2; return some (← w.decode (bstrip (← w.readline f)))) ∧ ¬Only (GetSteps w) (fun a => do return some ((← getInterpreter w a).getD [])) :=
  ⟨bad get_only ws, cs "a", [], bad get_only w, cs "a", [], bad get_only w, cs "a", []⟩
/-- An entry point with no colon, and one with an empty name, are taken; the second colon ends the function; no ZipAppError at all. -/
theorem mainPy_wrong : ¬MainPySpec w (fun s => if 58 ∉ s then .ok (mainText s []) else mainPy w s) ∧ ¬MainPySpec w (fun s => if s = cs "a..b:c" then .ok (mainText (cs "a..b") (cs "c")) else mainPy w s) ∧
    ¬MainPySpec w (fun s => mainPy w s.reverse) := by
  have e : ∀ {f : T → Py T}, MainPySpec w f → ∀ s, f s = mainPy w s := fun {f} h s => by
    rcases Classical.em (∃ mod fn, s = mod ++ 58 :: fn ∧ 58 ∉ mod ∧ Dotted w mod ∧ Dotted w fn) with ⟨mod, fn, rfl, h1, h2, h3⟩ | hn
    · rw [h.1 mod fn h2 h3 h1, (mainPy_proven w).1 mod fn h2 h3 h1]
    · have hn' : ∀ mod fn, s = mod ++ 58 :: fn → 58 ∉ mod → ¬(Dotted w mod ∧ Dotted w fn) := fun mod fn a b c => hn ⟨mod, fn, a, b, c.1, c.2⟩
      rw [h.2 s hn', (mainPy_proven w).2 s hn']
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := e h (cs "a"); revert this; decide +kernel
  · have := e h (cs "a..b:c"); revert this; decide +kernel
  · have := e h (cs "a:b"); revert this; decide +kernel
def wm : World L T T := W0 (has := true)
def wf : World L T T := W0 (src := true)
def wz : World L T T := W0 (has := true) (fail := ["zwrite"])
def cr (W : World L T T) (a : T × Option T × Option T × Option T × Bool) : M L Unit := createArchive W a.1 a.2.1 a.2.2.1 a.2.2.2.1 none a.2.2.2.2
/-- No look at `__main__.py`; the target may be one of the files; the filter is not asked; the zip file stays open after an exception; it is never deflated; a file object as the target gets a mode; a file as the
source is taken for a directory; a file twice. -/
theorem create_wrong : ¬Only (CreateSteps w none) (cr { w with isFile := fun a => do let b ← w.isFile a; return decide (a = cs "m") || b }) ∧ ¬Only (CreateSteps wm none) (cr { wm with same := fun _ _ => false }) ∧
    ¬Only (CreateSteps wm (some fun q => return decide (q = cs "a"))) (cr wm) ∧ ¬Only (CreateSteps wz none) (cr { wz with zclose := fun _ => return () }) ∧ ¬Only (CreateSteps wm none) (cr { wm with zip := fun f _ => wm.zip f false }) ∧
    ¬Only (CreateSteps wm none) (fun a => do cr wm a; makeExec wm (a.2.1.getD [])) ∧ ¬Only (CreateSteps wf none) (cr { wf with isFile := fun a => do let _ ← wf.isFile a; return false }) ∧
    ¬Only (CreateSteps wm none) (cr { wm with tree := fun a => do return (← wm.tree a).take 1 }) :=
  ⟨bad create_only w none, (cs "s", none, none, none, false), [], bad create_only wm none, (cs "s", some (cs "a"), none, none, false), [], bad create_only wm _, (cs "s", none, none, none, false), [], bad create_only wz none, (cs "s", none, none, none, false), [],
    bad create_only wm none, (cs "s", none, none, none, true), [], bad create_only wm none, (cs "s", some (cs "f"), some (cs "py"), none, false), [], bad create_only wf none, (cs "s", some (cs "t"), none, none, false), [], bad create_only wm none, (cs "s", none, none, none, false), []⟩
def wi : World L T T := W0 (args := ⟨cs "s", none, none, none, false, true⟩)
def wn : World L T T := W0 (src := true) (args := ⟨cs "s", none, none, none, false, false⟩)
def wa : World L T T := W0 (src := true) (args := ⟨cs "s", some (cs "t"), none, some (cs "a:b"), true, false⟩)
/-- No exit after `--info`; an archive is changed in place; `--main` is not refused; `--info` is not declared. -/
theorem main_wrong : ¬Only (MainSteps wi) (fun _ => tryX (main wi) fun _ => some (pure ())) ∧ ¬Only (MainSteps wn) (fun _ => do let _ ← wn.parse decls; let _ ← wn.isfileT (cs "s"); createArchive wn (cs "s") (some (cs "s")) none none none false) ∧
    ¬Only (MainSteps wa) (fun _ => main { wa with parse := fun d => do let a ← wa.parse d; return { a with main := none } }) ∧ ¬Only (MainSteps w) (fun _ => main { w with parse := fun d => w.parse (d.filter fun d => d.names ≠ [cs "--info"]) }) :=
  ⟨bad main_only wi, (), [], bad main_only wn, (), [], bad main_only wa, (), [], bad main_only w, (), []⟩
end PyLean.TextLibs.Za
