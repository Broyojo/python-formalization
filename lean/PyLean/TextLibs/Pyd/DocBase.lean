import PyLean.TextLibs.Pyd.HtmlWrong
import PyLean.TextLibs.Pyd.TextClass

/-! Lib/pydoc.py: the methods of Doc (:475-552), with the laws. The other methods of self are calls. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def dd (n : String) : M V := getA (cs ("self." ++ n)) "Doc"
def DD {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Get s ("self." ++ n) "Doc" y K
theorem dd_iff {β : Type} {s : S} {n} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : DD s n y K ↔ y = Then (dd n w s) k := get_iff h

/-! ### document, fail (:475-497) -/
/-- A step of the try block of document: behind an AttributeError the rest goes on. -/
def attempt (m : M V) (rest : M V) (k : V → M V) : M V := fun w s => Else (m w s) ["AttributeError"] (fun _ s => rest w s) fun v s => k v w s
def documentRest (o : V) (args : List V) : M V := do if (← call "inspect.isdatadescriptor" [o]).truth = true then call "self.docdata" args else call "self.docother" args
def document (o name : V) (more : List V) : M V :=
  let args := o :: name :: more
  let rest := documentRest o args
  let shown (method : String) : M V := attempt (call method args) rest fun v => return v
  attempt (call "inspect.ismodule" [o]) rest fun b => if b.truth = true then shown "self.docmodule" else
  attempt (call "inspect.isclass" [o]) rest fun b => if b.truth = true then shown "self.docclass" else
  attempt (call "inspect.isroutine" [o]) rest fun b => if b.truth = true then shown "self.docroutine" else rest
def documentA (o : V) (name : Option V) (more : List V) : M V := document o (dflt name .none) more
/-- The method for modules, classes or routines gets the object, the name and all further arguments. An AttributeError of a question or of the method itself, also from deep in it, is passed over, and then, as for any other object, it is docdata or docother. -/
def DocumentAt (o name : V) (more : List V) (w : World) (s : S) (y : R V) : Prop :=
  let args := o :: name :: more
  let Rest (s : S) : Prop := On (w.ask "inspect.isdatadescriptor" [o] s) y fun b s => (b.truth = true → y = w.ask "self.docdata" args s) ∧ (¬b.truth = true → y = w.ask "self.docother" args s)
  let Shown (method : String) (s : S) : Prop := Or (w.ask method args s) ["AttributeError"] y (fun _ s => Rest s) fun v s => y = (.ok v, s)
  let If (f method : String) (N : S → Prop) (s : S) : Prop := Or (w.ask f [o] s) ["AttributeError"] y (fun _ s => Rest s) fun b s => (b.truth = true → Shown method s) ∧ (¬b.truth = true → N s)
  If "inspect.ismodule" "self.docmodule" (If "inspect.isclass" "self.docclass" (If "inspect.isroutine" "self.docroutine" Rest)) s
theorem document_iff {o n l w s y} : DocumentAt o n l w s y ↔ y = document o n l w s := by
  have rest : ∀ a (s : S), (On (w.ask "inspect.isdatadescriptor" [o] s) y fun b s => (b.truth = true → y = w.ask "self.docdata" a s) ∧ (¬b.truth = true → y = w.ask "self.docother" a s)) ↔ y = documentRest o a w s := fun a s => by
    unfold documentRest; simp only [bind_run, ite_run, ask_run]; exact on_iff fun _ _ => if_iff Iff.rfl Iff.rfl
  unfold document attempt; simp only [ite_run, ask_run]
  exact or_iff (fun _ _ => rest _ _) fun _ _ => if_iff (or_iff (fun _ _ => rest _ _) fun _ _ => Iff.rfl) (or_iff (fun _ _ => rest _ _) fun _ _ => if_iff (or_iff (fun _ _ => rest _ _) fun _ _ => Iff.rfl)
    (or_iff (fun _ _ => rest _ _) fun _ _ => if_iff (or_iff (fun _ _ => rest _ _) fun _ _ => Iff.rfl) (rest _ _)))
/-- `name and ' ' + repr(name)`, as a text -/
def failName (name : V) : M T := if name.truth = true then do return 32 :: (← reprM name) else strM name
def failM (o name : V) (_more : List V) : M V := do
  let n ← failName name
  let t ← strM (← typeNamed o)
  raise (typeX (cs "don't know how to document object" ++ (n ++ (cs " of type " ++ t))))
def failA (o : V) (name : Option V) (more : List V) : M V := failM o (dflt name .none) more
/-- The name stands behind a blank with its repr; a false one is written as by str, so that None gives objectNone. -/
def FailAt (o name : V) (w : World) (s : S) (y : R V) : Prop :=
  let End (n : T) (s : S) : Prop := On (w.ask "type" [o] s) y fun t s => ReadP t "__name__" w s y fun t s => Str t w s y fun t s => y = (.error (builtinX "TypeError" [] (cs "don't know how to document object" ++ (n ++ (cs " of type " ++ t)))), s)
  (name.truth = true → Repr name w s y fun n s => End (cs " " ++ n) s) ∧ (¬name.truth = true → Str name w s y End)
theorem fail_iff {o n l w s y} : FailAt o n w s y ↔ y = failM o n l w s := by
  unfold failM failName typeNamed; simp only [bind_run, ite_run, then_ite, then_then, ask_run]
  have e : ∀ (n : T) (s : S), (On (w.ask "type" [o] s) y fun t s => ReadP t "__name__" w s y fun t s => Str t w s y fun t s => y = (.error (builtinX "TypeError" [] (cs "don't know how to document object" ++ (n ++ (cs " of type " ++ t)))), s)) ↔ y = _ := fun n s =>
    on_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => Iff.rfl
  exact if_iff (repr_iff fun _ _ => e _ _) (str_iff fun _ _ => e _ _)

/-! ### getdocloc, _get_version, _is_stdlib_module (:499-552) -/
def ownDir (basedir : V) : M V := if basedir = .none then dd "STDLIB_DIR" else return basedir
def OwnDir (basedir : V) (s : S) (y : R V) (K : V → S → Prop) : Prop := (basedir = .none → DD s "STDLIB_DIR" y fun v => K v s) ∧ (¬basedir = .none → K basedir s)
theorem ownDir_iff {b w s y} {K : V → S → Prop} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : OwnDir b s y K ↔ y = Then (ownDir b w s) k := by
  unfold ownDir; rw [ite_run, then_ite]; exact if_iff (dd_iff fun _ => h _ _) (h _ _)
/-- `t.rstrip(c)` for one character -/
def noEndC (c : Nat) (t : T) : T := (t.reverse.dropWhile (· == c)).reverse
def UnendedC (c : Nat) (t r : T) : Prop := ∃ e, t = r ++ e ∧ (∀ x ∈ e, x = c) ∧ r.getLast? ≠ some c
theorem unendedC_iff {c t r} : UnendedC c t r ↔ r = noEndC c t := by
  unfold UnendedC noEndC
  constructor
  · rintro ⟨e, rfl, h1, h2⟩
    rw [List.reverse_append, (takeWhile_stop (p := (· == c)) (w := e.reverse) (r := r.reverse) (fun x hx => by simp [h1 x (List.mem_reverse.1 hx)]) fun x hx => by
      rw [List.head?_reverse] at hx; simp; intro q; subst q; exact h2 hx).2, List.reverse_reverse]
  · rintro rfl
    refine ⟨(t.reverse.takeWhile (· == c)).reverse, by rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse], fun x hx => by simpa using Pdb.mem_takeWhile (List.mem_reverse.1 hx), fun h => ?_⟩
    rw [List.getLast?_reverse] at h
    have := List.head?_dropWhile_not (p := (· == c)) (l := t.reverse); rw [h] at this; simp at this
def placeOf (docloc docname : V) : M V := do
  let t ← asText docloc "startswith"
  if cs "http://" <+: t ∨ cs "https://" <+: t then return .str (noEndC 47 t ++ (47 :: (← shown docname))) else call "os.path.join" [docloc, docname]
def getDocLoc (o basedir : V) : M V := do
  let basedir ← ownDir basedir
  let docloc ← call "os.environ.get" [st "PYTHONDOCS", ← dd "PYTHONDOCS"]
  if (← call "self._is_stdlib_module" [o, basedir]).truth = true then
    let n ← readP o "__name__"
    if n = st "xml.etree" ∨ n = st "test.test_pydoc.pydoc_mod" then return .none else
    let docs ← tryX (call "from pydoc_data import module_docs") ["ImportError"] fun _ => return .none
    if docs.truth = true then
      let n ← readP o "__name__"
      if (← call "in" [n, ← readP docs "module_docs"]).truth = true then
        let table ← readP docs "module_docs"
        let docname ← call "getitem" [table, ← readP o "__name__"]
        placeOf docloc docname
      else return .none
    else return .none
  else return .none
def getDocLocA (o : V) (basedir : Option V) : M V := getDocLoc o (dflt basedir .none)
/-- An address of the web gets one slash and the name of the page; a directory is joined with it. -/
def PlaceOf (docloc docname : V) (w : World) (s : S) (y : R V) : Prop := AsText docloc "startswith" s y fun t =>
  (cs "http://" <+: t ∨ cs "https://" <+: t → ∀ u, UnendedC 47 t u → Shown docname w s y fun n s => y = (.ok (.str (u ++ (cs "/" ++ n))), s)) ∧ (¬(cs "http://" <+: t ∨ cs "https://" <+: t) → y = w.ask "os.path.join" [docloc, docname] s)
theorem placeOf_iff {a b w s y} : PlaceOf a b w s y ↔ y = placeOf a b w s := by
  unfold placeOf PlaceOf; simp only [bind_run, ite_run, the_iff fun _ => unendedC_iff]; exact asText_iff fun _ => if_iff (Dt.shown_iff fun _ _ => Iff.rfl) Iff.rfl
/-- None for a module that is not of the library, for two modules by name, without the table of the pages and for a module that is not in it. -/
def GetDocLocAt (o basedir : V) (w : World) (s : S) (y : R V) : Prop :=
  let None_ (s : S) : Prop := y = (.ok .none, s)
  OwnDir basedir s y fun basedir s => DD s "PYTHONDOCS" y fun d => On (w.ask "os.environ.get" [.str (cs "PYTHONDOCS"), d] s) y fun docloc s =>
  On (w.ask "self._is_stdlib_module" [o, basedir] s) y fun b s => (b.truth = true → ReadP o "__name__" w s y fun n s =>
      (n = .str (cs "xml.etree") ∨ n = .str (cs "test.test_pydoc.pydoc_mod") → None_ s) ∧ (¬(n = .str (cs "xml.etree") ∨ n = .str (cs "test.test_pydoc.pydoc_mod")) →
        Or (w.ask "from pydoc_data import module_docs" [] s) ["ImportError"] y (fun _ s => None_ s) fun docs s => (docs.truth = true → ReadP o "__name__" w s y fun n s => ReadP docs "module_docs" w s y fun t s =>
          On (w.ask "in" [n, t] s) y fun b s => (b.truth = true → ReadP docs "module_docs" w s y fun t s => ReadP o "__name__" w s y fun n s => On (w.ask "getitem" [t, n] s) y fun page s => PlaceOf docloc page w s y) ∧
            (¬b.truth = true → None_ s)) ∧ (¬docs.truth = true → None_ s))) ∧
    (¬b.truth = true → None_ s)
theorem else_none {r : R V} {c w} {k : V → S → R V} : Then (Else r c (fun _ s => (pure V.none : M V) w s) fun a s => (.ok a, s)) k = Else r c (fun _ s => k .none s) k := by
  rcases r with ⟨_ | _, _⟩
  · unfold Else; simp only; split <;> rfl
  · rfl
theorem getDocLoc_iff {o b w s y} : GetDocLocAt o b w s y ↔ y = getDocLoc o b w s := by
  unfold getDocLoc GetDocLocAt; simp only [bind_run, ite_run, ask_run, try_else, else_none]
  exact ownDir_iff fun _ _ => dd_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff Iff.rfl (or_iff (fun _ _ => by rw [if_neg (show ¬V.none.truth = true by decide)]; exact Iff.rfl) fun _ _ =>
    if_iff (readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => placeOf_iff) Iff.rfl) Iff.rfl)) Iff.rfl
def getVersion (o : V) : M V := do
  let version ← (if (← call "self._is_stdlib_module" [o]).truth = true then do
      withM (← call "warnings.catch_warnings") fun _ => do
        let _ ← call "warnings.simplefilter" [st "ignore", .meth (cs "DeprecationWarning")]
        call "getattr" [o, st "__version__", .none]
    else call "getattr" [o, st "__version__", .none])
  if version = .none then return st "" else return .str (← strM version)
/-- For a module of the library the DeprecationWarnings are off while `__version__` is asked for; None, also for a module without one, gives the empty text. -/
def GetVersionAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._is_stdlib_module" [o] s) y fun b s =>
  Step (fun x => (b.truth = true → On (w.ask "warnings.catch_warnings" [] s) x fun c s => Within c (fun _ s x => On (w.ask "warnings.simplefilter" [.str (cs "ignore"), .meth (cs "DeprecationWarning")] s) x fun _ s => x = w.ask "getattr" [o, .str (cs "__version__"), .none] s) w s x) ∧
    (¬b.truth = true → x = w.ask "getattr" [o, .str (cs "__version__"), .none] s)) y fun v s => (v = .none → y = (.ok (.str []), s)) ∧ (¬v = .none → Str v w s y fun t s => y = (.ok (.str t), s))
theorem getVersion_iff {o w s y} : GetVersionAt o w s y ↔ y = getVersion o w s := by
  unfold getVersion; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => step_iff (fun _ => if_iff (on_iff fun _ _ => within_iff fun _ _ _ => on_iff fun _ _ => Iff.rfl) Iff.rfl) fun _ _ => if_iff Iff.rfl (str_iff fun _ _ => Iff.rfl)
def bareModules : List T := ["errno", "exceptions", "gc", "marshal", "posix", "signal", "sys", "_thread", "zipimport"].map cs
def noStart (v : V) : X := typeX (cs "startswith first arg must be str or a tuple of str, not " ++ typeName v)
def buildDir (basedir : V) : M V := do
  if (← call "sysconfig.is_python_build").truth = true then
    let src ← call "sysconfig.get_config_var" [st "srcdir"]
    if src.truth = true then call "os.path.join" [src, st "Lib"] else return basedir
  else return basedir
def isStdlib (o basedir : V) : M V := do
  let basedir ← ownDir basedir
  let file ← tryX (call "inspect.getabsfile" [o]) ["TypeError"] fun _ => return st "(built-in)"
  let basedir ← call "os.path.normcase" [← buildDir basedir]
  let b ← call "isinstance" [o, .meth (cs "module")]
  if b.truth = true then
    let n ← readP o "__name__"
    if (∃ t ∈ bareModules, n = .str t) then return .bool true else
    let f ← asText file "startswith"
    if (← textOr basedir noStart) <+: f then
      let other ← textOr (← call "os.path.join" [basedir, st "site-packages"]) noStart
      return .bool (decide ¬other <+: f)
    else return .bool false
  else return b
def isStdlibA (o : V) (basedir : Option V) : M V := isStdlib o (dflt basedir .none)
/-- The directory of the library is that of the sources in a Python that runs where it was built. -/
def BuildDir (basedir : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sysconfig.is_python_build" [] s) y fun b s =>
  (b.truth = true → On (w.ask "sysconfig.get_config_var" [.str (cs "srcdir")] s) y fun src s => (src.truth = true → y = w.ask "os.path.join" [src, .str (cs "Lib")] s) ∧ (¬src.truth = true → y = (.ok basedir, s))) ∧ (¬b.truth = true → y = (.ok basedir, s))
theorem buildDir_iff {b w s y} : BuildDir b w s y ↔ y = buildDir b w s := by
  unfold buildDir; simp only [bind_run, ite_run, ask_run]; exact on_iff fun _ _ => if_iff (on_iff fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl
/-- A module of the library: one of nine names, or one whose file begins with the normal form of the directory, and not with site-packages in it. What is no module gives the answer of isinstance. -/
def IsStdlibAt (o basedir : V) (w : World) (s : S) (y : R V) : Prop := OwnDir basedir s y fun basedir s =>
  Step (fun x => Or (w.ask "inspect.getabsfile" [o] s) ["TypeError"] x (fun _ s => x = (.ok (.str (cs "(built-in)")), s)) fun v s => x = (.ok v, s)) y fun file s =>
  Step (BuildDir basedir w s) y fun basedir s => On (w.ask "os.path.normcase" [basedir] s) y fun basedir s => On (w.ask "isinstance" [o, .meth (cs "module")] s) y fun b s =>
  (b.truth = true → ReadP o "__name__" w s y fun n s =>
    let Bare : Prop := ∃ t ∈ (["errno", "exceptions", "gc", "marshal", "posix", "signal", "sys", "_thread", "zipimport"].map cs : List T), n = .str t
    (Bare → y = (.ok (.bool true), s)) ∧ (¬Bare → AsText file "startswith" s y fun f => TextOr basedir noStart s y fun d =>
      (d <+: f → On (w.ask "os.path.join" [basedir, .str (cs "site-packages")] s) y fun p s => TextOr p noStart s y fun p => (p <+: f → y = (.ok (.bool false), s)) ∧ (¬p <+: f → y = (.ok (.bool true), s))) ∧ (¬d <+: f → y = (.ok (.bool false), s)))) ∧
  (¬b.truth = true → y = (.ok b, s))
theorem isStdlib_iff {o b w s y} : IsStdlibAt o b w s y ↔ y = isStdlib o b w s := by
  unfold isStdlib; simp only [bind_run, ite_run, ask_run, try_else]
  exact ownDir_iff fun _ _ => step_iff (fun _ => or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => step_iff (fun _ => buildDir_iff) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff Iff.rfl (asText_iff fun f => textOr_iff fun _ =>
    if_iff (on_iff fun _ s => textOr_iff fun p => by by_cases h : p <+: f <;> simp [h, pure_run]) Iff.rfl)) Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd
