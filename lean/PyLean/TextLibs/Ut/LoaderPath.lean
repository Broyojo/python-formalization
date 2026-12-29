import PyLean.UnicodeObj.TextCase
import PyLean.TextLibs.Ut.LoaderWrong

/-! Lib/unittest/loader.py, third part: from paths to names and back (:349-379), with their laws. The functions of os.path are calls of the outside, which give texts; os.path.sep is '/'. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- What a function of os.path gives -/
def asT (v : V) : M T := match v with | .str t => return t | _ => raise badShape
def AsT {β : Type} (v : V) (s : S) (y : R β) (K : T → Prop) : Prop := match v with | .str t => K t | _ => y = (.error badShape, s)
theorem asT_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : AsT v s y K ↔ y = Then (asT v w s) k := by cases v <;> first | exact h _ | exact Iff.rfl
/-- `t.lower()` -/
def lowerT' (t : T) : T := match UnicodeObj.unicodeLower t with | .ok r => r | .error _ => t
def initFile : T := cs "__init__.py"
def directoryOf (name : V) : M V := do
  let m ← call "sys.modules.__getitem__" [name]
  let full ← call "os.path.abspath" [← readP m "__file__"]
  let b ← asT (← call "os.path.basename" [full])
  if initFile <+: lowerT' b then do call "os.path.dirname" [← call "os.path.dirname" [full]] else call "os.path.dirname" [full]
def DirectoryOfAt (name : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sys.modules.__getitem__" [name] s) y fun m s => ReadP m "__file__" w s y fun f s => On (w.ask "os.path.abspath" [f] s) y fun full s =>
  On (w.ask "os.path.basename" [full] s) y fun b s => AsT b s y fun b => (cs "__init__.py" <+: lowerT' b → On (w.ask "os.path.dirname" [full] s) y fun d s => y = w.ask "os.path.dirname" [d] s) ∧
    (¬cs "__init__.py" <+: lowerT' b → y = w.ask "os.path.dirname" [full] s)
theorem directoryOf_iff {n w s y} : DirectoryOfAt n w s y ↔ y = directoryOf n w s := by
  unfold DirectoryOfAt directoryOf; simp only [bind_run, ite_run]
  exact on_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => asT_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl
def topDir : M V := orClass "self._top_level_dir" .none
def outsideX : X := builtinX "AssertionError" [] (cs "Path must be within the project")
def nameOfPath (path : V) : M V := do
  if (← truthM (← eqM path (← topDir))) = true then return st "." else do
    let p ← splitExt (← call "os.path.normpath" [path])
    let r ← call "os.path.relpath" [p, ← topDir]
    if (← isA "os.path.isabs" [r]) = true then raise outsideX else do
      let r ← asT r
      if cs ".." <+: r then raise outsideX else return .str (r.map fun c => if c = 47 then 46 else c)
/-- u is t with each c in the place of a b. -/
inductive Swap (b c : Nat) : T → T → Prop
  | nil : Swap b c [] []
  | at {t u} : Swap b c t u → Swap b c (b :: t) (c :: u)
  | other {a t u} : a ≠ b → Swap b c t u → Swap b c (a :: t) (a :: u)
theorem swap_iff {b c : Nat} : ∀ {t u : T}, Swap b c t u ↔ u = t.map fun a => if a = b then c else a
  | [], u => ⟨fun h => (by cases h; rfl), fun h => (by subst h; exact .nil)⟩
  | a :: t, u => by
    constructor
    · intro h; cases h with
      | «at» h => rw [swap_iff.1 h]; simp
      | other q h => rw [swap_iff.1 h]; simp [q]
    · intro h; subst h; rw [List.map_cons]; split
      · rename_i q; subst q; exact .at (swap_iff.2 rfl)
      · rename_i q; exact .other q (swap_iff.2 rfl)
def NameOfPathAt (path : V) (w : World) (s : S) (y : R V) : Prop := OrClass s "self._top_level_dir" .none fun top => Compared path top w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.str (cs ".")), s)) ∧
  (¬b = true → On (w.ask "os.path.normpath" [path] s) y fun n s => On (w.ask "os.path.splitext" [n] s) y fun r s => FirstU r w s y fun p s => OrClass s "self._top_level_dir" .none fun top => On (w.ask "os.path.relpath" [p, top] s) y fun r s =>
    IsA "os.path.isabs" [r] w s y fun b s => (b = true → y = (.error outsideX, s)) ∧ (¬b = true → AsT r s y fun r => (cs ".." <+: r → y = (.error outsideX, s)) ∧ (¬cs ".." <+: r → ∀ u, Swap 47 46 r u → y = (.ok (.str u), s))))
theorem nameOfPath_iff {p w s y} : NameOfPathAt p w s y ↔ y = nameOfPath p w s := by
  unfold NameOfPathAt nameOfPath topDir splitExt; simp only [bind_run, then_then, ite_run, pure_run, raise_run]
  exact orClass_iff fun _ => compared_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => on_iff fun _ _ => firstU_iff fun _ _ => orClass_iff fun _ => on_iff fun _ _ => isA_iff fun _ _ => if_iff Iff.rfl
    (asT_iff fun _ => if_iff Iff.rfl ⟨fun h => h _ (swap_iff.2 rfl), fun h u q => by rw [swap_iff.1 q]; exact h⟩))
def moduleFrom (name : V) : M V := do let _ ← call "__import__" [name]; call "sys.modules.__getitem__" [name]
def ModuleFromAt (name : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "__import__" [name] s) y fun _ s => y = w.ask "sys.modules.__getitem__" [name] s
theorem moduleFrom_iff {n w s y} : ModuleFromAt n w s y ↔ y = moduleFrom n w s := by unfold ModuleFromAt moduleFrom; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
/-- full is not looked at. -/
def matchPath (path _full pattern : V) : M V := call "fnmatch" [path, pattern]
def MatchPathAt (path _full pattern : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "fnmatch" [path, pattern] s
theorem matchPath_iff {p f q w s y} : MatchPathAt p f q w s y ↔ y = matchPath p f q w s := Iff.rfl

/-! ### Wrong functions -/
def paNs : List String := ["self._top_level_dir"]
def DirectoryOfL (p : V → M V) : Prop := Obeys DirectoryOfAt p
theorem directoryOf_law : DirectoryOfL directoryOf := obeys fun _ _ _ _ => directoryOf_iff
/-- A module whose file has the name b -/
def diW (b : String) : World := by_ [("sys.modules.__getitem__", o 1), ("getattr", .ok (st "f")), ("os.path.abspath", .ok (st "/p/f")), ("os.path.basename", .ok (st b)), ("os.path.dirname", .ok (st "/p"))]
theorem directoryOf_wrong {p} (w) (d : look paNs (p (st "m") w ab) ≠ look paNs (directoryOf (st "m") w ab)) : ¬DirectoryOfL p := not_obeys (At := DirectoryOfAt) (fun _ _ _ _ => directoryOf_iff) paNs (st "m") w ab d
/-- A package is taken like a module. -/
theorem directoryOf_wrong1 : ¬DirectoryOfL (fun n => do let m ← call "sys.modules.__getitem__" [n]; let f ← call "os.path.abspath" [← readP m "__file__"]; let _ ← call "os.path.basename" [f]; call "os.path.dirname" [f]) := directoryOf_wrong (diW "__init__.py") (by decide +kernel)
/-- Capital letters make another name, so that __INIT__.PY is a module. -/
theorem directoryOf_wrong2 : ¬DirectoryOfL (fun n => do
    let m ← call "sys.modules.__getitem__" [n]; let f ← call "os.path.abspath" [← readP m "__file__"]; let b ← asT (← call "os.path.basename" [f])
    if initFile <+: b then do call "os.path.dirname" [← call "os.path.dirname" [f]] else call "os.path.dirname" [f]) := directoryOf_wrong (diW "__INIT__.PY") (by decide +kernel)
/-- Only the whole name counts, so that __init__.pyc is a module. -/
theorem directoryOf_wrong3 : ¬DirectoryOfL (fun n => do
    let m ← call "sys.modules.__getitem__" [n]; let f ← call "os.path.abspath" [← readP m "__file__"]; let b ← asT (← call "os.path.basename" [f])
    if lowerT' b = initFile then do call "os.path.dirname" [← call "os.path.dirname" [f]] else call "os.path.dirname" [f]) := directoryOf_wrong (diW "__init__.pyc") (by decide +kernel)
/-- The file is not made absolute. -/
theorem directoryOf_wrong4 : ¬DirectoryOfL (fun n => altered (renamed "os.path.abspath" fun c => { c with fn := cs "None" }) (directoryOf n)) := directoryOf_wrong (diW "f.py") (by decide +kernel)
def NameOfPathL (p : V → M V) : Prop := Obeys NameOfPathAt p
theorem nameOfPath_law : NameOfPathL nameOfPath := obeys fun _ _ _ _ => nameOfPath_iff
def naW (rel : String) (isabs : A := no) : World := by_ [("os.path.normpath", .ok (st "/p/a/b.py")), ("os.path.splitext", .ok (V.list [st "/p/a/b", st ".py"])), ("os.path.relpath", .ok (st rel)), ("os.path.isabs", isabs)]
theorem nameOfPath_wrong {p} (v w) (d : look paNs (p v w (have_ [("self._top_level_dir", st "/p")])) ≠ look paNs (nameOfPath v w (have_ [("self._top_level_dir", st "/p")]))) : ¬NameOfPathL p := not_obeys (At := NameOfPathAt) (fun _ _ _ _ => nameOfPath_iff) paNs v w _ d
/-- The top directory itself is not told from the others. -/
theorem nameOfPath_wrong1 : ¬NameOfPathL (fun v => do let p ← splitExt (← call "os.path.normpath" [v]); let r ← asT (← call "os.path.relpath" [p, ← topDir]); return .str (r.map fun c => if c = 47 then 46 else c)) := nameOfPath_wrong (st "/p") (naW ".") (by decide +kernel)
/-- The slashes stay. -/
theorem nameOfPath_wrong2 : ¬NameOfPathL (fun v => do let _ ← nameOfPath v; return st "a/b") := nameOfPath_wrong (st "/p/a/b.py") (naW "a/b") (by decide +kernel)
/-- A path outside of the top directory has a name. -/
theorem nameOfPath_wrong3 : ¬NameOfPathL (fun v => tryX (nameOfPath v) ["AssertionError"] fun _ => return st "...q") := nameOfPath_wrong (st "/q") (naW "../q") (by decide +kernel)
/-- One that stays absolute, too -/
theorem nameOfPath_wrong4 : ¬NameOfPathL (fun v => altered (renamed "os.path.isabs" fun c => { c with fn := cs "None" }) (nameOfPath v)) := nameOfPath_wrong (st "/q") (naW "/q" yes) (by decide +kernel)
/-- The ending stays, and its dot makes a part of the name. -/
theorem nameOfPath_wrong5 : ¬NameOfPathL (fun v => altered (renamed "os.path.relpath" fun c => { c with args := st "/p/a/b.py" :: c.args.drop 1 }) (nameOfPath v)) := nameOfPath_wrong (st "/p/a/b.py") (naW "a/b") (by decide +kernel)
def ModuleFromL (p : V → M V) : Prop := Obeys ModuleFromAt p
theorem moduleFrom_law : ModuleFromL moduleFrom := obeys fun _ _ _ _ => moduleFrom_iff
theorem moduleFrom_wrong {p} (w) (d : look paNs (p (st "a.b") w ab) ≠ look paNs (moduleFrom (st "a.b") w ab)) : ¬ModuleFromL p := not_obeys (At := ModuleFromAt) (fun _ _ _ _ => moduleFrom_iff) paNs (st "a.b") w ab d
/-- The answer of `__import__`, which is the package a -/
theorem moduleFrom_wrong1 : ¬ModuleFromL (fun n => call "__import__" [n]) := moduleFrom_wrong w0 (by decide +kernel)
/-- A module that is there is not imported. -/
theorem moduleFrom_wrong2 : ¬ModuleFromL (fun n => call "sys.modules.__getitem__" [n]) := moduleFrom_wrong w0 (by decide +kernel)
/-- None when the import does not leave it in sys.modules -/
theorem moduleFrom_wrong3 : ¬ModuleFromL (fun n => quiet (moduleFrom n) "KeyError") := moduleFrom_wrong (tell [o 1, .error (builtinX "KeyError" ["LookupError"] (cs "a.b"))]) (by decide +kernel)
def MatchPathL (p : V × V × V → M V) : Prop := Obeys (fun a => MatchPathAt a.1 a.2.1 a.2.2) p
theorem matchPath_law : MatchPathL fun a => matchPath a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => matchPath_iff
theorem matchPath_wrong {p : V × V × V → M V} (d : look paNs (p (.int 1, .int 2, .int 3) (tell [o 4]) ab) ≠ look paNs (matchPath (.int 1) (.int 2) (.int 3) (tell [o 4]) ab)) : ¬MatchPathL p := not_obeys (f := fun a : V × V × V => matchPath a.1 a.2.1 a.2.2) (fun _ _ _ _ => matchPath_iff) paNs _ _ ab d
/-- The full path is matched. -/
theorem matchPath_wrong1 : ¬MatchPathL (fun a => call "fnmatch" [a.2.1, a.2.2]) := matchPath_wrong (by decide +kernel)
theorem matchPath_wrong2 : ¬MatchPathL (fun a => call "fnmatch" [a.2.2, a.1]) := matchPath_wrong (by decide +kernel)
/-- Capital letters count on each system. -/
theorem matchPath_wrong3 : ¬MatchPathL (fun a => call "fnmatchcase" [a.1, a.2.2]) := matchPath_wrong (by decide +kernel)
def LoaderPathHere : Prop := DirectoryOfL directoryOf ∧ NameOfPathL nameOfPath ∧ ModuleFromL moduleFrom ∧ MatchPathL fun a => matchPath a.1 a.2.1 a.2.2
theorem loaderPathHere : LoaderPathHere := ⟨directoryOf_law, nameOfPath_law, moduleFrom_law, matchPath_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
