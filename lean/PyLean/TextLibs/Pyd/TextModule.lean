import PyLean.TextLibs.Pyd.TextDoc

/-! Lib/pydoc.py: TextDoc.docmodule (:1266-1365), with its law. The other functions of the module and the methods of self are calls; those of self give texts. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def sec (title : String) (contents : V) : M T := told "self.section" [st title, contents]
def Sec (title : String) (contents : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := Told "self.section" [.str (cs title), contents] w s y K
theorem sec_iff {t c w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : Sec t c w s y K ↔ y = Then (sec t c w s) k := told_iff_ h
/-- :1269-1270: the name, the section, and the rest of the documentation -/
def headPart (o name : V) : M (T × T × V) := do
  let (syn, desc) ← pair (← call "splitdoc" [← call "getdoc" [o]])
  let syn ← text syn
  let name ← textOr name noPlus
  let t ← sec "NAME" (.str (name ++ around " - " syn ""))
  return (name, t, desc)
/-- A name that is no text is an error behind the two calls. -/
def HeadPart (o name : V) (w : World) (s : S) (y : R V) (K : T → T → V → S → Prop) : Prop := On (w.ask "getdoc" [o] s) y fun d s => On (w.ask "splitdoc" [d] s) y fun p s => IsPair p s y fun syn desc => IsText syn s y fun syn =>
  TextOr name (fun v => typeX (cs "unsupported operand type(s) for +: '" ++ (typeName v ++ cs "' and 'str'"))) s y fun name => ∀ u, Around " - " syn "" u → Sec "NAME" (.str (name ++ u)) w s y fun t s => K name t desc s
theorem headPart_iff {o n w s y} {K : T → T → V → S → Prop} {k : T × T × V → S → R V} (h : ∀ a b c s, K a b c s ↔ y = k (a, b, c) s) : HeadPart o n w s y K ↔ y = Then (headPart o n w s) k := by
  unfold headPart HeadPart; simp only [bind_run, ask_run, then_then, pure_run, then_ok, the_iff fun _ => around_iff]
  exact on_iff fun _ _ => on_iff fun _ _ => isPair_iff fun _ _ => isText_iff fun _ => textOr_iff fun _ => sec_iff fun _ _ => h _ _ _ _
def refPart (o : V) : M T := do
  let d ← call "self.getdocloc" [o]
  if d = .none then return [] else
    let t ← text d
    sec "MODULE REFERENCE" (.str (t ++ cs "\n\nThe following documentation is automatically generated from the Python\nsource files.  It may be incomplete, incorrect or include features that\nare considered implementation detail and may vary between Python\nimplementations.  When in doubt, consult the module reference at the\nlocation listed above.\n"))
def RefPart (o : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := On (w.ask "self.getdocloc" [o] s) y fun d s => (d = .none → K [] s) ∧ (¬d = .none → IsText d s y fun t =>
  Sec "MODULE REFERENCE" (.str (t ++ cs "\n\nThe following documentation is automatically generated from the Python\nsource files.  It may be incomplete, incorrect or include features that\nare considered implementation detail and may vary between Python\nimplementations.  When in doubt, consult the module reference at the\nlocation listed above.\n")) w s y K)
theorem refPart_iff {o w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : RefPart o w s y K ↔ y = Then (refPart o w s) k := by
  unfold refPart RefPart; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact on_iff fun _ _ => if_iff (h _ _) (isText_iff fun _ => sec_iff h)
/-- `if c: section(title, c)` -/
def optPart (title : String) (c : V) : M T := if c.truth = true then sec title c else return []
def OptPart (title : String) (c : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (c.truth = true → Sec title c w s y K) ∧ (¬c.truth = true → K [] s)
theorem optPart_iff {t c w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : OptPart t c w s y K ↔ y = Then (optPart t c w s) k := by
  unfold optPart; rw [ite_run, then_ite]; exact if_iff (sec_iff h) (h _ _)

/-! ### The members (:1286-1304) -/
def seen_ (all o : V) (k : T) (v : V) (a : List V) : M (List V) := do if (← isA "visiblename" [.str k, all, o]) = true then return a ++ [V.list [.str k, v]] else return a
def Seen_ (all o : V) (k : T) (v : V) (a : List V) (w : World) (y : R V) (K : List V → S → Prop) (s : S) : Prop := IsA "visiblename" [.str k, all, o] w s y (fun s => K (a ++ [V.list [.str k, v]]) s) fun s => K a s
theorem seen_iff {all o k' v a w y s} {K : List V → S → Prop} {k : List V → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : Seen_ all o k' v a w y K s ↔ y = Then (seen_ all o k' v a w s) k := by
  unfold seen_; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact isA_iff (fun _ => by rw [if_pos rfl]; exact h _ _) fun _ => by rw [if_neg (by decide)]; exact h _ _
def textClassStep (all o p : V) (a : List V) : M (List V) := do
  let (k, v) ← keyed p
  if all ≠ .none then seen_ all o k v a
  else if (← atHome v o) = true then seen_ all o k v a else return a
/-- With an `__all__`, or when the module of the class is this one or unknown, visiblename decides. -/
def TextClassStep (all o : V) (w : World) (y : R V) (p : V) (a : List V) (s : S) (K : List V → S → Prop) : Prop := Keyed p s y fun k v => (all ≠ .none → Seen_ all o k v a w y K s) ∧ (¬all ≠ .none → AtHome v o w s y (Seen_ all o k v a w y K) fun s => K a s)
theorem textClassStep_iff {all o w y p a s} {K : List V → S → Prop} {k : List V → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : TextClassStep all o w y p a s K ↔ y = Then (textClassStep all o p a w s) k := by
  unfold textClassStep; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact keyed_iff fun _ _ => if_iff (seen_iff h) (atHome_iff (fun _ => by rw [if_pos rfl]; exact seen_iff h) fun _ => by rw [if_neg (by decide)]; exact h _ _)
def textFuncStep (all o p : V) (a : List V) : M (List V) := do
  let (k, v) ← keyed p
  if all ≠ .none then seen_ all o k v a
  else if (← isA "inspect.isbuiltin" [v]) = true then seen_ all o k v a
  else if (← atHome v o) = true then seen_ all o k v a else return a
/-- The same for the routines, but that a built-in one always belongs here. -/
def TextFuncStep (all o : V) (w : World) (y : R V) (p : V) (a : List V) (s : S) (K : List V → S → Prop) : Prop := Keyed p s y fun k v => (all ≠ .none → Seen_ all o k v a w y K s) ∧
  (¬all ≠ .none → IsA "inspect.isbuiltin" [v] w s y (Seen_ all o k v a w y K) fun s => AtHome v o w s y (Seen_ all o k v a w y K) fun s => K a s)
theorem textFuncStep_iff {all o w y p a s} {K : List V → S → Prop} {k : List V → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : TextFuncStep all o w y p a s K ↔ y = Then (textFuncStep all o p a w s) k := by
  unfold textFuncStep; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact keyed_iff fun _ _ => if_iff (seen_iff h) (isA_iff (fun _ => by rw [if_pos rfl]; exact seen_iff h) fun _ => by
    rw [if_neg (by decide)]; exact atHome_iff (fun _ => by rw [if_pos rfl]; exact seen_iff h) fun _ => by rw [if_neg (by decide)]; exact h _ _)

/-! ### The modules (:1306-1328) -/
theorem sorted_the {α : Type} {key : α → Key} {l : List α} {Q : List α → Prop} : (∀ r, SortedBy key l r → Q r) ↔ Q (sortK key l) := the_iff fun _ => sortedBy_iff
def plainKey (t : T) : Key := (0, t)
def pkgText (p : Pkg) : T := if p.2.1 = true then p.1 ++ cs " (package)" else p.1
/-- The section, and the names of the modules -/
def textPackages (o : V) : M (T × List T) := do
  if (← isA "hasattr" [o, st "__path__"]) = true then
    let l ← listM (← call "pkgutil.iter_modules" [← readP o "__path__"])
    let ps ← fold pkgStep l []
    let t ← sec "PACKAGE CONTENTS" (.str (joinC 10 (sortK plainKey (ps.map pkgText))))
    return (t, ps.map (·.1))
  else return ([], [])
/-- The names of the modules, those of the packages with a note, in order, one on a line; also when there is none -/
def TextPackages (o : V) (w : World) (s : S) (y : R V) (K : T → List T → S → Prop) : Prop := IsA "hasattr" [o, .str (cs "__path__")] w s y
  (fun s => ReadP o "__path__" w s y fun p s => On (w.ask "pkgutil.iter_modules" [p] s) y fun l s => IsList l s y fun l => Fold (PkgStep y) (fun ps s => ∀ ls, Each2 (fun (p : Pkg) t => (p.2.1 = true → t = p.1 ++ cs " (package)") ∧ (¬p.2.1 = true → t = p.1)) ps ls →
    ∀ r, SortedBy (fun t => ((0 : Int), t)) ls r → Sec "PACKAGE CONTENTS" (.str (joinC 10 r)) w s y fun t s => K t (ps.map (·.1)) s) l [] s) fun s => K [] [] s
theorem textPackages_iff {o w s y} {K : T → List T → S → Prop} {k : T × List T → S → R V} (h : ∀ a b s, K a b s ↔ y = k (a, b) s) : TextPackages o w s y K ↔ y = Then (textPackages o w s) k := by
  have e : ∀ {ps : List Pkg} {ls : List T}, Each2 (fun (p : Pkg) t => (p.2.1 = true → t = p.1 ++ cs " (package)") ∧ (¬p.2.1 = true → t = p.1)) ps ls ↔ ls = ps.map pkgText := fun {_ _} =>
    each2_iff fun p t => by unfold pkgText; by_cases q : p.2.1 = true <;> simp [q]
  unfold textPackages TextPackages; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok, the_iff fun _ => e, sorted_the]
  refine isA_iff (fun _ => ?_) fun _ => ?_
  · rw [if_pos rfl]; exact readP_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => fold_iff (P := PkgStep y) (f := pkgStep) (fun _ _ _ _ _ h => pkgStep_iff h) (fun _ _ => sec_iff fun _ _ => h _ _ _) _ _ _
  · rw [if_neg (by decide)]; exact h _ _ _
def subStep (name : T) (names : List T) (p : V) (a : List T) : M (List T) := do
  let (k, v) ← keyed p
  let n ← asText (← readP v "__name__") "startswith"
  if starts (name ++ [46]) n ∧ ¬k ∈ names then return a ++ [k] else return a
/-- A module whose name begins with that of this one and a dot, and whose key is not among the names above -/
def SubStep (name : T) (names : List T) (w : World) (y : R V) (p : V) (a : List T) (s : S) (K : List T → S → Prop) : Prop := Keyed p s y fun k v => ReadP v "__name__" w s y fun n s => AsText n "startswith" s y fun n =>
  ((∃ u, n = name ++ cs "." ++ u) ∧ ¬k ∈ names → K (a ++ [k]) s) ∧ (¬((∃ u, n = name ++ cs "." ++ u) ∧ ¬k ∈ names) → K a s)
theorem subStep_iff {n l w y p a s} {K : List T → S → Prop} {k : List T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : SubStep n l w y p a s K ↔ y = Then (subStep n l p a w s) k := by
  have e : ∀ t : T, (∃ u, t = n ++ cs "." ++ u) ↔ starts (n ++ [46]) t := fun t => ⟨fun ⟨u, h⟩ => ⟨u, h.symm⟩, fun ⟨u, h⟩ => ⟨u, h.symm⟩⟩
  unfold subStep SubStep; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, e]
  exact keyed_iff fun _ _ => readP_iff fun _ _ => asText_iff fun _ => if_iff (h _ _) (h _ _)
def textSubmodules (o : V) (name : T) (names : List T) : M T := do
  let l ← listM (← call "inspect.getmembers" [o, .meth (cs "inspect.ismodule")])
  let ks ← fold (subStep name names) l []
  if ks = [] then return [] else sec "SUBMODULES" (.str (joinC 10 (sortK plainKey ks)))
def TextSubmodules (o : V) (name : T) (names : List T) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := On (w.ask "inspect.getmembers" [o, .meth (cs "inspect.ismodule")] s) y fun l s => IsList l s y fun l => Fold (SubStep name names w y) (fun ks s =>
  (ks = [] → K [] s) ∧ (¬ks = [] → ∀ r, SortedBy (fun t => ((0 : Int), t)) ks r → Sec "SUBMODULES" (.str (joinC 10 r)) w s y K)) l [] s
theorem textSubmodules_iff {o n l w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TextSubmodules o n l w s y K ↔ y = Then (textSubmodules o n l w s) k := by
  unfold textSubmodules TextSubmodules; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok, sorted_the]
  exact on_iff fun _ _ => isList_iff fun _ => fold_iff (P := SubStep n l w y) (f := subStep n l) (fun _ _ _ _ _ h => subStep_iff h) (fun _ _ => if_iff (h _ _) (sec_iff h)) _ _ _

/-! ### The documents (:1330-1348) -/
def textClasses (name : T) (classes : List V) : M T := do
  if classes = [] then return [] else
    let cl ← fold (fun p a => do let (_, v) ← keyed p; return a ++ [v]) classes []
    let t ← told "self.formattree" [← call "inspect.getclasstree" [V.list cl, .int 1], .str name]
    let ds ← fold (docStep [.str name]) classes [t]
    sec "CLASSES" (.str (joinC 10 ds))
def TextClasses (name : T) (classes : List V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (classes = [] → K [] s) ∧ (¬classes = [] →
  Fold (fun p a s K => Keyed p s y fun _ v => K (a ++ [v]) s) (fun cl s => On (w.ask "inspect.getclasstree" [V.list cl, .int 1] s) y fun t s => Told "self.formattree" [t, .str name] w s y fun t s =>
    Fold (DocStep [.str name] w y) (fun ds s => Sec "CLASSES" (.str (joinC 10 ds)) w s y K) classes [t] s) classes [] s)
theorem textClasses_iff {n l w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TextClasses n l w s y K ↔ y = Then (textClasses n l w s) k := by
  unfold textClasses TextClasses; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine if_iff (h _ _) (fold_iff (P := fun p a s K => Keyed p s y fun _ v => K (a ++ [v]) s) (f := fun p a => do let (_, v) ← keyed p; return a ++ [v]) (fun _ _ _ _ _ h => ?_) (fun _ _ => on_iff fun _ _ => told_iff_ fun _ _ =>
    fold_iff (P := DocStep _ w y) (f := docStep _) (fun _ _ _ _ _ h => docStep_iff h) (fun _ _ => sec_iff h) _ _ _) _ _ _)
  simp only [bind_run, then_then, pure_run, then_ok]; exact keyed_iff fun _ _ => h _ _
def textFuncs (name : T) (l : List V) : M T := do
  if l = [] then return [] else
    let ds ← fold (docStep [.str name]) l []
    sec "FUNCTIONS" (.str (joinC 10 ds))
def TextFuncs (name : T) (l : List V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (l = [] → K [] s) ∧ (¬l = [] → Fold (DocStep [.str name] w y) (fun ds s => Sec "FUNCTIONS" (.str (joinC 10 ds)) w s y K) l [] s)
theorem textFuncs_iff {n l w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TextFuncs n l w s y K ↔ y = Then (textFuncs n l w s) k := by
  unfold textFuncs TextFuncs; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact if_iff (h _ _) (fold_iff (P := DocStep _ w y) (f := docStep _) (fun _ _ _ _ _ h => docStep_iff h) (fun _ _ => sec_iff h) _ _ _)
def dataDoc (name : T) (p : V) (a : List T) : M (List T) := do
  let (k, v) ← keyed p
  let t ← text (← call "self.docother" [v, .str k, .str name] [(cs "maxlen", .int 70)])
  return a ++ [t]
/-- A value is written on a line of at most 70 characters. -/
def DataDoc (name : T) (w : World) (y : R V) (p : V) (a : List T) (s : S) (K : List T → S → Prop) : Prop := Keyed p s y fun k v => On (w.ask "self.docother" [v, .str k, .str name] s [(cs "maxlen", .int 70)]) y fun t s => IsText t s y fun t => K (a ++ [t]) s
theorem dataDoc_iff {n w y p a s} {K : List T → S → Prop} {k : List T → S → R V} (h : ∀ a s, K a s ↔ y = k a s) : DataDoc n w y p a s K ↔ y = Then (dataDoc n p a w s) k := by
  unfold dataDoc; simp only [bind_run, ask_run, then_then, pure_run, then_ok]; exact keyed_iff fun _ _ => on_iff fun _ _ => isText_iff fun _ => h _ _
def textDatas (name : T) (l : List V) : M T := do
  if l = [] then return [] else
    let ds ← fold (dataDoc name) l []
    sec "DATA" (.str (joinC 10 ds))
def TextDatas (name : T) (l : List V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (l = [] → K [] s) ∧ (¬l = [] → Fold (DataDoc name w y) (fun ds s => Sec "DATA" (.str (joinC 10 ds)) w s y K) l [] s)
theorem textDatas_iff {n l w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TextDatas n l w s y K ↔ y = Then (textDatas n l w s) k := by
  unfold textDatas TextDatas; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact if_iff (h _ _) (fold_iff (P := DataDoc _ w y) (f := dataDoc _) (fun _ _ _ _ _ h => dataDoc_iff h) (fun _ _ => sec_iff h) _ _ _)

/-! ### The end (:1350-1365) -/
def textVersion (o : V) : M T := do
  let v ← call "self._get_version" [o]
  if v.truth = true then
    let v ← revision v
    sec "VERSION" v
  else return []
def TextVersion (o : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := On (w.ask "self._get_version" [o] s) y fun v s => (v.truth = true → Revision v s y fun v => Sec "VERSION" v w s y K) ∧ (¬v.truth = true → K [] s)
theorem textVersion_iff {o w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TextVersion o w s y K ↔ y = Then (textVersion o w s) k := by
  unfold textVersion; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact on_iff fun _ _ => if_iff (revision_iff fun _ => sec_iff h) (h _ _)
def attrPart (attr title : String) (o : V) : M T := do
  if (← isA "hasattr" [o, st attr]) = true then
    let t ← strM (← readP o attr)
    sec title (.str t)
  else return []
def AttrPart (attr title : String) (o : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := IsA "hasattr" [o, .str (cs attr)] w s y (fun s => ReadP o attr w s y fun a s => Str a w s y fun t s => Sec title (.str t) w s y K) fun s => K [] s
theorem attrPart_iff {a b o w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : AttrPart a b o w s y K ↔ y = Then (attrPart a b o w s) k := by
  unfold attrPart; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact isA_iff (fun _ => by rw [if_pos rfl]; exact readP_iff fun _ _ => str_iff fun _ _ => sec_iff h) fun _ => by rw [if_neg (by decide)]; exact h _ _
def filePart (o : V) : M T := do
  let v ← tryX (call "inspect.getabsfile" [o]) ["TypeError"] fun _ => return st "(built-in)"
  sec "FILE" v
def FilePart (o : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := Or (w.ask "inspect.getabsfile" [o] s) ["TypeError"] y (fun _ s => Sec "FILE" (.str (cs "(built-in)")) w s y K) fun f s => Sec "FILE" f w s y K
theorem filePart_iff {o w s y} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : FilePart o w s y K ↔ y = Then (filePart o w s) k := by
  unfold filePart; simp only [bind_run, ask_run, try_else, then_then, then_else, pure_run, then_ok]; exact or_iff (fun _ _ => sec_iff h) fun _ _ => sec_iff h
def textModule (o : V) : M V := do
  let (name, a1, desc) ← headPart o (← readP o "__name__")
  let all ← call "getattr" [o, st "__all__", .none]
  let a2 ← refPart o
  let a3 ← optPart "DESCRIPTION" desc
  let classes ← fold (textClassStep all o) (← listM (← call "inspect.getmembers" [o, .meth (cs "inspect.isclass")])) []
  let funcs ← fold (textFuncStep all o) (← listM (← call "inspect.getmembers" [o, .meth (cs "inspect.isroutine")])) []
  let data ← fold (dataStep all o) (← listM (← call "inspect.getmembers" [o, .meth (cs "isdata")])) []
  let (a4, names) ← textPackages o
  let a5 ← textSubmodules o name names
  let a6 ← textClasses name classes
  let a7 ← textFuncs name funcs
  let a8 ← textDatas name data
  let a9 ← textVersion o
  let b1 ← attrPart "__date__" "DATE" o
  let b2 ← attrPart "__author__" "AUTHOR" o
  let b3 ← attrPart "__credits__" "CREDITS" o
  let b4 ← filePart o
  return .str (joinS [] [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4])
/-- The name and mod that are given, and all further arguments, are not looked at. -/
def textModuleA (o : V) (_name _mod : Option V) (_ignored : List V) : M V := textModule o
/-- All sections in this order, each only when there is something in it, but for NAME, the contents of a package, and FILE -/
def TextModuleAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__name__" w s y fun n s => HeadPart o n w s y fun name a1 desc s => On (w.ask "getattr" [o, .str (cs "__all__"), .none] s) y fun all s =>
  RefPart o w s y fun a2 s => OptPart "DESCRIPTION" desc w s y fun a3 s =>
  On (w.ask "inspect.getmembers" [o, .meth (cs "inspect.isclass")] s) y fun l s => IsList l s y fun l => Fold (TextClassStep all o w y) (fun classes s =>
  On (w.ask "inspect.getmembers" [o, .meth (cs "inspect.isroutine")] s) y fun l s => IsList l s y fun l => Fold (TextFuncStep all o w y) (fun funcs s =>
  On (w.ask "inspect.getmembers" [o, .meth (cs "isdata")] s) y fun l s => IsList l s y fun l => Fold (DataStep all o w y) (fun data s =>
  TextPackages o w s y fun a4 names s => TextSubmodules o name names w s y fun a5 s => TextClasses name classes w s y fun a6 s => TextFuncs name funcs w s y fun a7 s => TextDatas name data w s y fun a8 s => TextVersion o w s y fun a9 s =>
  AttrPart "__date__" "DATE" o w s y fun b1 s => AttrPart "__author__" "AUTHOR" o w s y fun b2 s => AttrPart "__credits__" "CREDITS" o w s y fun b3 s => FilePart o w s y fun b4 s =>
    y = (.ok (.str (joinS [] [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4])), s)) l [] s) l [] s) l [] s
theorem textModule_iff {o w s y} : TextModuleAt o w s y ↔ y = textModule o w s := by
  unfold textModule TextModuleAt; simp only [bind_run, ask_run]
  refine readP_iff fun _ _ => headPart_iff fun _ _ _ _ => on_iff fun all _ => refPart_iff fun _ _ => optPart_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => ?_
  refine fold_iff (P := TextClassStep all o w y) (f := textClassStep all o) (fun _ _ _ _ _ h => textClassStep_iff h) (fun _ _ => on_iff fun _ _ => isList_iff fun _ => ?_) _ _ _
  refine fold_iff (P := TextFuncStep all o w y) (f := textFuncStep all o) (fun _ _ _ _ _ h => textFuncStep_iff h) (fun _ _ => on_iff fun _ _ => isList_iff fun _ => ?_) _ _ _
  refine fold_iff (P := DataStep all o w y) (f := dataStep all o) (fun _ _ _ _ _ h => dataStep_iff h) (fun _ _ => ?_) _ _ _
  exact textPackages_iff fun _ _ _ => textSubmodules_iff fun _ _ => textClasses_iff fun _ _ => textFuncs_iff fun _ _ => textDatas_iff fun _ _ => textVersion_iff fun _ _ =>
    attrPart_iff fun _ _ => attrPart_iff fun _ _ => attrPart_iff fun _ _ => filePart_iff fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd
