import PyLean.TextLibs.Fi.Hooks

/-! Lib/fileinput.py:184-229: FileInput.__init__, with its law -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open Tm (sliceW)

/-- `self.a = x` for the names in their order, and then the rest -/
def Puts {β : Type} (o : V) (w : World) (y : R β) (K : S → Prop) : List (String × V) → S → Prop | [], s => K s | (n, v) :: l, s => Put o n v w s y fun s => Puts o w y K l s
theorem puts_iff {β : Type} {o w} {y : R β} {K} {k : V → S → R β} (h : ∀ s, K s ↔ y = k .none s) : ∀ {l s}, Puts o w y K l s ↔ y = Then (putAll o l w s) k
  | [], _ => h _
  | _ :: _, _ => by unfold Puts putAll; rw [bind_run, then_then]; exact put_iff fun _ _ => puts_iff h
def notIterX (v : V) : X := typeX (cs "'" ++ (kindName v ++ cs "' object is not iterable"))
/-- What a value is iterated over: the ints of bytes, and the rest as anywhere else -/
def itemsT (v : V) : Option (List V) := match rawIn v with | some b => some (b.map fun c : Nat => .int c) | none => itemsU v
/-- `tuple(v)`: an object is asked for all its members at once. -/
def tupleM (v : V) : M V := match itemsT v with | some l => return V.list l | none => if isObj v = true then call "tuple" [v] else raise (notIterX v)
def TupleOf {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ l, itemsT v = some l → K (V.list l) s) ∧ (itemsT v = none → (isObj v = true → On (w.ask "tuple" [v] s) y K) ∧ (¬isObj v = true → y = (.error (typeX (cs "'" ++ (kindName v ++ cs "' object is not iterable"))), s)))
theorem tupleOf_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : TupleOf v w s y K ↔ y = Then (tupleM v w s) k := by
  unfold TupleOf tupleM; cases itemsT v with
  | some l => exact Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ (h _ _)
  | none => refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ ?_; dsimp only; rw [ite_run, then_ite]; exact if_iff (on_iff h) Iff.rfl

/-! ### The names of the files (:186-196) -/
/-- `isinstance(v, os.PathLike)`: only the class of an object can say so. -/
def isPath (v : V) : M Bool := if isObj v = true then isA "isinstance" [v, cls "os.PathLike"] else return false
def IsPath {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → IsA "isinstance" [v, .meth (cs "os.PathLike")] w s y K) ∧ (¬isObj v = true → K false s)
theorem isPath_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IsPath v w s y K ↔ y = Then (isPath v w s) k := by unfold IsPath isPath; rw [ite_run, then_ite]; exact if_iff (isA_iff h) (h _ _)
def someFiles (f : V) : M V := do if (← truthM f) = true then tupleM f else return V.list [st "-"]
def filesM (k : Kinds) (f : V) : M V := do
  if isText (k.see f) = true then return V.list [f]
  else if (← isPath f) = true then return V.list [← call "os.fspath" [f]]
  else if f = .none then do someFiles (← Tm.getM (← readP (cls "sys") "argv") (sliceW (.int 1) .none .none))
  else someFiles f
where isText : V → Bool | .str _ => true | _ => false
/-- The tuple _files -/
def FilesAt {β : Type} (k : Kinds) (f : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  let Some' : V → S → Prop := fun f s => Truth f w s y fun b s => (b = true → TupleOf f w s y K) ∧ (¬b = true → K (V.list [.str (cs "-")]) s)
  ((∃ t, k.see f = .str t) → K (V.list [f]) s) ∧ (¬(∃ t, k.see f = .str t) → IsPath f w s y fun b s => (b = true → On (w.ask "os.fspath" [f] s) y fun v s => K (V.list [v]) s) ∧
    (¬b = true → (f = .none → ReadP (.meth (cs "sys")) "argv" w s y fun v s => Tm.GetM v (V.list [.meth (cs "slice"), .int 1, .none, .none]) w s y Some') ∧ (¬f = .none → Some' f s)))
theorem files_iff {β : Type} {q f w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FilesAt q f w s y K ↔ y = Then (filesM q f w s) k := by
  have e : (∃ t, q.see f = .str t) ↔ filesM.isText (q.see f) = true := by cases q.see f <;> simp [filesM.isText]
  have go : ∀ {f s}, (Truth f w s y fun b s => (b = true → TupleOf f w s y K) ∧ (¬b = true → K (V.list [.str (cs "-")]) s)) ↔ y = Then (someFiles f w s) k := fun {f s} => by
    unfold someFiles; simp only [bind_run, then_then, ite_run, then_ite]; exact truth_iff fun _ _ => if_iff (tupleOf_iff h) (h _ _)
  unfold FilesAt filesM; rw [e]; simp only [bind_run, then_then, ite_run, then_ite]
  exact if_iff (h _ _) (isPath_iff fun _ _ => if_iff (on_iff fun _ _ => h _ _) (if_iff (readP_iff fun _ _ => Tm.get_iff fun _ _ => go) go))

/-! ### The warning (:211-217) -/
def warnM (m e h : V) : M V := do
  if (← truthM (← readP (← readP (cls "sys") "flags") "warn_default_encoding")) = true then do
    if (← bIn m) = true then return .none
    else if e = .none ∧ h = .none then do meth (← call "import" [st "warnings"]) "warn" [st "'encoding' argument not specified.", cls "EncodingWarning", .int 2]
    else return .none
  else return .none
def WarnAt {β : Type} (m e h : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP (.meth (cs "sys")) "flags" w s y fun f s => ReadP f "warn_default_encoding" w s y fun f s => Truth f w s y fun b s =>
  (b = true → BIn m w s y fun b s => (b = true → K s) ∧ (¬b = true → (e = .none ∧ h = .none → On (w.ask "import" [.str (cs "warnings")] s) y fun g s =>
    Meth g "warn" [.str (cs "'encoding' argument not specified."), .meth (cs "EncodingWarning"), .int 2] w s y fun _ s => K s) ∧ (¬(e = .none ∧ h = .none) → K s))) ∧ (¬b = true → K s)
theorem warn_iff {β : Type} {m e o w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : WarnAt m e o w s y K ↔ y = Then (warnM m e o w s) k := by
  unfold WarnAt warnM; simp only [bind_run, then_then, ite_run, then_ite]
  exact readP_iff fun _ _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff (bIn_iff fun _ _ => if_iff (h _ _) (if_iff (on_iff fun _ _ => meth_iff fun _ _ => h _ _) (h _ _))) (h _ _)

/-! ### __init__ (:184-229) -/
/-- `t.replace('r', 'w')` -/
def writing (t : T) : T := t.map fun c => if c = 114 then 119 else c
/-- `callable(v)` -/
def callableM (v : V) : M Bool := if isObj v = true then isA "callable" [v] else return false
def CallableAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → IsA "callable" [v] w s y K) ∧ (¬isObj v = true → K false s)
theorem callable_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : CallableAt v w s y K ↔ y = Then (callableM v w s) k := by unfold CallableAt callableM; rw [ite_run, then_ite]; exact if_iff (isA_iff h) (h _ _)
def modeX : X := valueX (cs "FileInput opening mode must be 'r' or 'rb'")
def hookX : X := valueX (cs "FileInput cannot use an opening hook in inplace mode")
def noCallX : X := valueX (cs "FileInput openhook must be callable")
def initM (a : Kinds × V × InArgs) : M V := do
  let o := a.2.1; let c := a.2.2
  let f ← filesM a.1 (dflt c.files .none)
  let _ ← putAll o [("_files", f), ("_inplace", dflt c.inplace (.bool false)), ("_backup", dflt c.backup (st "")), ("_savestdout", .none), ("_output", .none), ("_filename", .none), ("_startlineno", .int 0), ("_filelineno", .int 0), ("_file", .none),
    ("_isstdin", .bool false), ("_backupfilename", .none), ("_encoding", dflt c.encoding .none), ("_errors", dflt c.errors .none)]
  let m := dflt c.mode (st "r"); let h := dflt c.hook .none
  let _ ← warnM m (dflt c.encoding .none) h
  if (← Tm.oneOf m ["r", "rb"]) = true then do
    let _ ← setV o "_mode" m
    let _ ← setV o "_write_mode" (← textOr m (fun t => return .str (writing t)) (meth m "replace" [st "r", st "w"]))
    if (← truthM h) = true then do
      if (← truthM (dflt c.inplace (.bool false))) = true then raise hookX
      else if (← callableM h) = true then do let _ ← setV o "_openhook" h; return .none else raise noCallX
    else do let _ ← setV o "_openhook" h; return .none
  else raise modeX
/-- The fourteen attributes, the warning, the check of the mode, the two attributes for the mode and the checks of the hook, in this order: what is set before an exception stays. -/
def InitAt (a : Kinds × V × InArgs) (w : World) (s : S) (y : R V) : Prop := ∀ files, Arg a.2.2.files .none files → ∀ inplace, Arg a.2.2.inplace (.bool false) inplace → ∀ backup, Arg a.2.2.backup (.str []) backup →
  ∀ mode, Arg a.2.2.mode (.str (cs "r")) mode → ∀ hook, Arg a.2.2.hook .none hook → ∀ encoding, Arg a.2.2.encoding .none encoding → ∀ errors, Arg a.2.2.errors .none errors →
  let Done : S → Prop := fun s => Put a.2.1 "_openhook" hook w s y fun s => y = (.ok .none, s)
  let Mode : V → S → Prop := fun m s => Put a.2.1 "_write_mode" m w s y fun s => Truth hook w s y fun b s =>
    (b = true → Truth inplace w s y fun b s => (b = true → y = (.error (valueX (cs "FileInput cannot use an opening hook in inplace mode")), s)) ∧
      (¬b = true → CallableAt hook w s y fun b s => (b = true → Done s) ∧ (¬b = true → y = (.error (valueX (cs "FileInput openhook must be callable")), s)))) ∧ (¬b = true → Done s)
  FilesAt a.1 files w s y fun f s => Puts a.2.1 w y (fun s => WarnAt mode encoding hook w s y fun s =>
    Tm.OneOf mode w y (fun b s => (b = true → Put a.2.1 "_mode" mode w s y fun s => TextOr mode (fun t => Mode (.str (t.map fun c => if c = 114 then 119 else c)) s) (Meth mode "replace" [.str (cs "r"), .str (cs "w")] w s y Mode)) ∧
      (¬b = true → y = (.error (valueX (cs "FileInput opening mode must be 'r' or 'rb'")), s))) ["r", "rb"] s)
    [("_files", f), ("_inplace", inplace), ("_backup", backup), ("_savestdout", .none), ("_output", .none), ("_filename", .none), ("_startlineno", .int 0), ("_filelineno", .int 0), ("_file", .none), ("_isstdin", .bool false), ("_backupfilename", .none), ("_encoding", encoding), ("_errors", errors)] s
theorem init_iff {a w s y} : InitAt a w s y ↔ y = initM a w s := by
  obtain ⟨q, o, c⟩ := a
  unfold InitAt initM
  rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  simp only [bind_run, ite_run]
  refine files_iff fun _ _ => puts_iff fun _ => warn_iff fun _ _ => Tm.oneOf_iff fun _ _ => if_iff (put_iff fun _ _ => ?_) Iff.rfl
  have go : ∀ m s, (Put o "_write_mode" m w s y fun s => Truth (dflt c.hook .none) w s y fun b s =>
      (b = true → Truth (dflt c.inplace (.bool false)) w s y fun b s => (b = true → y = (.error (valueX (cs "FileInput cannot use an opening hook in inplace mode")), s)) ∧
        (¬b = true → CallableAt (dflt c.hook .none) w s y fun b s => (b = true → Put o "_openhook" (dflt c.hook .none) w s y fun s => y = (.ok .none, s)) ∧ (¬b = true → y = (.error (valueX (cs "FileInput openhook must be callable")), s)))) ∧
      (¬b = true → Put o "_openhook" (dflt c.hook .none) w s y fun s => y = (.ok .none, s))) ↔ _ := fun m s =>
    put_iff fun _ _ => truth_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff Iff.rfl (callable_iff fun _ _ => if_iff (put_iff fun _ _ => Iff.rfl) Iff.rfl)) (put_iff fun _ _ => Iff.rfl)
  exact textOr_then (fun t => go _ _) (meth_iff fun _ _ => go _ _)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi
