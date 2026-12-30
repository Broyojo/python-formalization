import PyLean.TextLibs.Wh.Start

/-! Lib/site.py: the lines of the files, and how they are applied (:391-577), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The members l with their numbers from n on -/
def numbered (f : Nat → V → M Unit) : Nat → List V → M Unit | _, [] => return () | n, v :: l => do f n v; numbered f (n + 1) l
def Numbered (P : Nat → V → S → (S → Prop) → Prop) : Nat → List V → S → (S → Prop) → Prop | _, [], s, K => K s | n, v :: l, s, K => P n v s fun s => Numbered P (n + 1) l s K
theorem numbered_iff {β : Type} {f : Nat → V → M Unit} {P} {w} {y : R β} (hP : ∀ n v s K (k : Unit → S → R β), (∀ s, K s ↔ y = k () s) → (P n v s K ↔ y = Then (f n v w s) k)) :
    ∀ {l n s K} {k : Unit → S → R β}, (∀ s, K s ↔ y = k () s) → (Numbered P n l s K ↔ y = Then (numbered f n l w s) k)
  | [], _, _, _, _, h => h _
  | _ :: _, _, _, _, _, h => by unfold Numbered numbered; rw [bind_run, then_then]; exact hP _ _ _ _ _ fun _ => numbered_iff hP h
/-- `line = line.strip(); if not line or line.startswith("#"): continue`, and then the rest -/
def eachLine (v : V) (rest : V → M Unit) : M Unit := do let v ← stripM v; if (← truthM v) = true then do if (← begins "#" v) = true then return () else rest v else return ()
def LineLaw {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : S → Prop) (Rest : V → S → Prop) : Prop := Strip v w s y fun v s => Truth v w s y fun b s => (b = true → Begins "#" v w s y fun b s => (b = true → K s) ∧ (¬b = true → Rest v s)) ∧ (¬b = true → K s)
theorem eachLine_iff {β : Type} {v w s rest} {y : R β} {K Rest} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) (hr : ∀ v s, Rest v s ↔ y = Then (rest v w s) k) : LineLaw v w s y K Rest ↔ y = Then (eachLine v rest w s) k := by
  unfold LineLaw eachLine; simp only [bind_run, ite_run, then_then, then_ite]; exact strip_iff fun _ _ => truth_iff fun _ _ => if_iff (begins_iff fun _ _ => if_iff (h _) (hr _ _)) (h _)
/-- `o.setdefault(file, [])` with a new list -/
def listFor (d file : V) : M V := do let f ← readP d "setdefault"; let l ← newM 0 (V.list []); callV f [file, l]
def ListFor {β : Type} (d file : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ReadP d "setdefault" w s y fun f s => Called f [file, newV s 0 (V.list [])] [] w s y K
theorem listFor_iff {β : Type} {d f w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ListFor d f w s y K ↔ y = Then (listFor d f w s) k := by unfold ListFor listFor; simp only [bind_run, then_then, newM_run, then_ok]; exact readP_iff fun _ _ => called_iff h

/-! ### _read_pth_file, _read_start_file (:391-461) -/
def importish (v : V) : M Bool := edgeM "startswith" (fun t => decide (cs "import " <+: t ∨ cs "import\t" <+: t)) (V.list [st "import ", st "import\t"]) "a bytes-like object is required, not 'str'" v
def Importish {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Edge "startswith" (fun t => cs "import " <+: t ∨ cs "import\t" <+: t) (V.list [.str (cs "import "), .str (cs "import\t")]) "a bytes-like object is required, not 'str'" v w s y K
theorem importish_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : Importish v w s y K ↔ y = Then (importish v w s) k := edge_iff (fun _ => decide_eq_true_iff.symm) h
/-- a is self and sitedir. -/
def pthLine (a : V × V) (file : V) (n : Nat) (v : V) : M Unit := eachLine v fun v => do
  if (← importish v) = true then do
    let _ ← call "_warn_future_us" [st "import lines in .pth files are silently ignored"] [(cs "remove", V.list [.int 3, .int 18])]
    let _ ← call "_warn_future_us" [st "import lines in .pth files are noisily ignored"] [(cs "remove", V.list [.int 3, .int 20])]
    let _ ← meth (← listFor (← readP a.1 "_importexecs") file) "append" [v]; return ()
  else do
    match ← tryE (dirOf [a.2, v]) ["Exception"] with
    | .inl e => do let r ← repA file; let x ← repA v; let _ ← told (cs "Error in " ++ (r ++ (cs ", line " ++ (Bd.num n ++ (cs ": " ++ x))))) [excObj e]; return ()
    | .inr (d, c) => do
      if (← inM c (← readP a.1 "_known_paths")) = true then do let r ← repA file; let x ← fmtA d; let _ ← told (cs "In " ++ (r ++ (cs ", line " ++ (Bd.num n ++ (cs ": skipping duplicate sys.path entry: " ++ x))))); return ()
      else do let _ ← meth (← readP a.1 "_path_entries") "append" [V.list [file, d]]; let _ ← meth (← readP a.1 "_known_paths") "add" [c]; return ()
def PthLine {β : Type} (a : V × V) (file : V) (w : World) (y : R β) (n : Nat) (v : V) (s : S) (K : S → Prop) : Prop := LineLaw v w s y K fun v s => Importish v w s y fun b s =>
  (b = true → On (w.ask "_warn_future_us" [.str (cs "import lines in .pth files are silently ignored")] s [(cs "remove", V.list [.int 3, .int 18])]) y fun _ s => On (w.ask "_warn_future_us" [.str (cs "import lines in .pth files are noisily ignored")] s [(cs "remove", V.list [.int 3, .int 20])]) y fun _ s =>
    ReadP a.1 "_importexecs" w s y fun d s => ListFor d file w s y fun l s => Meth l "append" [v] w s y fun _ s => K s) ∧
  (¬b = true → Attempt (fun x => DirOf [a.2, v] w s x fun d c s => x = (.ok (d, c), s)) ["Exception"] y
    (fun e s => RepW w y .whole file s fun r s => RepW w y .whole v s fun x s => On (w.ask "_trace" [.str (cs "Error in " ++ (r ++ (cs ", line " ++ (Bd.num n ++ (cs ": " ++ x))))), excObj e] s) y fun _ s => K s)
    fun p s => ReadP a.1 "_known_paths" w s y fun q s => InAt p.2 q w s y fun b s =>
      (b = true → RepW w y .whole file s fun r s => FmtA p.1 w s y fun x s => On (w.ask "_trace" [.str (cs "In " ++ (r ++ (cs ", line " ++ (Bd.num n ++ (cs ": skipping duplicate sys.path entry: " ++ x)))))] s) y fun _ s => K s) ∧
      (¬b = true → ReadP a.1 "_path_entries" w s y fun q s => Meth q "append" [V.list [file, p.1]] w s y fun _ s => ReadP a.1 "_known_paths" w s y fun q s => Meth q "add" [p.2] w s y fun _ s => K s))
theorem pthLine_iff {β : Type} {a file w} {y : R β} (n v s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : PthLine a file w y n v s K ↔ y = Then (pthLine a file n v w s) k := by
  unfold PthLine pthLine told; refine eachLine_iff h fun v s => ?_; simp only [bind_run, ite_run, then_then, then_ite, tryE_run, then_else]
  refine importish_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => listFor_iff fun _ _ => meth_iff fun _ _ => h _) (attempt_iff (fun _ => ?_) (fun _ _ => repW_iff fun _ _ => repW_iff fun _ _ => on_iff fun _ _ => h _) fun _ _ => ?_)
  · exact (dirOf_iff (k := fun p s => (.ok p, s)) fun _ _ _ => Iff.rfl).trans (by rw [then_pure])
  · exact readP_iff fun _ _ => in_iff fun _ _ => if_iff (repW_iff fun _ _ => fmtA_iff fun _ _ => on_iff fun _ _ => h _) (readP_iff fun _ _ => meth_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => h _)
/-- a is self, sitedir and name. -/
def readPth (a : V × V × V) : M V := do
  let (l, file) ← unpackTwo (← call "_read_pthstart_file" [a.2.1, a.2.2, st ".pth"])
  if l = .none then return .none else do numbered (pthLine (a.1, a.2.1) file) 1 (← iterM l); return .none
def ReadPthAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_read_pthstart_file" [a.2.1, a.2.2, .str (cs ".pth")] s) y fun p s => UnpackTwo p w s y fun l file s =>
  (l = .none → y = (.ok .none, s)) ∧ (¬l = .none → Iter l w s y fun l s => Numbered (PthLine (a.1, a.2.1) file w y) 1 l s fun s => y = (.ok .none, s))
theorem readPth_iff {a w s y} : ReadPthAt a w s y ↔ y = readPth a w s := by
  unfold ReadPthAt readPth; simp only [bind_run, ite_run]; exact on_iff fun _ _ => unpackTwo_iff fun _ _ _ => if_iff Iff.rfl (iter_iff fun _ _ => numbered_iff (fun n v s K k h => pthLine_iff n v s K k h) fun _ => Iff.rfl)
def startLine (l v : V) : M Unit := eachLine v fun v => do let _ ← meth l "append" [v]; return ()
def StartLine {β : Type} (l : V) (w : World) (y : R β) (v : V) (s : S) (K : S → Prop) : Prop := LineLaw v w s y K fun v s => Meth l "append" [v] w s y fun _ s => K s
theorem startLine_iff {β : Type} {l w} {y : R β} (v s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : StartLine l w y v s K ↔ y = Then (startLine l v w s) k := eachLine_iff h fun _ _ => by rw [bind_run, then_then]; exact meth_iff fun _ _ => h _
def readStartFile (a : V × V × V) : M V := do
  let (l, file) ← unpackTwo (← call "_read_pthstart_file" [a.2.1, a.2.2, st ".start"])
  if l = .none then return .none else do let e ← listFor (← readP a.1 "_entrypoints") file; Ut.eachM (startLine e) (← iterM l); return .none
def ReadStartFileAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_read_pthstart_file" [a.2.1, a.2.2, .str (cs ".start")] s) y fun p s => UnpackTwo p w s y fun l file s =>
  (l = .none → y = (.ok .none, s)) ∧ (¬l = .none → ReadP a.1 "_entrypoints" w s y fun d s => ListFor d file w s y fun e s => Iter l w s y fun l s => Ut.Each (StartLine e w y) l s fun s => y = (.ok .none, s))
theorem readStartFile_iff {a w s y} : ReadStartFileAt a w s y ↔ y = readStartFile a w s := by
  unfold ReadStartFileAt readStartFile; simp only [bind_run, ite_run]; exact on_iff fun _ _ => unpackTwo_iff fun _ _ _ => if_iff Iff.rfl (readP_iff fun _ _ => listFor_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun v s K k h => startLine_iff v s K k h) fun _ => Iff.rfl)

/-! ### _extend_syspath, _exec_imports, _execute_start_entrypoints (:475-577) -/
def addPath (v : V) : M Unit := do let p ← readP sysV "path"; let _ ← meth p "append" [v]; return ()
def extendOne (v : V) : M Unit := do
  let (f, d) ← unpackTwo v
  if (← inM d (← readP sysV "path")) = true then return ()
  else if f = .none then addPath d
  else do
    if (← truthM (← call "os.path.exists" [d])) = true then do let x ← fmtA d; let z ← fmtA f; let _ ← told (cs "Extending sys.path with " ++ (x ++ (cs " from " ++ z))); addPath d
    else do let z ← fmtA f; let x ← fmtA d; let _ ← call "_print_error" [.str (cs "In " ++ (z ++ (cs ": " ++ (x ++ cs " does not exist; skipping sys.path append"))))]; return ()
def ExtendOne {β : Type} (w : World) (y : R β) (v : V) (s : S) (K : S → Prop) : Prop := UnpackTwo v w s y fun f d s => ReadP (.meth (cs "sys")) "path" w s y fun p s => InAt d p w s y fun b s => (b = true → K s) ∧ (¬b = true →
  let Add : S → Prop := fun s => ReadP (.meth (cs "sys")) "path" w s y fun p s => Meth p "append" [d] w s y fun _ s => K s
  (f = .none → Add s) ∧ (¬f = .none → On (w.ask "os.path.exists" [d] s) y fun b s => Truth b w s y fun b s =>
    (b = true → FmtA d w s y fun x s => FmtA f w s y fun z s => On (w.ask "_trace" [.str (cs "Extending sys.path with " ++ (x ++ (cs " from " ++ z)))] s) y fun _ s => Add s) ∧
    (¬b = true → FmtA f w s y fun z s => FmtA d w s y fun x s => On (w.ask "_print_error" [.str (cs "In " ++ (z ++ (cs ": " ++ (x ++ cs " does not exist; skipping sys.path append"))))] s) y fun _ s => K s)))
theorem extendOne_iff {β : Type} {w} {y : R β} (v s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : ExtendOne w y v s K ↔ y = Then (extendOne v w s) k := by
  unfold ExtendOne extendOne addPath told; simp only [bind_run, ite_run, then_then, then_ite]
  have go : ∀ d s, (ReadP (.meth (cs "sys")) "path" w s y fun p s => Meth p "append" [d] w s y fun _ s => K s) ↔ _ := fun d s => readP_iff fun _ _ => meth_iff fun _ _ => h _
  exact unpackTwo_iff fun _ _ _ => readP_iff fun _ _ => in_iff fun _ _ => if_iff (h _) (if_iff (go _ _) (on_iff fun _ _ => truth_iff fun _ _ => if_iff (fmtA_iff fun _ _ => fmtA_iff fun _ _ => on_iff fun _ _ => go _ _) (fmtA_iff fun _ _ => fmtA_iff fun _ _ => on_iff fun _ _ => h _)))
def extendPath (o : V) : M V := do Ut.eachM extendOne (← iterM (← readP o "_path_entries")); return .none
def ExtendPathAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_path_entries" w s y fun l s => Iter l w s y fun l s => Ut.Each (ExtendOne w y) l s fun s => y = (.ok .none, s)
theorem extendPath_iff {a w s y} : ExtendPathAt a w s y ↔ y = extendPath a w s := by unfold ExtendPathAt extendPath; simp only [bind_run]; exact readP_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun v s K k h => extendOne_iff v s K k h) fun _ => Iff.rfl
/-- The names of the frame that exec(line) runs in and that the source sets for the lines: sitedir and fullname (:507-519) -/
def frameOf (dir file : V) : Names := [(cs "sitedir", dir), (cs "fullname", file)]
def execLine (dir : V) (file : T) (v : V) : M Unit := do
  match ← tryE (do let x ← fmtA v; let _ ← told (cs "Exec'ing from " ++ (file ++ (cs ": " ++ x))); call "exec" [v] (frameOf dir (.str file))) ["Exception"] with
  | .inr _ => return () | .inl e => do let x ← fmtA v; let _ ← call "_print_error" [.str (cs "Error in import line from " ++ (file ++ (cs ": " ++ x))), excObj e]; return ()
def ExecLine {β : Type} (dir : V) (file : T) (w : World) (y : R β) (v : V) (s : S) (K : S → Prop) : Prop := Attempt (fun r => FmtA v w s r fun x s => On (w.ask "_trace" [.str (cs "Exec'ing from " ++ (file ++ (cs ": " ++ x)))] s) r fun _ s => On (w.ask "exec" [v] s [(cs "sitedir", dir), (cs "fullname", .str file)]) r fun v s => r = (.ok v, s)) ["Exception"] y
  (fun e s => FmtA v w s y fun x s => On (w.ask "_print_error" [.str (cs "Error in import line from " ++ (file ++ (cs ": " ++ x))), excObj e] s) y fun _ s => K s) fun _ s => K s
theorem execLine_iff {β : Type} {d f w} {y : R β} (v s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : ExecLine d f w y v s K ↔ y = Then (execLine d f v w s) k := by
  unfold ExecLine execLine told frameOf; simp only [bind_run, tryE_run, then_then, then_else]
  exact attempt_iff (fun _ => fmtA_iff fun _ _ => on_iff fun _ _ => call_endK) (fun _ _ => fmtA_iff fun _ _ => on_iff fun _ _ => h _) fun _ _ => h _
  where call_endK {f a kw w s} {r : R V} : On (World.ask w f a s kw) r (fun v s => r = (.ok v, s)) ↔ r = call f a kw w s := by rw [on_iff fun _ _ => Iff.rfl, then_pure]; exact Iff.rfl
/-- A name that is None or a number has no rpartition. -/
def noPartX (f : V) : X := if plain f = true then builtinX "AttributeError" [] (cs "'" ++ (kindName f ++ cs "' object has no attribute 'rpartition'")) else badShape
/-- One file with its lines; its name is a text t: `t.rpartition(".")` gives a name n, "." and "pth" just when t is n + ".pth". -/
def execFile (o v : V) : M Unit := do
  let (f, l) ← unpackTwo v; let dir ← call "os.path.dirname" [f]
  textOr f (fun t => do
    if cs ".pth" <:+ t then do
      let n := t.take (t.length - 4)
      if (← inM (.str (n ++ cs ".start")) (← readP o "_entrypoints")) = true then do let _ ← told (cs "import lines in " ++ (t ++ (cs " are suppressed due to matching " ++ (n ++ cs ".start file.")))); return ()
      else do let _ ← told (cs "import lines in " ++ (t ++ (cs " are deprecated, use entry points in a " ++ (n ++ cs ".start file instead.")))); Ut.eachM (execLine dir t) (← iterM l)
    else raise (builtinX "AssertionError" [] (cs "Bad startup filename: " ++ t))) (raise (noPartX f))
def ExecFile {β : Type} (o : V) (w : World) (y : R β) (v : V) (s : S) (K : S → Prop) : Prop := UnpackTwo v w s y fun f l s => On (w.ask "os.path.dirname" [f] s) y fun dir s => TextOr f (fun t =>
  (∀ n, t = n ++ cs ".pth" → ReadP o "_entrypoints" w s y fun e s => InAt (.str (n ++ cs ".start")) e w s y fun b s =>
    (b = true → On (w.ask "_trace" [.str (cs "import lines in " ++ (t ++ (cs " are suppressed due to matching " ++ (n ++ cs ".start file."))))] s) y fun _ s => K s) ∧
    (¬b = true → On (w.ask "_trace" [.str (cs "import lines in " ++ (t ++ (cs " are deprecated, use entry points in a " ++ (n ++ cs ".start file instead."))))] s) y fun _ s => Iter l w s y fun l s => Ut.Each (ExecLine dir t w y) l s K)) ∧
  ((¬∃ n, t = n ++ cs ".pth") → y = (.error (builtinX "AssertionError" [] (cs "Bad startup filename: " ++ t)), s))) (y = (.error (noPartX f), s))
theorem pth_two {t : T} {A : T → Prop} {B : Prop} : ((∀ n, t = n ++ cs ".pth" → A n) ∧ ((¬∃ n, t = n ++ cs ".pth") → B)) ↔ ((cs ".pth" <:+ t → A (t.take (t.length - 4))) ∧ (¬cs ".pth" <:+ t → B)) := by
  have e : ∀ n : T, (n ++ cs ".pth").take ((n ++ cs ".pth").length - 4) = n := fun n => by rw [List.length_append, show (cs ".pth").length = 4 from rfl, Nat.add_sub_cancel, List.take_left]
  constructor
  · rintro ⟨a, b⟩; exact ⟨fun ⟨n, h⟩ => (by have := a n h.symm; rw [← h, e]; exact this), fun h => b fun ⟨n, g⟩ => h ⟨n, g.symm⟩⟩
  · rintro ⟨a, b⟩; refine ⟨fun n h => ?_, fun h => b fun ⟨n, g⟩ => h ⟨n, g.symm⟩⟩; have := a ⟨n, h.symm⟩; rw [h, e] at this; exact this
theorem execFile_iff {β : Type} {o w} {y : R β} (v s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : ExecFile o w y v s K ↔ y = Then (execFile o v w s) k := by
  unfold ExecFile execFile; simp only [bind_run, then_then]; refine unpackTwo_iff fun f l s => on_iff fun dir s => textOr_then (fun t => ?_) Iff.rfl
  rw [pth_two, ite_run, then_ite]; refine if_iff ?_ Iff.rfl; unfold told; simp only [bind_run, ite_run, then_then, then_ite]
  exact readP_iff fun _ _ => in_iff fun _ _ => if_iff (on_iff fun _ _ => h _) (on_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun v s K k h => execLine_iff v s K k h) h)
def execImports (o : V) : M V := do let i ← meth (← readP o "_importexecs") "items"; Ut.eachM (execFile o) (← iterM i); return .none
def ExecImportsAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_importexecs" w s y fun d s => Meth d "items" [] w s y fun i s => Iter i w s y fun l s => Ut.Each (ExecFile o w y) l s fun s => y = (.ok .none, s)
theorem execImports_iff {a w s y} : ExecImportsAt a w s y ↔ y = execImports a w s := by unfold ExecImportsAt execImports; simp only [bind_run]; exact readP_iff fun _ _ => meth_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun v s K k h => execFile_iff v s K k h) fun _ => Iff.rfl
def pointOne (f v : V) : M Unit := do
  match ← tryE (do let x ← fmtA v; let z ← fmtA f; let _ ← told (cs "Executing entry point: " ++ (x ++ (cs " from " ++ z))); call "pkgutil.resolve_name" [v] [(cs "strict", .bool true)]) ["Exception"] with
  | .inl e => do
    if e.is "ValueError" = true then do let z ← fmtA f; let x ← repA v; let _ ← call "_print_error" [.str (cs "Invalid entry point syntax in " ++ (z ++ (cs ": " ++ x))), excObj e]; return ()
    else do let x ← fmtA v; let z ← fmtA f; let _ ← call "_print_error" [.str (cs "Error resolving entry point " ++ (x ++ (cs " from " ++ z))), excObj e]; return ()
  | .inr c => do
    match ← tryE (callV c) ["Exception"] with
    | .inr _ => return () | .inl e => do let x ← fmtA v; let z ← fmtA f; let _ ← call "_print_error" [.str (cs "Error in entry point " ++ (x ++ (cs " from " ++ z))), excObj e]; return ()
def PointOne {β : Type} (f : V) (w : World) (y : R β) (v : V) (s : S) (K : S → Prop) : Prop :=
  Attempt (fun r => FmtA v w s r fun x s => FmtA f w s r fun z s => On (w.ask "_trace" [.str (cs "Executing entry point: " ++ (x ++ (cs " from " ++ z)))] s) r fun _ s => On (w.ask "pkgutil.resolve_name" [v] s [(cs "strict", .bool true)]) r fun v s => r = (.ok v, s)) ["Exception"] y
    (fun e s => (e.is "ValueError" = true → FmtA f w s y fun z s => RepW w y .whole v s fun x s => On (w.ask "_print_error" [.str (cs "Invalid entry point syntax in " ++ (z ++ (cs ": " ++ x))), excObj e] s) y fun _ s => K s) ∧
      (¬e.is "ValueError" = true → FmtA v w s y fun x s => FmtA f w s y fun z s => On (w.ask "_print_error" [.str (cs "Error resolving entry point " ++ (x ++ (cs " from " ++ z))), excObj e] s) y fun _ s => K s))
    fun c s => Attempt (fun r => Called c [] [] w s r fun v s => r = (.ok v, s)) ["Exception"] y (fun e s => FmtA v w s y fun x s => FmtA f w s y fun z s => On (w.ask "_print_error" [.str (cs "Error in entry point " ++ (x ++ (cs " from " ++ z))), excObj e] s) y fun _ s => K s) fun _ s => K s
theorem pointOne_iff {β : Type} {f w} {y : R β} (v s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : PointOne f w y v s K ↔ y = Then (pointOne f v w s) k := by
  unfold PointOne pointOne told; simp only [bind_run, tryE_run, then_then, then_else, ite_run, then_ite]
  refine attempt_iff (fun _ => fmtA_iff fun _ _ => fmtA_iff fun _ _ => on_iff fun _ _ => execLine_iff.call_endK) (fun _ _ => if_iff (fmtA_iff fun _ _ => repW_iff fun _ _ => on_iff fun _ _ => h _) (fmtA_iff fun _ _ => fmtA_iff fun _ _ => on_iff fun _ _ => h _)) fun _ _ => ?_
  exact attempt_iff (fun _ => called_end) (fun _ _ => fmtA_iff fun _ _ => fmtA_iff fun _ _ => on_iff fun _ _ => h _) fun _ _ => h _
def pointFile (v : V) : M Unit := do let (f, l) ← unpackTwo v; Ut.eachM (pointOne f) (← iterM l)
def PointFile {β : Type} (w : World) (y : R β) (v : V) (s : S) (K : S → Prop) : Prop := UnpackTwo v w s y fun f l s => Iter l w s y fun l s => Ut.Each (PointOne f w y) l s K
theorem pointFile_iff {β : Type} {w} {y : R β} (v s) (K : S → Prop) (k : Unit → S → R β) (h : ∀ s, K s ↔ y = k () s) : PointFile w y v s K ↔ y = Then (pointFile v w s) k := by unfold PointFile pointFile; simp only [bind_run, then_then]; exact unpackTwo_iff fun _ _ _ => iter_iff fun _ _ => Ut.each_iff (fun v s K k h => pointOne_iff v s K k h) h
def startPoints (o : V) : M V := do let i ← meth (← readP o "_entrypoints") "items"; Ut.eachM pointFile (← iterM i); return .none
def StartPointsAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_entrypoints" w s y fun d s => Meth d "items" [] w s y fun i s => Iter i w s y fun l s => Ut.Each (PointFile w y) l s fun s => y = (.ok .none, s)
theorem startPoints_iff {a w s y} : StartPointsAt a w s y ↔ y = startPoints a w s := by unfold StartPointsAt startPoints; simp only [bind_run]; exact readP_iff fun _ _ => meth_iff fun _ _ => iter_iff fun _ _ => Ut.each_iff (fun v s K k h => pointFile_iff v s K k h) fun _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
