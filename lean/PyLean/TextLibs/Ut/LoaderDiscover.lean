import PyLean.TextLibs.Ut.LoaderFind
import PyLean.TextLibs.Ut.LoaderName

/-! Lib/unittest/loader.py, fifth part: discover (:236-347), with its law. sys.path and sys.builtin_module_names are attributes of the state. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### sys.path -/
def noSys (n : String) : X := noModAttr n
where noModAttr (n : String) : X := builtinX "AttributeError" [] (cs "module 'sys' has no attribute '" ++ (cs n ++ cs "'"))
def sysList (n : String) : M (List V) := do listU (← heldM ("sys." ++ n) (noSys n))
def SysList {β : Type} (n : String) (s : S) (y : R β) (K : List V → Prop) : Prop := Held s ("sys." ++ n) (noSys n) y fun v => IsList v s y K
theorem sysList_iff {β : Type} {n w} {s : S} {y : R β} {K} {k : List V → S → R β} (h : ∀ l, K l ↔ y = k l s) : SysList n s y K ↔ y = Then (sysList n w s) k := by unfold SysList sysList; rw [bind_run, then_then]; exact held_iff fun _ => list_iff h
/-- `if v not in sys.path: sys.path.insert(0, v)` -/
def pathFirst (v : V) : M Unit := do let l ← sysList "path"; if v ∈ l then return () else setIn "sys.path" (V.list (v :: l))
def PathFirst {β : Type} (v : V) (s : S) (y : R β) (K : S → Prop) : Prop := SysList "path" s y fun l => (v ∈ l → K s) ∧ (¬v ∈ l → K (s.putIn (cs "sys.path") (V.list (v :: l))))
theorem pathFirst_iff {β : Type} {v w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : PathFirst v s y K ↔ y = Then (pathFirst v w s) k := by
  unfold PathFirst pathFirst; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]; exact sysList_iff fun _ => if_iff (h _) (by rw [setIn_run, then_ok]; exact h _)
/-- `sys.path.remove(v)`: the first one that is v -/
def noneToRemove : X := valueX (cs "list.remove(x): x not in list")
def pathDrop (v : V) : M Unit := do let l ← sysList "path"; if v ∈ l then setIn "sys.path" (V.list (l.erase v)) else raise noneToRemove
def PathDrop {β : Type} (v : V) (s : S) (y : R β) (K : S → Prop) : Prop := SysList "path" s y fun l => (∀ a b, l = a ++ v :: b → ¬v ∈ a → K (s.putIn (cs "sys.path") (V.list (a ++ b)))) ∧ (¬v ∈ l → y = (.error noneToRemove, s))
theorem pathDrop_iff {β : Type} {v w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : PathDrop v s y K ↔ y = Then (pathDrop v w s) k := by
  unfold PathDrop pathDrop; simp only [bind_run, then_then, ite_run, then_ite, raise_run]; refine sysList_iff fun l => ?_
  by_cases q : v ∈ l
  · rw [if_pos q, setIn_run, then_ok]
    obtain ⟨a, b, h1, h2, h3⟩ := List.exists_erase_eq q
    refine ⟨fun l' => ?_, fun l' => ⟨fun a' b' e n => ?_, fun r => absurd q r⟩⟩
    · rw [h3]; exact (h _).1 (l'.1 a b h2 h1)
    · rw [e, List.erase_append_right _ n, List.erase_cons_head] at l'; exact (h _).2 l'
  · rw [if_neg q]; exact ⟨fun l' => l'.2 q, fun l' => ⟨fun a b e _ => absurd (by rw [e]; simp) q, fun _ => l'⟩⟩

/-! ### The directories of a namespace package -/
/-- `t.split(sep)[0]` for a sep that is not empty: what stands before the first place where sep is, or all of t -/
def beforeT (sep : T) : T → T | [] => [] | c :: t => if sep <+: c :: t then [] else c :: beforeT sep t
def Before' (sep t r : T) : Prop := (∃ q, t = r ++ sep ++ q ∧ ∀ a b, t = a ++ sep ++ b → r.length ≤ a.length) ∨ ((¬∃ a b, t = a ++ sep ++ b) ∧ r = t)
theorem before_is {sep : T} (hs : sep ≠ []) : ∀ t, Before' sep t (beforeT sep t)
  | [] => .inr ⟨fun ⟨a, b, h⟩ => hs (by have := congrArg List.length h; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)), rfl⟩
  | c :: t => by
    unfold beforeT; split
    · rename_i h; obtain ⟨q, h⟩ := h; exact .inl ⟨q, by simp [h], fun _ _ _ => Nat.zero_le _⟩
    · rename_i h
      have step : ∀ a b, c :: t = a ++ sep ++ b → ∃ a', a = c :: a' ∧ t = a' ++ sep ++ b := fun a b e => by
        cases a with
        | nil => exact absurd ⟨b, by simpa using e.symm⟩ h
        | cons x a => simp only [List.cons_append, List.cons.injEq] at e; exact ⟨a, by rw [e.1], e.2⟩
      rcases before_is hs t with ⟨q, h1, h2⟩ | ⟨h1, h2⟩
      · refine .inl ⟨q, by simp only [List.cons_append]; rw [← h1], fun a b e => ?_⟩
        obtain ⟨a', q1, q2⟩ := step a b e; subst q1; have := h2 a' b q2; simpa using this
      · refine .inr ⟨fun ⟨a, b, e⟩ => ?_, by rw [h2]⟩
        obtain ⟨a', _, q2⟩ := step a b e; exact h1 ⟨a', b, q2⟩
theorem before_iff' {sep t r : T} (hs : sep ≠ []) : Before' sep t r ↔ r = beforeT sep t := by
  refine ⟨fun h => ?_, fun h => h ▸ before_is hs t⟩
  rcases h with ⟨q, h1, h2⟩ | ⟨h1, h2⟩ <;> rcases before_is hs t with ⟨q', h3, h4⟩ | ⟨h3, h4⟩
  · have a := h2 _ _ h3; have b := h4 _ _ h1
    have e := h1.symm.trans h3; simp only [List.append_assoc] at e
    exact (List.append_inj e (Nat.le_antisymm a b)).1
  · exact absurd ⟨_, _, h1⟩ h3
  · exact absurd ⟨_, _, h3⟩ h1
  · rw [h2, h4]
def emptySepX : X := valueX (cs "empty separator")
/-- The directories l of the namespace package m -/
def spaces' (m pattern : V) (top : T) (implicit : Bool) : List V → List V → M (List V)
  | [], out => return out
  | p :: l, out => do
    let t ← asT p
    if implicit = false ∧ ¬top <+: t then spaces' m pattern top implicit l out else do
      let n ← asT (← readP m "__name__")
      if n = [] then raise emptySepX else do
        set "self._top_level_dir" (.str (beforeT (n.map fun a => if a = 46 then 47 else a) t))
        let r ← iterM (← call "self._find_tests" [.str t, pattern] [(cs "namespace", .bool true)])
        spaces' m pattern top implicit l (out ++ r)
def Spaces' (m pattern : V) (top : T) (implicit : Bool) (w : World) (y : R V) (K : List V → S → Prop) : List V → List V → S → Prop
  | [], out, s => K out s
  | p :: l, out, s => AsT p s y fun t => (implicit = false ∧ ¬top <+: t → Spaces' m pattern top implicit w y K l out s) ∧ (¬(implicit = false ∧ ¬top <+: t) → ReadP m "__name__" w s y fun n s => AsT n s y fun n =>
      (n = [] → y = (.error emptySepX, s)) ∧ (¬n = [] → ∀ sep, Swap 46 47 n sep → ∀ d, Before' sep t d → On (w.ask "self._find_tests" [.str t, pattern] (s.put [(cs "self._top_level_dir", .str d)]) [(cs "namespace", .bool true)]) y fun r s =>
        Iter r w s y fun r s => Spaces' m pattern top implicit w y K l (out ++ r) s))
theorem spaces'_iff {m q top i w} {y : R V} {K} {k : List V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l out s}, Spaces' m q top i w y K l out s ↔ y = Then (spaces' m q top i l out w s) k
  | [], _, _ => h _ _
  | p :: l, _, _ => by
    unfold Spaces' spaces'; simp only [bind_run, then_then, ite_run, then_ite, raise_run, then_set]
    refine asT_iff fun _ => if_iff (spaces'_iff h) (readP_iff fun _ _ => asT_iff fun n => if_iff2 (fun _ => Iff.rfl) fun hn => ?_)
    refine (one_iff fun _ => swap_iff).trans ((one_iff fun _ => before_iff' (by simpa using hn)).trans ?_)
    exact on_iff fun _ _ => iter_iff fun _ _ => spaces'_iff h

/-! ### discover -/
/-- What the first part finds: that the start cannot be imported; the tests of a namespace package; or the directory to look into -/
inductive Start | bad | tests (l : List V) | dir (d : V)
def builtinNameX : X := typeX (cs "Can not use builtin modules as dotted module names")
def cannotX (t : T) : X := typeX (cs "don't know how to discover from " ++ t)
def noStartX (t : T) : X := importX (cs "Start directory is not importable: " ++ t)
/-- A module without a file: m is a namespace package or an error. -/
def noFile (m pattern : V) (top : T) (implicit : Bool) : M Start := do
  let spec ← getOrRaise m
  if (← (do if (← truthM spec) = true then return decide (¬(← readP spec "submodule_search_locations") = .none) else return false : M Bool)) = true then do
    let l ← iterM (← readP m "__path__")
    let r ← spaces' m pattern top implicit l []
    if implicit = true then do pathDrop (.str top); return .tests r else return .tests r
  else do
    let n ← readP m "__name__"
    if n ∈ (← sysList "builtin_module_names") then raise builtinNameX else do raise (cannotX (← reprM m))
where getOrRaise (m : V) : M V := getOr m "__spec__" .none
def NoFile (m pattern : V) (top : T) (implicit : Bool) (w : World) (s : S) (y : R V) (K : Start → S → Prop) : Prop :=
  let Error (s : S) : Prop := ReadP m "__name__" w s y fun n s => SysList "builtin_module_names" s y fun l => (n ∈ l → y = (.error builtinNameX, s)) ∧ (¬n ∈ l → Repr m w s y fun t s => y = (.error (cannotX t), s))
  GetOr m "__spec__" .none w s y fun spec s => Truth spec w s y fun b s => (b = true → ReadP spec "submodule_search_locations" w s y fun q s => (¬q = .none → ReadP m "__path__" w s y fun l s => Iter l w s y fun l s =>
    Spaces' m pattern top implicit w y (fun r s => (implicit = true → PathDrop (.str top) s y fun s => K (.tests r) s) ∧ (¬implicit = true → K (.tests r) s)) l [] s) ∧ (¬¬q = .none → Error s)) ∧ (¬b = true → Error s)
theorem noFile_iff {m q top i w s y K} {k : Start → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : NoFile m q top i w s y K ↔ y = Then (noFile m q top i w s) k := by
  unfold NoFile noFile noFile.getOrRaise; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok, raise_run, decide_eq_true_eq, Bool.false_eq_true, if_false]
  have err : ∀ s, (ReadP m "__name__" w s y fun n s => SysList "builtin_module_names" s y fun l => (n ∈ l → y = (.error builtinNameX, s)) ∧ (¬n ∈ l → Repr m w s y fun t s => y = (.error (cannotX t), s))) ↔
      y = Then (readP m "__name__" w s) fun n s => Then (sysList "builtin_module_names" w s) fun l s => if n ∈ l then (.error builtinNameX, s) else Then (reprM m w s) fun t s => (.error (cannotX t), s) :=
    fun s => readP_iff fun _ _ => sysList_iff (w := w) fun _ => if_iff Iff.rfl (repr_iff fun _ _ => Iff.rfl)
  exact getOr_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff (readP_iff fun _ _ => iter_iff fun _ _ => spaces'_iff fun _ _ => if_iff (pathDrop_iff fun _ => h _ _) (h _ _)) (err _)) (err _)
/-- `sys.modules[start_dir]` with a file: its directory is the start; without a top directory the one above the first package is taken. -/
def withFile (start m : V) (top : T) (implicit : Bool) : M Start := do
  let first ← firstPart start
  let d ← call "os.path.abspath" [← call "os.path.dirname" [← readP m "__file__"]]
  if implicit = true then do
    if (← readP (← call "sys.modules.__getitem__" [.str first]) "__file__") = .none then do
      let t ← call "os.path.dirname" [← readP m "__file__"]
      set "self._top_level_dir" t
      pathFirst t
      pathDrop (.str top)
      return .dir d
    else do
      let t ← call "self._get_directory_containing_module" [.str first]
      set "self._top_level_dir" t
      pathDrop (.str top)
      return .dir d
  else return .dir d
where firstPart (start : V) : M T := do return (splitDots (← asT start)).headD []
def WithFile (start m : V) (top : T) (implicit : Bool) (w : World) (s : S) (y : R V) (K : Start → S → Prop) : Prop := AsT start s y fun t => ∀ parts, IsSplit t parts → ReadP m "__file__" w s y fun f s => On (w.ask "os.path.dirname" [f] s) y fun f s =>
  On (w.ask "os.path.abspath" [f] s) y fun d s => (implicit = true → On (w.ask "sys.modules.__getitem__" [.str (parts.headD [])] s) y fun p s => ReadP p "__file__" w s y fun f s =>
      (f = .none → ReadP m "__file__" w s y fun f s => On (w.ask "os.path.dirname" [f] s) y fun t s => PathFirst t (s.put [(cs "self._top_level_dir", t)]) y fun s => PathDrop (.str top) s y fun s => K (.dir d) s) ∧
      (¬f = .none → On (w.ask "self._get_directory_containing_module" [.str (parts.headD [])] s) y fun t s => PathDrop (.str top) (s.put [(cs "self._top_level_dir", t)]) y fun s => K (.dir d) s)) ∧
    (¬implicit = true → K (.dir d) s)
theorem withFile_iff {a m top i w s y K} {k : Start → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : WithFile a m top i w s y K ↔ y = Then (withFile a m top i w s) k := by
  unfold WithFile withFile withFile.firstPart; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok, then_set]
  refine asT_iff fun _ => (one_iff fun _ => split_iff).trans ?_
  exact readP_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => if_iff (on_iff fun _ _ => readP_iff fun _ _ => if_iff (readP_iff fun _ _ => on_iff fun _ _ => pathFirst_iff fun _ => pathDrop_iff fun _ => h _ _)
    (on_iff fun _ _ => pathDrop_iff fun _ => h _ _)) (h _ _)
/-- The start as the name of a module with dots -/
def dotted (start pattern : V) (top : T) (implicit : Bool) : M Start := do
  match ← tryE (call "__import__" [start]) ["ImportError"] with
  | .inl _ => return .bad
  | .inr _ => do
    let m ← call "sys.modules.__getitem__" [start]
    if (← hasM m "__file__") = true then
      if (← readP m "__file__") = .none then noFile m pattern top implicit else withFile start m top implicit
    else noFile m pattern top implicit
def Dotted (start pattern : V) (top : T) (implicit : Bool) (w : World) (s : S) (y : R V) (K : Start → S → Prop) : Prop := Or (w.ask "__import__" [start] s) ["ImportError"] y (fun _ s => K .bad s) fun _ s =>
  On (w.ask "sys.modules.__getitem__" [start] s) y fun m s => Has m "__file__" w s y fun b s => (b = true → ReadP m "__file__" w s y fun f s => (f = .none → NoFile m pattern top implicit w s y K) ∧ (¬f = .none → WithFile start m top implicit w s y K)) ∧
    (¬b = true → NoFile m pattern top implicit w s y K)
theorem dotted_iff {a q top i w s y K} {k : Start → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : Dotted a q top i w s y K ↔ y = Then (dotted a q top i w s) k := by
  unfold Dotted dotted; rw [bind_run, then_then, tryE_run]; refine or_iff (fun _ _ => h _ _) fun _ _ => ?_
  dsimp only; simp only [bind_run, then_then, ite_run, then_ite]
  exact on_iff fun _ _ => has_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff (noFile_iff h) (withFile_iff h)) (noFile_iff h)
/-- `os.path.isdir(os.path.abspath(start_dir))` and what follows -/
def startAt (start pattern : V) (top : T) (implicit : Bool) : M (Start × V) := do
  if (← isA "os.path.isdir" [← call "os.path.abspath" [start]]) = true then do
    let d ← asT (← call "os.path.abspath" [start])
    if d = top then return (.dir (.str d), .str d)
    else if (← isA "os.path.isfile" [← call "os.path.join" [.str d, st "__init__.py"]]) = true then return (.dir (.str d), .str d) else return (.bad, .str d)
  else do return (← dotted start pattern top implicit, start)
def StartAt (start pattern : V) (top : T) (implicit : Bool) (w : World) (s : S) (y : R V) (K : Start → V → S → Prop) : Prop := On (w.ask "os.path.abspath" [start] s) y fun d s => IsA "os.path.isdir" [d] w s y fun b s =>
  (b = true → On (w.ask "os.path.abspath" [start] s) y fun d s => AsT d s y fun d => (d = top → K (.dir (.str d)) (.str d) s) ∧ (¬d = top → On (w.ask "os.path.join" [.str d, .str (cs "__init__.py")] s) y fun i s =>
    IsA "os.path.isfile" [i] w s y fun b s => (b = true → K (.dir (.str d)) (.str d) s) ∧ (¬b = true → K .bad (.str d) s))) ∧ (¬b = true → Dotted start pattern top implicit w s y fun r s => K r start s)
theorem startAt_iff {a q top i w s y K} {k : Start × V → S → R V} (h : ∀ v d s, K v d s ↔ y = k (v, d) s) : StartAt a q top i w s y K ↔ y = Then (startAt a q top i w s) k := by
  unfold StartAt startAt; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
  exact on_iff fun _ _ => isA_iff fun _ _ => if_iff (on_iff fun _ _ => asT_iff fun _ => if_iff (h _ _ _) (on_iff fun _ _ => isA_iff fun _ _ => if_iff (h _ _ _) (h _ _ _))) (dotted_iff fun _ _ => h _ _ _)
/-- The end: the top directory is what it was before, unless an exception came. -/
def endOf (old : V) (pattern : V) : Start × V → M V
  | (.bad, d) => do raise (noStartX (← oneR d))
  | (.tests l, _) => done l
  | (.dir d, _) => do done (← iterM (← call "self._find_tests" [d, pattern]))
where done (l : List V) : M V := do set "self._top_level_dir" old; let sc ← suiteC; callV sc [listV l]
      oneR (v : V) : M T := if isTuple v = true then raise badShape else reprM v
def Done (old : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := SuiteC (s.put [(cs "self._top_level_dir", old)]) fun sc => Called sc [listV l] [] w (s.put [(cs "self._top_level_dir", old)]) y fun r s => y = (.ok r, s)
def EndOf (old pattern : V) (w : World) (s : S) (y : R V) : Start → V → Prop
  | .bad, d => (isTuple d = true → y = (.error badShape, s)) ∧ (¬isTuple d = true → Repr d w s y fun t s => y = (.error (noStartX t), s))
  | .tests l, _ => Done old l w s y
  | .dir d, _ => On (w.ask "self._find_tests" [d, pattern] s) y fun r s => Iter r w s y fun l s => Done old l w s y
theorem done_iff {o l w s y} : Done o l w s y ↔ y = endOf.done o l w s := by unfold Done endOf.done; simp only [bind_run, then_set]; exact suiteC_iff fun _ => callV_iff
theorem endOf_iff {o q w s y} : ∀ {a d}, EndOf o q w s y a d ↔ y = endOf o q (a, d) w s
  | .bad, d => by unfold EndOf endOf endOf.oneR; simp only [bind_run, ite_run, then_ite, raise_run]; exact if_iff Iff.rfl (repr_iff fun _ _ => Iff.rfl)
  | .tests l, _ => done_iff
  | .dir d, _ => by unfold EndOf endOf; simp only [bind_run]; exact on_iff fun _ _ => iter_iff fun _ _ => done_iff
def discover (start : V) (pattern top : Option V) : M V := do
  let old ← topDir
  let pattern := dflt pattern (st "test*.py")
  let t ← asT (← call "os.path.abspath" [if dflt top .none = .none then if old = .none then start else old else dflt top .none])
  pathFirst (.str t)
  set "self._top_level_dir" (.str t)
  endOf old pattern (← startAt start pattern t (decide (dflt top .none = .none ∧ old = .none)))
/-- The top directory: the one that is given, else that of a discover that is still running, else the start -/
def TopFrom (start top old t : V) (implicit : Bool) : Prop := (¬top = .none ∧ t = top ∧ implicit = false) ∨ (top = .none ∧ ¬old = .none ∧ t = old ∧ implicit = false) ∨ (top = .none ∧ old = .none ∧ t = start ∧ implicit = true)
theorem topFrom_iff {a b o : V} {x : V × Bool} : TopFrom a b o x.1 x.2 ↔ x = (if b = .none then if o = .none then a else o else b, decide (b = .none ∧ o = .none)) := by
  obtain ⟨t, i⟩ := x; unfold TopFrom; by_cases h : b = .none <;> by_cases q : o = .none <;> simp [h, q, Prod.ext_iff]
def DiscoverAt (start : V) (pattern top : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ q, Arg pattern (st "test*.py") q → ∀ b, Arg top .none b → OrClass s "self._top_level_dir" .none fun old => ∀ x : V × Bool, TopFrom start b old x.1 x.2 →
  On (w.ask "os.path.abspath" [x.1] s) y fun t s => AsT t s y fun t => PathFirst (.str t) s y fun s => StartAt start q t x.2 w (s.put [(cs "self._top_level_dir", .str t)]) y fun r d s => EndOf old q w s y r d
theorem discover_iff {a q b w s y} : DiscoverAt a q b w s y ↔ y = discover a q b w s := by
  unfold DiscoverAt discover topDir; refine (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ?_)
  simp only [bind_run, then_set]
  exact orClass_iff fun _ => (one_iff fun _ => topFrom_iff).trans (on_iff fun _ _ => asT_iff fun _ => pathFirst_iff fun _ => startAt_iff fun _ _ _ => endOf_iff)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
