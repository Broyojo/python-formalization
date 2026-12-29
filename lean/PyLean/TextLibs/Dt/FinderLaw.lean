import PyLean.TextLibs.Dt.Finder
import PyLean.TextLibs.Dt.ParseLoop

/-! Lib/doctest.py: the laws of DocTestFinder -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `o.n` is read, by a call, and K holds of what it gives. -/
def Read {β : Type} (o : V) (n : String) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := On (w.ask "getattr" [o, .str (cs n)] s) y K
theorem read_iff {β : Type} {o n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Read o n w s y K ↔ y = Then (readA o n w s) k := on_iff h
/-- The calls are made in order up to the first true answer: Yes holds behind this one, and No when there is none. -/
def AnyTrue (w : World) {β : Type} (y : R β) (Yes No : S → Prop) : List (String × List V) → S → Prop
  | [], s => No s
  | c :: l, s => On (w.ask c.1 c.2 s) y fun v s => (v.truth = true → Yes s) ∧ (¬v.truth = true → AnyTrue w y Yes No l s)
theorem anyTrue_iff {β : Type} {w} {y : R β} {Yes No : S → Prop} {f g : S → R β} (h1 : ∀ s, Yes s ↔ y = f s) (h2 : ∀ s, No s ↔ y = g s) : ∀ l s, AnyTrue w y Yes No l s ↔ y = Then (anyM l w s) fun b s => if b = true then f s else g s
  | [], s => h2 s
  | c :: l, s => by
    unfold anyM; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok, if_true]
    exact on_iff fun _ _ => if_iff (h1 _) (anyTrue_iff h1 h2 l _)
/-- For each pair of the list, in order, up to the first exception -/
def Each (P : V → V → S → R V → Prop) (y : R V) (K : S → Prop) : List V → S → Prop
  | [], s => K s
  | x :: l, s => IsPair x s y fun a b => Step (P a b s) y fun _ s => Each P y K l s
theorem each_iff {P : V → V → S → R V → Prop} {body : V → V → M V} {w} {y : R V} {K : S → Prop} {k : S → R V} (h : ∀ a b s z, P a b s z ↔ z = body a b w s) (hk : ∀ s, K s ↔ y = k s) : ∀ l s, Each P y K l s ↔ y = Then (eachM body l w s) fun _ s => k s
  | [], s => hk s
  | x :: l, s => by
    unfold eachM; simp only [bind_run, then_then]
    exact isPair_iff fun a b => step_iff (fun z => h a b _ z) fun _ _ => each_iff h hk l _

theorem else_bind {α β γ : Type} (a : R α) (c) (g : X → S → R β) (k0 : α → S → R β) (k : β → S → R γ) : Then (Else a c g k0) k = Else a c (fun e s => Then (g e s) k) fun a s => Then (k0 a s) k := by
  rcases a with ⟨e | a, s⟩
  · show Then (if c.any e.is = true then g e s else (.error e, s)) k = if c.any e.is = true then Then (g e s) k else (.error e, s)
    rw [then_ite]; rfl
  · rfl

/-! ### __init__ -/
def FinderInitAt (verbose parser recurse excludeEmpty : V) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "self._parser", parser), (cs "self._verbose", verbose), (cs "self._recurse", recurse), (cs "self._exclude_empty", excludeEmpty)])
theorem finderInit_iff {a b c d w s y} : FinderInitAt a b c d s y ↔ y = finderInit a b c d w s := Iff.rfl

/-! ### find -/
/-- The name of a file for the lines: file when it is true; else that of getfile when it begins with < and ends in ]>, and None for another one -/
def FileAt (obj file : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := (file.truth = true → K file s) ∧ (¬file.truth = true → On (w.ask "inspect.getfile" [obj] s) y fun f s => IsText f s y fun t =>
  (t = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "string index out of range")), s)) ∧ (¬t = [] → (t.head? = some 60 ∧ cs "]>" <:+ t → K f s) ∧ (¬(t.head? = some 60 ∧ cs "]>" <:+ t) → K .none s)))
def SourceAt (obj module : V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "inspect.getsourcefile" [obj] s) ["TypeError", "OSError"] y (fun _ s => y = (.ok .none, s)) fun file s => FileAt obj file w s y fun file s =>
  let kept := fun (lines : V) (s : S) => (lines.truth = true → y = (.ok lines, s)) ∧ (¬lines.truth = true → y = (.ok .none, s))
  (file = .none → y = (.ok .none, s)) ∧ (¬file = .none → (module ≠ .none → Read module "__dict__" w s y fun d s => On (w.ask "linecache.getlines" [file, d] s) y kept) ∧ (¬module ≠ .none → On (w.ask "linecache.getlines" [file] s) y kept))
theorem special_iff (c : Nat) (r : T) : c :: (c :: r).drop ((c :: r).length - 2) = cs "<]>" ↔ (c :: r).head? = some 60 ∧ cs "]>" <:+ c :: r := by
  rw [List.suffix_iff_eq_drop, show cs "<]>" = 60 :: cs "]>" from rfl, List.cons.injEq, List.head?_cons, Option.some.injEq, show (cs "]>").length = 2 from rfl]
  exact and_congr Iff.rfl eq_comm
theorem source_iff {obj module w s y} : SourceAt obj module w s y ↔ y = sourceLines obj module w s := by
  unfold sourceLines
  simp only [bind_run, try_run, ask_run, pure_run]
  rw [else_bind, else_then]; simp only [else_ok, then_ok]
  refine or_iff (fun _ _ => Iff.rfl) fun file s => ?_
  simp only [bind_run, ite_run, then_ite, pure_run, then_ok, ask_run, then_then]
  have fin : ∀ f s, ((f = V.none → y = (.ok .none, s)) ∧ (¬f = .none → (module ≠ .none → Read module "__dict__" w s y fun d s => On (w.ask "linecache.getlines" [f, d] s) y fun lines s => (lines.truth = true → y = (.ok lines, s)) ∧ (¬lines.truth = true → y = (.ok .none, s))) ∧
      (¬module ≠ .none → On (w.ask "linecache.getlines" [f] s) y fun lines s => (lines.truth = true → y = (.ok lines, s)) ∧ (¬lines.truth = true → y = (.ok .none, s))))) ↔
      y = if f = .none then (.ok .none, s) else if module ≠ .none then Then (readA module "__dict__" w s) fun d s => Then (w.ask "linecache.getlines" [f, d] s) fun lines s => (if lines.truth = true then (.ok lines, s) else (.ok .none, s))
        else Then (w.ask "linecache.getlines" [f] s) fun lines s => (if lines.truth = true then (.ok lines, s) else (.ok .none, s)) := fun f s =>
    if_iff Iff.rfl (if_iff (read_iff fun _ _ => on_iff fun _ _ => if_iff Iff.rfl Iff.rfl) (on_iff fun _ _ => if_iff Iff.rfl Iff.rfl))
  refine if_iff (fin _ _) (on_iff fun f s => isText_iff fun t => ?_)
  cases t with
  | nil => simp [raise_run, Then]
  | cons c r =>
    refine (⟨fun h => h.2 (List.cons_ne_nil _ _), fun h => ⟨fun q => absurd q (List.cons_ne_nil _ _), fun _ => h⟩⟩ : _ ↔ _).trans ?_
    rw [← special_iff]
    show _ ↔ y = Then ((if c :: (c :: r).drop ((c :: r).length - 2) = cs "<]>" then return f else return .none : M V) w s) _
    rw [ite_run, then_ite]
    exact if_iff (fin _ _) (fin _ _)
/-- The dict to begin with: {} without a module, a copy of module.__dict__, or a copy of globs -/
def FirstAt (module globs : V) (w : World) (s : S) (y : R V) : Prop := (globs = .none → (module = .none → y = (.ok (.dict .nil), s)) ∧ (¬module = .none → Read module "__dict__" w s y fun d s => y = w.ask "copy" [d] s)) ∧ (¬globs = .none → y = w.ask "copy" [globs] s)
/-- Two dicts with text keys are put together, the second one going over the first, and `__name__` is `'__main__'` when neither has it; for other objects the three steps are calls. -/
def MoreAt (g extra : V) (w : World) (s : S) (y : R V) : Prop := match namesOf g, (if extra = .none then some [] else namesOf extra) with
  | some a, some b => ∃ d : List (T × V), Settings (a ++ b) d ∧ (cs "__name__" ∈ d.map (·.1) → y = (.ok (dictV d), s)) ∧ (¬cs "__name__" ∈ d.map (·.1) → y = (.ok (dictV (d ++ [(cs "__name__", .str (cs "__main__"))])), s))
  | _, _ =>
    let named := fun s => On (w.ask "in" [.str (cs "__name__"), g] s) y fun b s => (b.truth = true → y = (.ok g, s)) ∧ (¬b.truth = true → On (w.ask "setitem" [g, .str (cs "__name__"), .str (cs "__main__")] s) y fun _ s => y = (.ok g, s))
    (extra ≠ .none → On (w.ask "update" [g, extra] s) y fun _ s => named s) ∧ (¬extra ≠ .none → named s)
def GlobsAt (module globs extra : V) (w : World) (s : S) (y : R V) : Prop := Step (FirstAt module globs w s) y fun g s => MoreAt g extra w s y
theorem more_iff {g extra w s y} : MoreAt g extra w s y ↔ y = (match namesOf g, (if extra = .none then some [] else namesOf extra) with
  | some a, some b =>
    let d := (a ++ b).foldl (fun d x => setOption d x.1 x.2) []
    return dictV (if cs "__name__" ∈ d.map (·.1) then d else d ++ [(cs "__name__", st "__main__")])
  | _, _ => do
    if extra ≠ .none then let _ ← call "update" [g, extra]
    if (← call "in" [st "__name__", g]).truth = true then return g
    let _ ← call "setitem" [g, st "__name__", st "__main__"]
    return g : M V) w s := by
  unfold MoreAt
  have two : (let named := fun s => On (w.ask "in" [.str (cs "__name__"), g] s) y fun b s => (b.truth = true → y = (.ok g, s)) ∧ (¬b.truth = true → On (w.ask "setitem" [g, .str (cs "__name__"), .str (cs "__main__")] s) y fun _ s => y = (.ok g, s))
      (extra ≠ .none → On (w.ask "update" [g, extra] s) y fun _ s => named s) ∧ (¬extra ≠ .none → named s)) ↔ y = (do
      if extra ≠ .none then let _ ← call "update" [g, extra]
      if (← call "in" [st "__name__", g]).truth = true then return g
      let _ ← call "setitem" [g, st "__name__", st "__main__"]
      return g : M V) w s := by
    simp only [bind_run, ite_run, then_ite, pure_run, then_ok, ask_run, then_then]
    exact if_iff (on_iff fun _ _ => on_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl)) (on_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl))
  split
  · rename_i a b h1 h2
    rw [h1, h2]
    simp only [settings_iff, exists_eq_left]
    show _ ↔ y = (.ok (dictV (if cs "__name__" ∈ ((a ++ b).foldl step []).map (·.1) then (a ++ b).foldl step [] else (a ++ b).foldl step [] ++ [(cs "__name__", st "__main__")])), s)
    by_cases h : cs "__name__" ∈ ((a ++ b).foldl step []).map (·.1)
    · rw [if_pos h]; exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun q => absurd h q⟩⟩
    · rw [if_neg h]; exact ⟨fun l => l.2 h, fun l => ⟨fun q => absurd q h, fun _ => l⟩⟩
  · exact two
theorem globs_iff {module globs extra w s y} : GlobsAt module globs extra w s y ↔ y = globsOf module globs extra w s := by
  unfold globsOf; rw [bind_run]
  refine step_iff (fun z => ?_) fun _ _ => more_iff
  simp only [ite_run, bind_run]
  exact if_iff (if_iff Iff.rfl (read_iff fun _ _ => Iff.rfl)) Iff.rfl
/-- The name that is given, or that of the object -/
def NameAt (obj name : V) (w : World) (s : S) (y : R V) : Prop := (name = .none → On (w.ask "getattr" [obj, .str (cs "__name__"), .none] s) y fun n s => (n = .none → On (w.ask "type" [obj] s) y fun t s => Repr t w s y fun t s =>
    y = (.error (builtinX "ValueError" [] (cs "DocTestFinder.find: name must be given when obj.__name__ doesn't exist: " ++ t)), s)) ∧ (¬n = .none → y = (.ok n, s))) ∧ (¬name = .none → y = (.ok name, s))
def ModuleAt (obj module : V) (w : World) (s : S) (y : R V) : Prop := (module = .bool false → y = (.ok .none, s)) ∧ (¬module = .bool false → (module = .none → y = w.ask "inspect.getmodule" [obj] s) ∧ (¬module = .none → y = (.ok module, s)))
/-- The list tests is empty at first; _find gets it, and {} for seen; it is sorted, and is the answer. -/
def FindAt (obj name module globs extra : V) (w : World) (s : S) (y : R V) : Prop := Step (NameAt obj name w s) y fun name s => Step (ModuleAt obj module w s) y fun module s => Step (SourceAt obj module w s) y fun lines s => Step (GlobsAt module globs extra w s) y fun globs s =>
  On (w.ask "self._find" [.meth (cs "tests"), obj, name, module, lines, globs, .dict .nil] (s.put [(cs "tests", .nil)])) y fun _ s => On (w.ask "sort" [.meth (cs "tests")] s) y fun _ s => Get s "tests" "DocTestFinder" y fun l => y = (.ok l, s)
theorem find_iff {obj name module globs extra w s y} : FindAt obj name module globs extra w s y ↔ y = finderFind obj name module globs extra w s := by
  unfold finderFind; rw [bind_run]
  refine step_iff (fun z => ?_) fun _ _ => ?_
  · simp only [ite_run, bind_run, ask_run, pure_run]
    exact if_iff (on_iff fun _ _ => if_iff (by exact on_iff fun _ _ => repr_iff fun _ _ => Iff.rfl) Iff.rfl) Iff.rfl
  rw [bind_run]
  refine step_iff (fun z => ?_) fun _ _ => ?_
  · simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)
  rw [bind_run]
  refine step_iff (fun z => source_iff) fun _ _ => ?_
  rw [bind_run]
  refine step_iff (fun z => globs_iff) fun _ _ => ?_
  refine on_iff fun _ _ => on_iff fun _ s => ?_
  show _ ↔ y = getA (cs "tests") "DocTestFinder" w s
  rw [show getA (cs "tests") "DocTestFinder" w s = Then (getA (cs "tests") "DocTestFinder" w s) fun v s => (.ok v, s) from by rcases getA (cs "tests") "DocTestFinder" w s with ⟨_ | _, _⟩ <;> rfl]
  exact get_iff fun _ => Iff.rfl

/-! ### _from_module, _is_routine -/
/-- `module.__name__ == m` -/
def NamedAt (module m : V) (w : World) (s : S) (y : R V) : Prop := Read module "__name__" w s y fun n s => Compared n m w s y fun r s => y = (.ok r, s)
def SameNameAt (module o : V) (w : World) (s : S) (y : R V) : Prop := Read module "__name__" w s y fun n s => Read o "__module__" w s y fun m s => Compared n m w s y fun r s => y = (.ok r, s)
theorem ok_id {α : Type} (r : R α) : (Then r fun a s => (.ok a, s)) = r := by rcases r with ⟨_ | _, _⟩ <;> rfl
theorem named_iff {module m w s y} : NamedAt module m w s y ↔ y = Then (readA module "__name__" w s) fun n s => eqM n m w s := by
  refine read_iff fun n s => ?_
  rw [← ok_id (eqM n m w s)]; exact compared_iff fun _ _ => Iff.rfl
theorem sameName_iff {module o w s y} : SameNameAt module o w s y ↔ y = sameName module o w s := by
  refine read_iff fun n s => read_iff fun m s => ?_
  show _ ↔ y = eqM n m w s
  rw [← ok_id (eqM n m w s)]; exact compared_iff fun _ _ => Iff.rfl
def TrueWhen (p : Prop) (s : S) (y : R V) : Prop := (p → y = (.ok (.bool true), s)) ∧ (¬p → y = (.ok (.bool false), s))
theorem trueWhen_iff {a b : V} {s y} : TrueWhen (a = b) s y ↔ y = (.ok (.bool (decide (a = b))), s) := by
  unfold TrueWhen; by_cases h : a = b <;> simp [h]
def FromAt (module object : V) (w : World) (s : S) (y : R V) : Prop := (module = .none → y = (.ok (.bool true), s)) ∧ (¬module = .none →
  On (w.ask "inspect.getmodule" [object] s) y fun m s => (m ≠ .none → On (w.ask "inspect.getmodule" [object] s) y fun m s => TrueWhen (module = m) s y) ∧ (¬m ≠ .none →
  On (w.ask "inspect.isfunction" [object] s) y fun b s => (b.truth = true → Read module "__dict__" w s y fun a s => Read object "__globals__" w s y fun b s => TrueWhen (a = b) s y) ∧ (¬b.truth = true →
  AnyTrue w y (fun s => On (w.ask "hasattr" [object, .str (cs "__objclass__")] s) y fun b s => (b.truth = true → Read object "__objclass__" w s y fun c s => Read c "__module__" w s y fun m s => NamedAt module m w s y) ∧
      (¬b.truth = true → On (w.ask "hasattr" [object, .str (cs "__module__")] s) y fun b s => (b.truth = true → Read object "__module__" w s y fun m s => NamedAt module m w s y) ∧ (¬b.truth = true → y = (.ok (.bool true), s))))
    (fun s => On (w.ask "inspect.isclass" [object] s) y fun b s => (b.truth = true → SameNameAt module object w s y) ∧ (¬b.truth = true →
      On (w.ask "hasattr" [object, .str (cs "__module__")] s) y fun b s => (b.truth = true → SameNameAt module object w s y) ∧ (¬b.truth = true →
      On (w.ask "isinstance" [object, .meth (cs "property")] s) y fun b s => (b.truth = true → y = (.ok (.bool true), s)) ∧ (¬b.truth = true → y = (.error (builtinX "ValueError" [] (cs "object must be a class or function")), s)))))
    [("inspect.ismethoddescriptor", [object]), ("inspect.ismethodwrapper", [object])] s)))
theorem from_iff {module object w s y} : FromAt module object w s y ↔ y = fromModule module object w s := by
  unfold fromModule
  simp only [ite_run, bind_run, ask_run, pure_run, raise_run]
  refine if_iff Iff.rfl (on_iff fun _ _ => if_iff (on_iff fun _ _ => trueWhen_iff) (on_iff fun _ _ => if_iff (read_iff fun _ _ => read_iff fun _ _ => trueWhen_iff) ?_))
  exact anyTrue_iff (fun _ => on_iff fun _ _ => if_iff (read_iff fun _ _ => read_iff fun _ _ => named_iff) (on_iff fun _ _ => if_iff (read_iff fun _ _ => named_iff) Iff.rfl))
    (fun _ => on_iff fun _ _ => if_iff sameName_iff (on_iff fun _ _ => if_iff sameName_iff (on_iff fun _ _ => if_iff Iff.rfl Iff.rfl))) _ _
def RoutineAt (obj : V) (w : World) (s : S) (y : R V) : Prop := Or (w.ask "inspect.unwrap" [obj] s) ["ValueError"] y (fun _ s => y = w.ask "inspect.isroutine" [obj] s) fun o s => y = w.ask "inspect.isroutine" [o] s
theorem routine_iff {obj w s y} : RoutineAt obj w s y ↔ y = isRoutine obj w s := by
  unfold isRoutine
  rw [bind_run, try_run, else_bind]
  exact or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-! ### _find -/
/-- `'%s' % name` and the two texts around it -/
def JoinAt (name : V) (mid : String) (valname : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := Str name w s y fun a s => Str valname w s y fun b s => K (.str (a ++ cs mid ++ b)) s
theorem join_iff {name mid valname w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : JoinAt name mid valname w s y K ↔ y = Then (dotted3 name mid valname w s) k := by
  unfold dotted3; simp only [bind_run, then_then, pure_run, then_ok]; exact str_iff fun _ _ => str_iff fun _ _ => h _ _
/-- `inspect.x(obj) and self._recurse` -/
def NestedAt (kind : String) (obj : V) (w : World) (s : S) (y : R V) (Yes No : S → Prop) : Prop := On (w.ask kind [obj] s) y fun b s => (b.truth = true → Get s "self._recurse" "DocTestFinder" y fun r => (r.truth = true → Yes s) ∧ (¬r.truth = true → No s)) ∧ (¬b.truth = true → No s)
theorem nested_iff {kind obj w s} {y : R V} {Yes No : S → Prop} {f g : S → R V} (h1 : ∀ s, Yes s ↔ y = f s) (h2 : ∀ s, No s ↔ y = g s) : NestedAt kind obj w s y Yes No ↔ y = Then (nested kind obj w s) fun b s => if b = true then f s else g s := by
  unfold nested; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok, Bool.false_eq_true, if_false]
  exact on_iff fun _ _ => if_iff (get_iff fun _ => if_iff (h1 _) (h2 _)) (h2 _)
/-- The call of _find for a member; tests and seen are the two objects that this call has. -/
def GoAt (val valname module lines globs : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "self._find" [.meth (cs "tests"), val, valname, module, lines, globs, .meth (cs "seen")] s
/-- A member of a module: its name is made first; it counts when it is a routine or a class, and of this module. -/
def ModuleMember (name module lines globs : V) (w : World) (valname val : V) (s : S) (y : R V) : Prop := JoinAt name "." valname w s y fun valname s =>
  AnyTrue w y (fun s => On (w.ask "self._from_module" [module, val] s) y fun b s => (b.truth = true → GoAt val valname module lines globs w s y) ∧ (¬b.truth = true → y = (.ok .none, s))) (fun s => y = (.ok .none, s)) [("self._is_routine", [val]), ("inspect.isclass", [val])] s
/-- An entry of `__test__`: the key is a text, and the value a routine, class, module or text, else it is a ValueError with the repr of the type. -/
def TestMember (name module lines globs : V) (w : World) (valname val : V) (s : S) (y : R V) : Prop :=
  ((¬∃ t, valname = .str t) → On (w.ask "type" [valname] s) y fun t s => Repr t w s y fun t s => y = (.error (builtinX "ValueError" [] (cs "DocTestFinder.find: __test__ keys must be strings: " ++ t)), s)) ∧
  (¬(¬∃ t, valname = .str t) → 
    let good := fun s => JoinAt name ".__test__." valname w s y fun valname s => GoAt val valname module lines globs w s y
    AnyTrue w y good (fun s => ((¬∃ t, val = .str t) → On (w.ask "type" [val] s) y fun t s => Repr t w s y fun t s =>
      y = (.error (builtinX "ValueError" [] (cs "DocTestFinder.find: __test__ values must be strings, functions, methods, classes, or modules: " ++ t)), s)) ∧ (¬(¬∃ t, val = .str t) → good s))
      [("inspect.isroutine", [val]), ("inspect.isclass", [val]), ("inspect.ismodule", [val])] s)
/-- A member of a class: the function in a staticmethod or classmethod; it counts when it is a routine, class or property, and of this module; only then its name is made. -/
def ClassMember (name module lines globs : V) (w : World) (valname val : V) (s : S) (y : R V) : Prop := On (w.ask "isinstance" [val, V.list [.meth (cs "staticmethod"), .meth (cs "classmethod")]] s) y fun b s =>
  let rest := fun (val : V) (s : S) => AnyTrue w y (fun s => On (w.ask "self._from_module" [module, val] s) y fun b s => (b.truth = true → JoinAt name "." valname w s y fun valname s => GoAt val valname module lines globs w s y) ∧ (¬b.truth = true → y = (.ok .none, s))) (fun s => y = (.ok .none, s))
    [("inspect.isroutine", [val]), ("inspect.isclass", [val]), ("isinstance", [val, .meth (cs "property")])] s
  (b.truth = true → Read val "__func__" w s y rest) ∧ (¬b.truth = true → rest val s)
theorem notStr_iff (v : V) : (¬∃ t, v = .str t) ↔ isStr v = false := by rw [← isStr_iff]; simp
theorem moduleMember_iff {name module lines globs w a b s y} : ModuleMember name module lines globs w a b s y ↔ y = moduleMember name module lines globs a b w s := by
  unfold moduleMember; simp only [bind_run, ite_run, ask_run, pure_run]
  exact join_iff fun _ _ => anyTrue_iff (fun _ => on_iff fun _ _ => if_iff Iff.rfl Iff.rfl) (fun _ => Iff.rfl) _ _
theorem testMember_iff {name module lines globs w a b s y} : TestMember name module lines globs w a b s y ↔ y = testMember name module lines globs a b w s := by
  unfold testMember
  unfold TestMember
  simp only [notStr_iff, bind_run, ite_run, ask_run, raise_run]
  refine if_iff (on_iff fun _ _ => repr_iff fun _ _ => Iff.rfl) ?_
  have good : ∀ s, (JoinAt name ".__test__." a w s y fun valname s => GoAt b valname module lines globs w s y) ↔ y = Then (dotted3 name ".__test__." a w s) fun v s => goOn b v module lines globs w s := fun s => join_iff fun _ _ => Iff.rfl
  refine (anyTrue_iff good (fun s => if_iff (on_iff fun _ _ => repr_iff fun _ _ => Iff.rfl) (good s)) _ _).trans (iff_of_eq (congrArg (y = ·) (congrArg (Then _) (funext fun q => funext fun s => ?_))))
  cases q <;> simp <;> rfl
theorem classMember_iff {name module lines globs w a b s y} : ClassMember name module lines globs w a b s y ↔ y = classMember name module lines globs a b w s := by
  unfold classMember
  simp only [bind_run, ite_run, ask_run, pure_run, then_then, then_ite, then_ok]
  refine on_iff fun _ _ => if_iff (read_iff fun _ _ => ?_) ?_ <;> exact anyTrue_iff (fun _ => on_iff fun _ _ => if_iff (join_iff fun _ _ => Iff.rfl) Iff.rfl) (fun _ => Iff.rfl) _ _
def ClassPartAt (obj name module lines globs : V) (w : World) (s : S) (y : R V) : Prop := NestedAt "inspect.isclass" obj w s y (fun s => Read obj "__dict__" w s y fun d s => On (w.ask "items" [d] s) y fun l s => IsList l s y fun l =>
  Each (ClassMember name module lines globs w) y (fun s => y = (.ok .none, s)) l s) fun s => y = (.ok .none, s)
def TestPartAt (obj name module lines globs : V) (w : World) (s : S) (y : R V) : Prop := NestedAt "inspect.ismodule" obj w s y (fun s => On (w.ask "getattr" [obj, .str (cs "__test__"), .dict .nil] s) y fun d s => On (w.ask "items" [d] s) y fun l s => IsList l s y fun l =>
  Each (TestMember name module lines globs w) y (fun s => ClassPartAt obj name module lines globs w s y) l s) fun s => ClassPartAt obj name module lines globs w s y
def ModulePartAt (obj name module lines globs : V) (w : World) (s : S) (y : R V) : Prop := NestedAt "inspect.ismodule" obj w s y (fun s => Read obj "__dict__" w s y fun d s => On (w.ask "items" [d] s) y fun l s => IsList l s y fun l =>
  Each (ModuleMember name module lines globs w) y (fun s => TestPartAt obj name module lines globs w s y) l s) fun s => TestPartAt obj name module lines globs w s y
/-- seen has the keys of the dict seen, and tests the list; both are of the caller. An object whose id is in seen is passed over; else its id goes in, its test is asked for and put at the end of tests when it is not None. -/
def OwnAt (obj name module lines globs : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "id" [obj] s) y fun i s => Get s "seen" "DocTestFinder" y fun l => IsList l s y fun seen => (i ∈ seen → y = (.ok .none, s)) ∧ (¬i ∈ seen →
  On (w.ask "id" [obj] s) y fun i s => Get s "seen" "DocTestFinder" y fun l => IsList l s y fun seen => ∃ now, (i ∈ seen → now = seen) ∧ (¬i ∈ seen → now = seen ++ [i]) ∧
  On (w.ask "self._get_test" [obj, name, module, globs, lines] (s.put [(cs "seen", V.list now)])) y fun test s =>
    (test ≠ .none → Get s "tests" "DocTestFinder" y fun l => IsList l s y fun tests => ModulePartAt obj name module lines globs w (s.put [(cs "tests", V.list (tests ++ [test]))]) y) ∧ (¬test ≠ .none → ModulePartAt obj name module lines globs w s y))
def StepAt (obj name module lines globs : V) (w : World) (s : S) (y : R V) : Prop := Get s "self._verbose" "DocTestFinder" y fun v =>
  (v.truth = true → Str name w s y fun t s => On (w.ask "print" [.str (cs "Finding tests in " ++ t)] s) y fun _ s => OwnAt obj name module lines globs w s y) ∧ (¬v.truth = true → OwnAt obj name module lines globs w s y)
theorem now_iff {i : V} {seen : List V} {P : List V → Prop} : (∃ now, (i ∈ seen → now = seen) ∧ (¬i ∈ seen → now = seen ++ [i]) ∧ P now) ↔ P (if i ∈ seen then seen else seen ++ [i]) := by
  by_cases h : i ∈ seen <;> simp [h]
theorem classPart_iff {obj name module lines globs w s y} : ClassPartAt obj name module lines globs w s y ↔ y = classPart obj name module lines globs w s := by
  unfold classPart; simp only [bind_run, ite_run, pure_run]
  refine nested_iff (fun s => ?_) fun _ => Iff.rfl
  refine read_iff fun _ s => on_iff fun _ s => isList_iff fun l => ?_
  refine (each_iff (body := classMember name module lines globs) (k := fun s => (.ok .none, s)) (fun _ _ _ _ => classMember_iff) (fun _ => Iff.rfl) l s).trans (iff_of_eq (congrArg (y = ·) ?_))
  -- the loop gives None
  have none_ : ∀ l s, Then (eachM (classMember name module lines globs) l w s) (fun _ s => (.ok V.none, s)) = eachM (classMember name module lines globs) l w s := fun l => by
    induction l with
    | nil => intro s; rfl
    | cons x l ih => intro s; unfold eachM; simp only [bind_run, then_then, ih]
  exact none_ l s
theorem testPart_iff {obj name module lines globs w s y} : TestPartAt obj name module lines globs w s y ↔ y = testPart obj name module lines globs w s := by
  unfold testPart; simp only [bind_run, ite_run, ask_run]
  refine nested_iff (fun s => ?_) fun _ => classPart_iff
  exact on_iff fun _ s => on_iff fun _ s => isList_iff fun l => each_iff (body := testMember name module lines globs) (fun _ _ _ _ => testMember_iff) (fun _ => classPart_iff) l s
theorem modulePart_iff {obj name module lines globs w s y} : ModulePartAt obj name module lines globs w s y ↔ y = modulePart obj name module lines globs w s := by
  unfold modulePart; simp only [bind_run, ite_run, ask_run]
  refine nested_iff (fun s => ?_) fun _ => testPart_iff
  exact read_iff fun _ s => on_iff fun _ s => isList_iff fun l => each_iff (body := moduleMember name module lines globs) (fun _ _ _ _ => moduleMember_iff) (fun _ => testPart_iff) l s
theorem own_iff {obj name module lines globs w s y} : OwnAt obj name module lines globs w s y ↔ y = ownPart obj name module lines globs w s := by
  unfold OwnAt ownPart; simp only [now_iff, bind_run, ite_run, ask_run, pure_run]
  exact on_iff fun _ s => get_iff fun _ => isList_iff fun _ => if_iff Iff.rfl (on_iff fun _ s => get_iff fun _ => isList_iff fun _ => on_iff fun _ s => if_iff (get_iff fun _ => isList_iff fun _ => modulePart_iff) modulePart_iff)
theorem finderStep_iff {obj name module lines globs w s y} : StepAt obj name module lines globs w s y ↔ y = finderStep obj name module lines globs w s := by
  unfold finderStep; simp only [bind_run, ite_run, ask_run]
  exact get_iff fun _ => if_iff (str_iff fun _ _ => on_iff fun _ _ => own_iff) own_iff

/-! ### _get_test -/
/-- The docstring as a text: a text is its own; else `__doc__`, which is read a second time when it is not None; a TypeError or AttributeError of these steps, str included, is the empty text. -/
def DocAt (obj : V) (w : World) (s : S) (y : R T) : Prop := (∀ t, obj = .str t → y = (.ok t, s)) ∧ ((¬∃ t, obj = .str t) →
  Tried (fun z : R T => Read obj "__doc__" w s z fun d s => (d = .none → z = (.ok [], s)) ∧ (¬d = .none → Read obj "__doc__" w s z fun d s => Str d w s z fun t s => z = (.ok t, s))) ["TypeError", "AttributeError"] y (fun _ s => y = (.ok [], s)) fun t s => y = (.ok t, s))
theorem doc_iff {obj w s y} : DocAt obj w s y ↔ y = docOf obj w s := by
  have k : ∀ obj, Tried (fun z : R T => Read obj "__doc__" w s z fun d s => (d = .none → z = (.ok [], s)) ∧ (¬d = .none → Read obj "__doc__" w s z fun d s => Str d w s z fun t s => z = (.ok t, s))) ["TypeError", "AttributeError"] y (fun _ s => y = (.ok [], s)) (fun t s => y = (.ok t, s)) ↔
      y = (tryX (do if (← readA obj "__doc__") = .none then return [] else strM (← readA obj "__doc__")) ["TypeError", "AttributeError"] fun _ => return [] : M T) w s := fun obj => by
    rw [try_run]
    refine tried_iff (fun z => ?_) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
    simp only [bind_run, ite_run, pure_run]
    refine read_iff fun _ _ => if_iff Iff.rfl (read_iff fun d s => ?_)
    rw [← ok_id (strM d w s)]; exact str_iff fun _ _ => Iff.rfl
  unfold DocAt
  cases obj with
  | str t => simp [docOf, pure_run]
  | _ => simp only [reduceCtorEq, false_implies, implies_true, exists_false, not_false_eq_true, true_implies, true_and]; exact k _
/-- The file for the DocTest: None without a module; else `__file__`, or `__name__` when that is false; .pyc becomes .py. -/
def FilenameAt (module : V) (w : World) (s : S) (y : R V) : Prop := (module = .none → y = (.ok .none, s)) ∧ (¬module = .none → On (w.ask "getattr" [module, .str (cs "__file__"), .none] s) y fun f s =>
  let named := fun f s => IsText f s y fun t => (∀ a, t = a ++ cs ".pyc" → y = (.ok (.str (a ++ cs ".py")), s)) ∧ ((¬∃ a, t = a ++ cs ".pyc") → y = (.ok (.str t), s))
  (f.truth = true → named f s) ∧ (¬f.truth = true → Read module "__name__" w s y named))
def GetTestAt (obj name module globs lines : V) (w : World) (s : S) (y : R V) : Prop := Step (DocAt obj w s) y fun doc s => On (w.ask "self._find_lineno" [obj, lines] s) y fun lineno s => Get s "self._exclude_empty" "DocTestFinder" y fun e =>
  (e.truth = true ∧ doc = [] → y = (.ok .none, s)) ∧ (¬(e.truth = true ∧ doc = []) → Step (FilenameAt module w s) y fun filename s => Get s "self._parser" "DocTestFinder" y fun p => y = w.ask "get_doctest" [p, .str doc, globs, name, filename, lineno] s)
theorem pyc_iff {t : T} {s : S} {y : R V} : ((∀ a, t = a ++ cs ".pyc" → y = (.ok (.str (a ++ cs ".py")), s)) ∧ ((¬∃ a, t = a ++ cs ".pyc") → y = (.ok (V.str t), s))) ↔ y = (.ok (V.str (if cs ".pyc" <:+ t then t.dropLast else t)), s) := by
  by_cases h : cs ".pyc" <:+ t
  · obtain ⟨a, rfl⟩ := h
    have e : (a ++ cs ".pyc").dropLast = a ++ cs ".py" := by rw [show cs ".pyc" = cs ".py" ++ [99] from rfl, ← List.append_assoc, List.dropLast_concat]
    rw [if_pos ⟨a, rfl⟩, e]
    exact ⟨fun l => l.1 a rfl, fun l => ⟨fun b q => by rw [← List.append_cancel_right q]; exact l, fun q => absurd ⟨a, rfl⟩ q⟩⟩
  · rw [if_neg h]
    have h' : ¬∃ a, t = a ++ cs ".pyc" := fun ⟨a, e⟩ => h ⟨a, e.symm⟩
    exact ⟨fun l => l.2 h', fun l => ⟨fun a q => absurd ⟨a, q⟩ h', fun _ => l⟩⟩
theorem getTest_iff {obj name module globs lines w s y} : GetTestAt obj name module globs lines w s y ↔ y = getTest obj name module globs lines w s := by
  unfold getTest; rw [bind_run]
  refine step_iff (fun z => doc_iff) fun doc s => ?_
  simp only [bind_run, ite_run, ask_run, pure_run]
  refine on_iff fun _ _ => get_iff fun _ => if_iff Iff.rfl (step_iff (fun z => ?_) fun _ _ => get_iff fun _ => Iff.rfl)
  simp only [then_ite, then_ok]
  exact if_iff Iff.rfl (on_iff fun _ _ => if_iff (isText_iff fun _ => pyc_iff) (read_iff fun _ _ => isText_iff fun _ => pyc_iff))

/-! ### _find_lineno -/
def WordC (c : Nat) : Prop := UnicodeObj.isAlnum c = true ∨ c = 95
/-- `\b`: of the characters on the two sides, one is a word character and one is none; an end of the text is none. -/
def Edge (a b : Option Nat) : Prop := ¬((∃ c, a = some c ∧ WordC c) ↔ ∃ c, b = some c ∧ WordC c)
/-- White space, class, white space, the name, and a \b behind it -/
def ClassLine (name line : T) : Prop := ∃ a b r, line = a ++ (cs "class" ++ (b ++ (name ++ r))) ∧ (∀ c ∈ a, UnicodeObj.isSpace c = true) ∧ (∀ c ∈ b, UnicodeObj.isSpace c = true) ∧ Edge (cs "class" ++ (b ++ name)).getLast? r.head?
/-- At the start, or behind a colon of the first line of the text: white space, then word characters, then a quote -/
def QuoteLine (line : T) : Prop := ∃ p a b q r, line = p ++ (a ++ (b ++ q :: r)) ∧ (p = [] ∨ ∃ p', p = p' ++ [58] ∧ 10 ∉ p') ∧ (∀ c ∈ a, UnicodeObj.isSpace c = true) ∧ (∀ c, (b ++ [q]).head? = some c → UnicodeObj.isSpace c = false) ∧ (∀ c ∈ b, WordC c) ∧ (q = 34 ∨ q = 39)
theorem wordC_iff (c : Nat) : wordC c = true ↔ WordC c := by unfold wordC WordC; simp
theorem edge_iff (a b : Option Nat) : edge a b = true ↔ Edge a b := by
  have k : ∀ a : Option Nat, (a.map wordC).getD false = true ↔ ∃ c, a = some c ∧ WordC c := fun a => by cases a <;> simp [wordC_iff]
  unfold edge Edge; rw [bne_iff_ne, ← k, ← k]
  cases (a.map wordC).getD false <;> cases (b.map wordC).getD false <;> simp
theorem last_or (c : Nat) (l : T) (d : Option Nat) : ((c :: l).getLast?).or d = (l.getLast?).or (some c) := by
  cases l with
  | nil => rfl
  | cons x l => rw [List.getLast?_cons_cons]; cases h : (x :: l).getLast? with | none => simp at h | some z => rfl
theorem nameAt_iff (name : T) : ∀ (t : T) (before : Option Nat), nameAt name before t = true ↔ ∃ b r, t = b ++ (name ++ r) ∧ (∀ c ∈ b, UnicodeObj.isSpace c = true) ∧ Edge ((b ++ name).getLast?.or before) r.head?
  | [], before => by
    unfold nameAt; rw [Bool.and_eq_true, beq_iff_eq, edge_iff]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨[], [], rfl, by simp, h⟩
    · rintro ⟨b, r, e, _, h⟩
      obtain ⟨rfl, e2⟩ := List.append_eq_nil_iff.1 e.symm
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e2
      exact ⟨rfl, h⟩
  | c :: t, before => by
    unfold nameAt; rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, edge_iff, nameAt_iff name t]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, b, r, rfl, h2, h3⟩)
      · obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 h1
        rw [← hr, List.drop_left] at h2
        exact ⟨[], r, hr.symm, by simp, h2⟩
      · refine ⟨c :: b, r, rfl, fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx; exact h1; exact h2 x hx
        · rw [List.cons_append, last_or]; exact h3
    · rintro ⟨b, r, e, h2, h3⟩
      cases b with
      | nil => left; rw [e]; exact ⟨List.isPrefixOf_iff_prefix.2 ⟨r, rfl⟩, by rw [List.nil_append, List.drop_left]; exact h3⟩
      | cons x b => cases e; right; exact ⟨h2 _ (List.mem_cons_self ..), b, r, rfl, fun y hy => h2 y (List.mem_cons_of_mem _ hy), by rw [List.cons_append, last_or] at h3; exact h3⟩
theorem classLine_iff (name line : T) : classLine name line = true ↔ ClassLine name line := by
  have last : ∀ l : T, (cs "class" ++ l).getLast? = l.getLast?.or (some 115) := fun l => by rw [List.getLast?_append]; rfl
  unfold classLine ClassLine; simp only [Bool.and_eq_true, nameAt_iff, last]
  constructor
  · rintro ⟨h1, b, r, h2, h3, h4⟩
    obtain ⟨q, hq⟩ := List.isPrefixOf_iff_prefix.1 h1
    rw [← hq, show (cs "class" ++ q).drop 5 = q from List.drop_left (l₁ := cs "class")] at h2
    exact ⟨line.takeWhile UnicodeObj.isSpace, b, r, by rw [← h2, hq, ← while_split], while_all, h3, h4⟩
  · rintro ⟨a, b, r, rfl, h1, h2, h3⟩
    rw [Pdb.dropWhile_all h1, show (cs "class" ++ (b ++ (name ++ r))).dropWhile UnicodeObj.isSpace = cs "class" ++ (b ++ (name ++ r)) from rfl]
    exact ⟨List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩, b, r, List.drop_left (l₁ := cs "class"), h2, h3⟩
theorem quoteHere_iff (t : T) : quoteHere t = true ↔ ∃ a b q r, t = a ++ (b ++ q :: r) ∧ (∀ c ∈ a, UnicodeObj.isSpace c = true) ∧ (∀ c, (b ++ [q]).head? = some c → UnicodeObj.isSpace c = false) ∧ (∀ c ∈ b, WordC c) ∧ (q = 34 ∨ q = 39) := by
  constructor
  · intro h; unfold quoteHere at h
    split at h
    · rename_i q r hd
      refine ⟨t.takeWhile UnicodeObj.isSpace, (t.dropWhile UnicodeObj.isSpace).takeWhile wordC, q, r, by rw [← hd, ← while_split, ← while_split], while_all, fun c hc => ?_, fun c hc => (wordC_iff c).1 (while_all c hc), by simpa using h⟩
      apply while_head (p := UnicodeObj.isSpace) (l := t)
      rw [while_split (p := wordC) (t.dropWhile UnicodeObj.isSpace), hd]
      cases hb : (t.dropWhile UnicodeObj.isSpace).takeWhile wordC with
      | nil => rw [hb] at hc; exact hc
      | cons x b => rw [hb] at hc; exact hc
    · cases h
  · rintro ⟨a, b, q, r, rfl, h1, h2, h3, h4⟩
    have e1 := (Pdb.takeWhile_stop (p := UnicodeObj.isSpace) (w := a) (r := b ++ q :: r) h1 fun c hc => h2 c (by cases b <;> exact hc)).2
    have hq : wordC q = false := by rcases h4 with rfl | rfl <;> decide
    have e2 := (Pdb.takeWhile_stop (p := wordC) (w := b) (r := q :: r) (fun c hc => (wordC_iff c).2 (h3 c hc)) fun c hc => by cases hc; exact hq).2
    unfold quoteHere; rw [e1, e2]; simpa using h4
theorem afterColon_iff : ∀ t : T, afterColon t = true ↔ ∃ p u, t = p ++ 58 :: u ∧ 10 ∉ p ∧ quoteHere u = true
  | [] => ⟨fun h => (by cases h), fun ⟨p, u, e, _⟩ => by cases p <;> cases e⟩
  | c :: r => by
    unfold afterColon
    by_cases hc : c = 10
    · subst hc; rw [if_pos rfl]
      exact ⟨fun h => (by cases h), fun ⟨p, u, e, h, _⟩ => by cases p with | nil => cases e | cons x p => cases e; exact absurd (List.mem_cons_self ..) h⟩
    · rw [if_neg hc, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, afterColon_iff r]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨p, u, rfl, h1, h2⟩)
        · exact ⟨[], r, rfl, by simp, h⟩
        · exact ⟨c :: p, u, rfl, by simp [h1, Ne.symm hc], h2⟩
      · rintro ⟨p, u, e, h1, h2⟩
        cases p with
        | nil => cases e; exact .inl ⟨rfl, h2⟩
        | cons x p => cases e; exact .inr ⟨p, u, rfl, fun q => h1 (List.mem_cons_of_mem _ q), h2⟩
theorem quoteLine_iff (t : T) : quoteLine t = true ↔ QuoteLine t := by
  unfold quoteLine QuoteLine; rw [Bool.or_eq_true, afterColon_iff]; simp only [quoteHere_iff]
  constructor
  · rintro (⟨a, b, q, r, rfl, h⟩ | ⟨p, u, rfl, hp, a, b, q, r, rfl, h⟩)
    · exact ⟨[], a, b, q, r, rfl, .inl rfl, h⟩
    · exact ⟨p ++ [58], a, b, q, r, by simp, .inr ⟨p, rfl, hp⟩, h⟩
  · rintro ⟨p, a, b, q, r, rfl, rfl | ⟨p', rfl, hp⟩, h⟩
    · exact .inl ⟨a, b, q, r, rfl, h⟩
    · exact .inr ⟨p', _, by simp, hp, a, b, q, r, rfl, h⟩
/-- `l[i]` is t; an index below 0 counts from the end. -/
def ItemAt (l : List T) (i : Int) (t : T) : Prop := ∃ k : Nat, l[k]? = some t ∧ (i = k ∨ (i < 0 ∧ i + l.length = k))
theorem item_iff (l : List T) (i : Int) (t : T) : item l i = some t ↔ ItemAt l i t := by
  unfold item ItemAt
  by_cases h : 0 ≤ i
  · rw [if_pos h]
    exact ⟨fun k => ⟨i.toNat, k, .inl (by omega)⟩, fun ⟨k, hk, e⟩ => by rcases e with e | ⟨e, _⟩ <;> first | omega | (rw [show i.toNat = k by omega]; exact hk)⟩
  · rw [if_neg h]
    by_cases h' : 0 ≤ i + l.length
    · rw [if_pos h']
      exact ⟨fun k => ⟨_, k, .inr ⟨by omega, by omega⟩⟩, fun ⟨k, hk, e⟩ => by rcases e with e | ⟨_, e⟩ <;> first | omega | (rw [show (i + l.length).toNat = k by omega]; exact hk)⟩
    · rw [if_neg h']; exact ⟨fun k => (by cases k), fun ⟨k, _, e⟩ => by omega⟩
/-- The lines from number i to the end: the number of the first with a quote; none when there is none; an IndexError when i is below all lines. -/
def QuoteFrom (l : List T) (i : Int) (s : S) (y : R (Option Int)) : Prop :=
  let plainTo := fun k : Int => ∀ j, i ≤ j → j < k → ∃ u, ItemAt l j u ∧ ¬QuoteLine u
  (∀ k t, i ≤ k → k < l.length → ItemAt l k t → QuoteLine t → plainTo k → y = (.ok (some k), s)) ∧
  (∀ k, i ≤ k → k < l.length → (¬∃ t, ItemAt l k t) → plainTo k → y = (.error (builtinX "IndexError" ["LookupError"] (cs (if k < -2 ^ 63 then "cannot fit 'int' into an index-sized integer" else "list index out of range"))), s)) ∧
  (plainTo l.length → y = (.ok none, s))
theorem quoteFrom_iff {l w s y} : ∀ (n : Nat) (i : Int), n = (l.length - i).toNat → (QuoteFrom l i s y ↔ y = quoteFrom l n i w s)
  | 0, i, h => by
    refine ⟨fun k => k.2.2 fun j h1 h2 => by omega, fun k => ⟨fun k' t h1 h2 => by omega, fun k' h1 h2 => by omega, fun _ => k⟩⟩
  | n + 1, i, h => by
    have ih := quoteFrom_iff (l := l) (w := w) (s := s) (y := y) n (i + 1) (by omega)
    unfold quoteFrom
    cases hi : item l i with
    | none =>
      have hn : ¬∃ t, ItemAt l i t := fun ⟨t, ht⟩ => by rw [(item_iff l i t).2 ht] at hi; cases hi
      constructor
      · intro k; exact k.2.1 i (by omega) (by omega) hn fun j h1 h2 => by omega
      · intro k
        refine ⟨fun k' t h1 h2 h3 h4 h5 => ?_, fun k' h1 h2 h3 h5 => ?_, fun h5 => ?_⟩
        · by_cases e : k' = i
          · subst e; exact absurd ⟨t, h3⟩ hn
          · obtain ⟨u, hu, _⟩ := h5 i (by omega) (by omega); exact absurd ⟨u, hu⟩ hn
        · by_cases e : k' = i
          · subst e; exact k
          · obtain ⟨u, hu, _⟩ := h5 i (by omega) (by omega); exact absurd ⟨u, hu⟩ hn
        · obtain ⟨u, hu, _⟩ := h5 i (by omega) (by omega); exact absurd ⟨u, hu⟩ hn
    | some t =>
      have ht := (item_iff l i t).1 hi
      have only : ∀ u, ItemAt l i u → u = t := fun u hu => by have := (item_iff l i u).2 hu; rw [hi] at this; exact (Option.some.inj this).symm
      simp only
      by_cases hq : quoteLine t = true
      · rw [if_pos hq]
        have hQ := (quoteLine_iff t).1 hq
        have no : ∀ k', i < k' → ¬∀ j, i ≤ j → j < k' → ∃ u, ItemAt l j u ∧ ¬QuoteLine u := fun k' hk h5 => by
          obtain ⟨u, hu, hn⟩ := h5 i (by omega) hk; exact hn (only u hu ▸ hQ)
        constructor
        · intro k; exact k.1 i t (by omega) (by omega) ht hQ fun j h1 h2 => by omega
        · intro k
          refine ⟨fun k' t' h1 h2 h3 h4 h5 => ?_, fun k' h1 h2 h3 h5 => ?_, fun h5 => absurd h5 (no _ (by omega))⟩
          · by_cases e : k' = i
            · subst e; exact k
            · exact absurd h5 (no _ (by omega))
          · by_cases e : k' = i
            · subst e; exact absurd ⟨t, ht⟩ h3
            · exact absurd h5 (no _ (by omega))
      · rw [if_neg hq, ← ih]
        have hQ : ¬QuoteLine t := fun q => hq ((quoteLine_iff t).2 q)
        have more : ∀ k' : Int, (∀ j, i + 1 ≤ j → j < k' → ∃ u, ItemAt l j u ∧ ¬QuoteLine u) → ∀ j, i ≤ j → j < k' → ∃ u, ItemAt l j u ∧ ¬QuoteLine u := fun k' h j h1 h2 => by
          by_cases e : j = i
          · subst e; exact ⟨t, ht, hQ⟩
          · exact h j (by omega) h2
        constructor
        · intro k
          exact ⟨fun k' t' h1 h2 h3 h4 h5 => k.1 k' t' (by omega) h2 h3 h4 (more k' h5), fun k' h1 h2 h3 h5 => k.2.1 k' (by omega) h2 h3 (more k' h5), fun h5 => k.2.2 (more _ h5)⟩
        · intro k
          refine ⟨fun k' t' h1 h2 h3 h4 h5 => ?_, fun k' h1 h2 h3 h5 => ?_, fun h5 => k.2.2 fun j h1 h2 => h5 j (by omega) h2⟩
          · by_cases e : k' = i
            · subst e; exact absurd (only t' h3 ▸ h4) hQ
            · exact k.1 k' t' (by omega) h2 h3 h4 fun j h1 h2 => h5 j (by omega) h2
          · by_cases e : k' = i
            · subst e; exact absurd ⟨t, ht⟩ h3
            · exact k.2.1 k' (by omega) h2 h3 fun j h1 h2 => h5 j (by omega) h2
/-- n is the first line of the text behind the first line that is not white space only. -/
def StartAt (lines : List T) (n : Nat) : Prop := (1 ≤ n ∧ ∃ x, lines[n]? = some x ∧ ∃ c ∈ x, UnicodeObj.isSpace c = false) ∧ ∀ j, 1 ≤ j → j < n → ∀ x, lines[j]? = some x → ∀ c ∈ x, UnicodeObj.isSpace c = true
/-- Line n stands in l at k, and the lines behind it, but for the last, stand behind it there. -/
def StandsAt (l lines : List T) (n k : Nat) : Prop := k < l.length ∧ l[k]? = lines[n]? ∧ ∀ i, n < i → i + 1 < lines.length → l[k + (i - n)]? = lines[i]?
/-- The number of the line in l that the start of the text would have, from the first place where its lines stand -/
def TextAt (t : T) (l : List T) (v : Int) : Prop := ∃ n k, StartAt (StrSearch.strSplitlines t true) n ∧ StandsAt l (StrSearch.strSplitlines t true) n k ∧ (∀ j, j < k → ¬StandsAt l (StrSearch.strSplitlines t true) n j) ∧ v = (k : Int) - n
theorem start_iff (lines : List T) (n : Nat) : startOf lines = some n ↔ StartAt lines n := by
  have b : ∀ x : T, isBlankLine x = true ↔ ∀ c ∈ x, UnicodeObj.isSpace c = true := fun x => List.all_eq_true
  have nb : ∀ x : T, isBlankLine x = false ↔ ∃ c ∈ x, UnicodeObj.isSpace c = false := fun x => by unfold isBlankLine; simp
  unfold startOf StartAt
  rw [List.find?_range_eq_some]
  simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', List.mem_range, Bool.not_and, Bool.or_eq_true, Bool.not_not, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨h1, lines[n], List.getElem?_eq_getElem h3, (nb _).1 (by rw [List.getElem?_eq_getElem h3] at h2; exact h2)⟩, fun j h5 h6 x hx => ?_⟩
    rcases h4 j h6 with h | h
    · omega
    · rw [hx] at h; exact (b x).1 h
  · rintro ⟨⟨h1, x, hx, h2⟩, h3⟩
    have hn : n < lines.length := by rcases Nat.lt_or_ge n lines.length with h | h; exact h; rw [List.getElem?_eq_none h] at hx; cases hx
    refine ⟨⟨h1, by rw [hx]; exact (nb x).2 h2⟩, hn, fun j hj => ?_⟩
    by_cases h : 1 ≤ j
    · right; rw [List.getElem?_eq_getElem (by omega)]; exact (b _).2 (h3 j h hj _ (List.getElem?_eq_getElem (by omega)))
    · exact .inl h
theorem stands_iff (l lines : List T) (n k : Nat) (hk : k < l.length) : standsAt l lines n k = true ↔ StandsAt l lines n k := by
  unfold standsAt StandsAt
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨fun ⟨h1, h2⟩ => ⟨hk, h1, fun i h3 h4 => ?_⟩, fun ⟨_, h1, h2⟩ => ⟨h1, fun i hi => ?_⟩⟩
  · have := h2 i (List.mem_range.2 (by omega)); simpa [h3, h4] using this
  · by_cases h : n < i ∧ i + 1 < lines.length
    · simp [h2 i h.1 h.2]
    · rcases Classical.not_and_iff_not_or_not.1 h with h | h <;> simp [h]
theorem text_iff (t : T) (l : List T) (v : Int) : textLine t l = some v ↔ TextAt t l v := by
  unfold textLine TextAt; simp only
  cases hs : startOf (StrSearch.strSplitlines t true) with
  | none => exact ⟨fun h => (by cases h), fun ⟨n, _, h, _⟩ => by rw [(start_iff _ n).2 h] at hs; cases hs⟩
  | some n =>
    have hn := (start_iff _ n).1 hs
    simp only [Option.map_eq_some_iff, List.find?_range_eq_some]
    constructor
    · rintro ⟨k, ⟨h1, h2, h3⟩, rfl⟩
      have hk := List.mem_range.1 h2
      exact ⟨n, k, hn, (stands_iff _ _ _ _ hk).1 h1, (fun j hj q => by have := h3 j hj; rw [(stands_iff _ _ _ _ q.1).2 q] at this; cases this), rfl⟩
    · rintro ⟨n', k, h1, h2, h3, rfl⟩
      have : n' = n := by have := (start_iff _ n').2 h1; rw [hs] at this; exact (Option.some.inj this).symm
      subst this
      refine ⟨k, ⟨(stands_iff _ _ _ _ h2.1).2 h2, List.mem_range.2 h2.1, fun j hj => ?_⟩, rfl⟩
      have := h3 j hj; rw [← stands_iff _ _ _ _ (by have := h2.1; omega)] at this; simpa using this
/-- What is said of a text by its own lines: the number, and None for another object, or without a source -/
def ByText (obj : V) (lines : Option (List T)) (s : S) (y : R V) : Prop := (∀ t l v, obj = .str t → lines = some l → TextAt t l v → y = (.ok (.int v), s)) ∧ ((¬∃ t l v, obj = .str t ∧ lines = some l ∧ TextAt t l v) → y = (.ok .none, s))
theorem byText_iff {obj lines s y} : ByText obj lines s y ↔ y = (.ok (textPart obj lines), s) := by
  have none_ : (¬∃ t l v, obj = .str t ∧ lines = some l ∧ TextAt t l v) → textPart obj lines = .none → (ByText obj lines s y ↔ y = (.ok (textPart obj lines), s)) := fun h e => by
    rw [e]; exact ⟨fun k => k.2 h, fun k => ⟨fun t l v h1 h2 h3 => absurd ⟨t, l, v, h1, h2, h3⟩ h, fun _ => k⟩⟩
  cases lines with
  | none => exact none_ (by simp) (by cases obj <;> rfl)
  | some l => cases obj with
    | str t =>
      cases h : textLine t l with
      | none => exact none_ (fun ⟨t', l', v, h1, h2, h3⟩ => by cases h1; cases h2; rw [(text_iff t l v).2 h3] at h; cases h) (by unfold textPart; simp [h])
      | some v =>
        have e : textPart (.str t) (some l) = .int v := by unfold textPart; simp [h]
        rw [e]; have hv := (text_iff t l v).1 h
        refine ⟨fun k => k.1 t l v rfl rfl hv, fun k => ⟨fun t' l' v' h1 h2 h3 => ?_, fun q => absurd ⟨t, l, v, rfl, rfl, hv⟩ q⟩⟩
        cases h1; cases h2; have := (text_iff t l v').2 h3; rw [h] at this; cases this; exact k
    | _ => exact none_ (by simp) rfl
/-- The end (:1158-1198): with a line, the first line from it on that has a quote, or the line and 1 without a source; else what ByText says -/
def LastAt (obj : V) (lines : Option (List T)) (lineno : Option Int) (s : S) (y : R V) : Prop := (lineno = none → ByText obj lines s y) ∧ ∀ n, lineno = some n → (lines = none → y = (.ok (.int (n + 1)), s)) ∧
  ∀ l, lines = some l → Step (QuoteFrom l n s) y fun k s => (∀ i, k = some i → y = (.ok (.int i), s)) ∧ (k = none → ByText obj lines s y)
theorem last_iff {obj lines lineno w s y} : LastAt obj lines lineno s y ↔ y = lastPart obj lines lineno w s := by
  unfold LastAt lastPart
  cases lineno with
  | none => simp only [true_implies, reduceCtorEq, false_implies, implies_true, and_true]; exact byText_iff
  | some n =>
    cases lines with
    | none => simp [pure_run]
    | some l =>
      simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
      rw [bind_run]
      refine step_iff (fun z => quoteFrom_iff _ _ rfl) fun k s => ?_
      cases k with
      | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]; exact byText_iff
      | some i => simp [pure_run]
/-- obj is what its attribute n gives when the question is answered with a true value. -/
def Follow (kind : String) (args : List V) (n : String) (obj : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := On (w.ask kind (obj :: args) s) y fun b s => (b.truth = true → Read obj n w s y K) ∧ (¬b.truth = true → K obj s)
theorem follow_iff {kind args n obj w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : Follow kind args n obj w s y K ↔ y = Then (follow kind args n obj w s) k := by
  unfold follow; simp only [bind_run, ite_run, ask_run, then_then, then_ite, pure_run, then_ok]
  exact on_iff fun _ _ => if_iff (read_iff h) (h _ _)
def FrameAt (obj : V) (lines : Option (List T)) (lineno : Option Int) (w : World) (s : S) (y : R V) : Prop := Follow "inspect.istraceback" [] "tb_frame" obj w s y fun obj s => Follow "inspect.isframe" [] "f_code" obj w s y fun obj s =>
  On (w.ask "inspect.iscode" [obj] s) y fun b s => (b.truth = true → Read obj "co_firstlineno" w s y fun n s => IsNumber n s y fun n => LastAt obj lines (some (n - 1)) s y) ∧ (¬b.truth = true → LastAt obj lines lineno s y)
theorem frame_iff {obj lines lineno w s y} : FrameAt obj lines lineno w s y ↔ y = framePart obj lines lineno w s := by
  unfold framePart; rw [bind_run]
  refine follow_iff fun _ _ => follow_iff fun _ _ => ?_
  simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => if_iff (read_iff fun _ _ => isNumber_iff fun _ => last_iff) last_iff
/-- From a method to its function, from a property or cached_property to its function; for a routine with a true docstring the code of what it wraps, and None when that has no code -/
def CodeAt (obj : V) (lines : Option (List T)) (lineno : Option Int) (w : World) (s : S) (y : R V) : Prop := Follow "inspect.ismethod" [] "__func__" obj w s y fun obj s => Follow "isinstance" [.meth (cs "property")] "fget" obj w s y fun obj s =>
  Follow "isinstance" [.meth (cs "cached_property")] "func" obj w s y fun obj s => On (w.ask "inspect.isroutine" [obj] s) y fun b s =>
  (b.truth = true → On (w.ask "getattr" [obj, .str (cs "__doc__"), .none] s) y fun d s => (d.truth = true → On (w.ask "inspect.unwrap" [obj] s) y fun o s =>
      Or (w.ask "getattr" [o, .str (cs "__code__")] s) ["AttributeError"] y (fun _ s => y = (.ok .none, s)) fun c s => FrameAt c lines lineno w s y) ∧ (¬d.truth = true → FrameAt obj lines lineno w s y)) ∧
  (¬b.truth = true → FrameAt obj lines lineno w s y)
theorem code_iff {obj lines lineno w s y} : CodeAt obj lines lineno w s y ↔ y = codePart obj lines lineno w s := by
  unfold codePart; rw [bind_run]
  refine follow_iff fun _ _ => follow_iff fun _ _ => follow_iff fun _ _ => ?_
  simp only [bind_run, ite_run, ask_run]
  refine on_iff fun _ _ => if_iff (on_iff fun _ _ => if_iff (on_iff fun _ _ => ?_) frame_iff) frame_iff
  rw [try_run, else_bind, bind_run, else_then]; simp only [pure_run, else_ok, then_ok]
  exact or_iff (fun _ _ => Iff.rfl) fun _ _ => frame_iff
/-- lines is None or the list of the lines of the source. A module with a docstring begins at 0. For a class with a docstring it is None without a source, and else the first line of ClassLine for its name, when there is one. -/
def LinenoAt (obj : V) (lines : Option (List T)) (w : World) (s : S) (y : R V) : Prop := On (w.ask "getattr" [obj, .str (cs "__doc__"), .none] s) y fun doc s => On (w.ask "inspect.ismodule" [obj] s) y fun m s => ∃ first : Option Int,
  (m.truth = true ∧ doc ≠ .none → first = some 0) ∧ (¬(m.truth = true ∧ doc ≠ .none) → first = none) ∧ On (w.ask "inspect.isclass" [obj] s) y fun c s =>
  (c.truth = true ∧ doc ≠ .none → (lines = none → y = (.ok .none, s)) ∧ ∀ l, lines = some l → On (w.ask "getattr" [obj, .str (cs "__name__"), .str (cs "-")] s) y fun n s => IsText n s y fun name =>
    (∀ i : Nat, (∃ x, l[i]? = some x ∧ ClassLine name x) → (∀ j x, j < i → l[j]? = some x → ¬ClassLine name x) → CodeAt obj lines (some i) w s y) ∧ ((∀ x ∈ l, ¬ClassLine name x) → CodeAt obj lines first w s y)) ∧
  (¬(c.truth = true ∧ doc ≠ .none) → CodeAt obj lines first w s y)
theorem lineno_iff {obj lines w s y} : LinenoAt obj lines w s y ↔ y = findLineno obj lines w s := by
  unfold findLineno; simp only [bind_run, ite_run, ask_run]
  refine on_iff fun doc s => on_iff fun m s => ?_
  have e : ∀ P : Option Int → Prop, (∃ first : Option Int, (m.truth = true ∧ doc ≠ .none → first = some 0) ∧ (¬(m.truth = true ∧ doc ≠ .none) → first = none) ∧ P first) ↔ P (if m.truth = true ∧ doc ≠ .none then some 0 else none) := fun P => by
    by_cases h : m.truth = true ∧ doc ≠ .none
    · rw [if_pos h]; exact ⟨fun ⟨f, a, _, p⟩ => a h ▸ p, fun p => ⟨_, fun _ => rfl, fun q => absurd h q, p⟩⟩
    · rw [if_neg h]; exact ⟨fun ⟨f, _, a, p⟩ => a h ▸ p, fun p => ⟨_, fun q => absurd q h, fun _ => rfl, p⟩⟩
  rw [e]
  refine on_iff fun c s => if_iff ?_ code_iff
  cases lines with
  | none => simp [pure_run]
  | some l =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
    simp only [bind_run, ask_run]
    refine on_iff fun n s => isText_iff fun name => ?_
    cases hf : l.findIdx? (classLine name) with
    | none =>
      have hn : ∀ x ∈ l, ¬ClassLine name x := fun x hx q => by have := List.findIdx?_eq_none_iff.1 hf x hx; rw [(classLine_iff name x).2 q] at this; cases this
      exact ⟨fun k => code_iff.1 (k.2 hn), fun k => ⟨fun i ⟨x, hx, q⟩ _ => absurd q (hn x (List.mem_of_getElem? hx)), fun _ => code_iff.2 k⟩⟩
    | some i =>
      obtain ⟨hi, h1, h2⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
      have a1 : ∃ x, l[i]? = some x ∧ ClassLine name x := ⟨_, List.getElem?_eq_getElem hi, (classLine_iff ..).1 h1⟩
      have a2 : ∀ j x, j < i → l[j]? = some x → ¬ClassLine name x := fun j x hj hx q => by
        have hj' : j < l.length := by omega
        rw [List.getElem?_eq_getElem hj'] at hx; cases hx; have := h2 j hj; rw [(classLine_iff ..).2 q] at this; simp at this
      refine ⟨fun k => code_iff.1 (k.1 i a1 a2), fun k => ⟨fun i' ⟨x, hx, q⟩ h' => ?_, fun q => ?_⟩⟩
      · have : i' = i := by
          rcases Nat.lt_trichotomy i' i with h | h | h
          · exact absurd q (a2 i' x h hx)
          · exact h
          · obtain ⟨x', hx', q'⟩ := a1; exact absurd q' (h' i x' h hx')
        subst this; exact code_iff.2 k
      · obtain ⟨x, hx, q'⟩ := a1; exact absurd q' (q x (List.mem_of_getElem? hx))
end PyLean.TextLibs.Pdb.Out.Dt
