import PyLean.TextLibs.Ut.LoaderPath

/-! Lib/unittest/loader.py, fourth part: _find_tests and _find_test_path (:20, 381-488), with their laws. The file system is what the functions of os and os.path answer. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Small steps -/
/-- `a, b = v` for a tuple of two -/
def pairU (v : V) : M (V × V) := match v with | .cons a (.cons b .nil) => return (a, b) | _ => raise badShape
def PairU {β : Type} (v : V) (s : S) (y : R β) (K : V → V → Prop) : Prop := match v with | .cons a (.cons b .nil) => K a b | _ => y = (.error badShape, s)
theorem pairU_iff {β : Type} {v w s} {y : R β} {K} {k : V × V → S → R β} (h : ∀ a b, K a b ↔ y = k (a, b) s) : PairU v s y K ↔ y = Then (pairU v w s) k := by unfold PairU pairU; split <;> first | exact h _ _ | exact Iff.rfl
/-- self._loading_packages: a set is written with the word `set` first, then its members in the order in which they came. -/
def packs (c : T) : M (List V) := do listU (← heldM "self._loading_packages" (noField c "_loading_packages"))
def Packs {β : Type} (c : T) (s : S) (y : R β) (K : List V → Prop) : Prop := Held s "self._loading_packages" (noField c "_loading_packages") y fun v => IsList v s y K
theorem packs_iff {β : Type} {c w} {s : S} {y : R β} {K} {k : List V → S → R β} (h : ∀ l, K l ↔ y = k l s) : Packs c s y K ↔ y = Then (packs c w s) k := by unfold Packs packs; rw [bind_run, then_then]; exact held_iff fun _ => list_iff h
def packsAdd (c : T) (n : V) : M Unit := do let l ← packs c; setIn "self._loading_packages" (V.list (if n ∈ l then l else l ++ [n]))
def PacksAdd {β : Type} (c : T) (n : V) (s : S) (y : R β) (K : S → Prop) : Prop := Packs c s y fun l => (n ∈ l → K (s.putIn (cs "self._loading_packages") (V.list l))) ∧ (¬n ∈ l → K (s.putIn (cs "self._loading_packages") (V.list (l ++ [n]))))
theorem packsAdd_iff {β : Type} {c n w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : PacksAdd c n s y K ↔ y = Then (packsAdd c n w s) k := by
  unfold PacksAdd packsAdd; rw [bind_run, then_then]; refine packs_iff fun l => ?_
  rw [setIn_run, then_ok]; by_cases q : n ∈ l
  · rw [if_pos q]; exact ⟨fun l => (h _).1 (l.1 q), fun l => ⟨fun _ => (h _).2 l, fun r => absurd q r⟩⟩
  · rw [if_neg q]; exact ⟨fun l => (h _).1 (l.2 q), fun l => ⟨fun r => absurd r q, fun _ => (h _).2 l⟩⟩
def packsDrop (c : T) (n : V) : M Unit := do let l ← packs c; setIn "self._loading_packages" (V.list (l.filter (· ≠ n)))
def PacksDrop {β : Type} (c : T) (n : V) (s : S) (y : R β) (K : S → Prop) : Prop := Packs c s y fun l => K (s.putIn (cs "self._loading_packages") (V.list (l.filter (· ≠ n))))
theorem packsDrop_iff {β : Type} {c n w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : PacksDrop c n s y K ↔ y = Then (packsDrop c n w s) k := by
  unfold PacksDrop packsDrop; rw [bind_run, then_then]; exact packs_iff fun l => by rw [setIn_run, then_ok]; exact h _
/-- `self._loading_packages.add(n)`, then m in a try statement whose finally part discards n, whatever m gave -/
def loading {α : Type} (c : T) (n : V) (m : M α) : M α := do packsAdd c n; finally_ m (packsDrop c n)
/-- P is the law of what runs with n in the set. -/
def Loading {α β : Type} (c : T) (n : V) (P : S → R α → Prop) (s : S) (y : R β) (K : α → S → Prop) : Prop := PacksAdd c n s y fun s => ∀ x, P s x → PacksDrop c n x.2 y fun s => On (x.1, s) y K
theorem loading_iff {α β : Type} {c n P} {m : M α} {w s} {y : R β} {K} {k : α → S → R β} (hp : ∀ s x, P s x ↔ x = m w s) (h : ∀ v s, K v s ↔ y = k v s) : Loading c n P s y K ↔ y = Then (loading c n m w s) k := by
  unfold Loading loading; rw [bind_run, then_then]; refine packsAdd_iff fun s => (one_iff fun _ => hp _ _).trans ?_
  unfold finally_; rcases m w s with ⟨r, s'⟩; dsimp only; rw [then_then]; exact packsDrop_iff fun _ => on_iff h

/-! ### VALID_MODULE_NAME -/
/-- `[_a-z]` without regard to case: besides the letters of ASCII the four that have an i, a k or an s as their other case -/
def firstChar (c : Nat) : Bool := c == 95 || (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90) || c == 0x130 || c == 0x131 || c == 0x17f || c == 0x212a
/-- `\w` -/
def wordChar' (c : Nat) : Bool := UnicodeObj.isAlnum c || c == 95
/-- `py$` without regard to case: a newline may follow. -/
def pyEnds : List T := [[112, 121], [80, 121], [112, 89], [80, 89], [112, 121, 10], [80, 121, 10], [112, 89, 10], [80, 89, 10]]
def restOk : T → Bool | [] => false | c :: l => if c = 46 then decide (l ∈ pyEnds) else wordChar' c && restOk l
def validName : T → Bool | [] => false | c :: l => firstChar c && restOk l
/-- The name begins with such a letter; then there are letters of words, a dot and the end. -/
def ValidName (t : T) : Prop := ∃ c m e, t = c :: (m ++ 46 :: e) ∧ firstChar c = true ∧ (∀ x ∈ m, x ≠ 46 ∧ wordChar' x = true) ∧ e ∈ pyEnds
theorem restOk_iff : ∀ {t}, restOk t = true ↔ ∃ m e, t = m ++ 46 :: e ∧ (∀ x ∈ m, x ≠ 46 ∧ wordChar' x = true) ∧ e ∈ pyEnds
  | [] => by simp [restOk]
  | c :: l => by
    unfold restOk; by_cases h : c = 46
    · rw [if_pos h, decide_eq_true_eq]; subst h
      refine ⟨fun q => ⟨[], l, rfl, by simp, q⟩, fun ⟨m, e, h1, h2, h3⟩ => ?_⟩
      cases m with
      | nil => cases h1; exact h3
      | cons x m => cases h1; exact absurd rfl (h2 46 (List.mem_cons_self ..)).1
    · rw [if_neg h, Bool.and_eq_true, restOk_iff]
      constructor
      · rintro ⟨h0, m, e, rfl, h2, h3⟩
        refine ⟨c :: m, e, rfl, fun x hx => ?_, h3⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨h, h0⟩
        · exact h2 x hx
      · rintro ⟨m, e, h1, h2, h3⟩
        cases m with
        | nil => cases h1; exact absurd rfl h
        | cons x m => cases h1; exact ⟨(h2 c (List.mem_cons_self ..)).2, m, e, rfl, fun x hx => h2 x (List.mem_cons_of_mem _ hx), h3⟩
theorem validName_iff {t} : ValidName t ↔ validName t = true := by
  cases t with
  | nil => exact ⟨fun ⟨_, _, _, h, _⟩ => (by cases h), fun h => by cases h⟩
  | cons c l =>
    unfold validName; rw [Bool.and_eq_true, restOk_iff]
    exact ⟨fun ⟨_, m, e, h, h1, h2⟩ => (by cases h; exact ⟨h1, m, e, rfl, h2⟩), fun ⟨h1, m, e, h, h2⟩ => ⟨c, m, e, by rw [h], h1, h2⟩⟩

/-! ### _find_test_path -/
def nowhere : V := V.list [.none, .bool false]
/-- `except case.SkipTest as e: ...` and `except: ...` around the import of the module n -/
def notLoaded (c : T) (n : V) (e : X) : M V := do
  let sc ← suiteC
  if e.is "SkipTest" = true then do return V.list [← mkSkipped n (.str e.text) sc, .bool false]
  else do let r ← mkImport n sc (excObj e); addErr c r.2; return V.list [r.1, .bool false]
def NotLoaded (c : T) (n : V) (e : X) (w : World) (s : S) (y : R V) : Prop := SuiteC s fun sc => (e.is "SkipTest" = true → ∀ x, MkSkippedAt n (.str e.text) sc w s x → On x y fun r s => y = (.ok (V.list [r, .bool false]), s)) ∧
  (¬e.is "SkipTest" = true → MkImport n sc (excObj e) w s y fun r s => AddErr c r.2 w s y fun s => y = (.ok (V.list [r.1, .bool false]), s))
theorem notLoaded_iff {c n e w s y} : NotLoaded c n e w s y ↔ y = notLoaded c n e w s := by
  unfold NotLoaded notLoaded; simp only [bind_run, ite_run, pure_run]
  exact suiteC_iff fun _ => if_iff ((one_iff fun _ => mkSkipped_iff).trans (on_iff fun _ _ => Iff.rfl)) (mkImport_iff fun _ _ => addErr_iff fun _ => Iff.rfl)
def wrongPlaceX (a b c : T) : X := importX (a ++ (cs " module incorrectly imported from " ++ (b ++ (cs ". Expected " ++ (c ++ cs ". Is this module globally installed?")))))
/-- The tests of the module m, if it came from the file full -/
def ofFile (full pattern m : V) : M V := do
  let f ← getOr m "__file__" full
  let r ← splitExt (← call "os.path.realpath" [← call "os.path.abspath" [f]])
  let g ← splitExt (← call "os.path.realpath" [full])
  let r ← asT r
  let g ← asT g
  if lowerT' r = lowerT' g then do return V.list [← call "self.loadTestsFromModule" [m] [(cs "pattern", pattern)], .bool false]
  else do
    let d ← call "os.path.dirname" [.str r]
    let n ← splitExt (← call "os.path.basename" [full])
    let x ← call "os.path.dirname" [full]
    let a ← reprM n; let b ← reprM d; let c ← reprM x
    raise (wrongPlaceX a b c)
/-- `os.path.splitext(v)[0]` -/
def Ext {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := On (w.ask "os.path.splitext" [v] s) y fun r s => FirstU r w s y K
theorem ext_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Ext v w s y K ↔ y = Then (splitExt v w s) k := by unfold Ext splitExt; rw [bind_run, then_then]; exact on_iff fun _ _ => firstU_iff h
def OfFile (full pattern m : V) (w : World) (s : S) (y : R V) : Prop := GetOr m "__file__" full w s y fun f s => On (w.ask "os.path.abspath" [f] s) y fun f s => On (w.ask "os.path.realpath" [f] s) y fun f s => Ext f w s y fun r s =>
  On (w.ask "os.path.realpath" [full] s) y fun f s => Ext f w s y fun g s => AsT r s y fun r => AsT g s y fun g =>
  (lowerT' r = lowerT' g → On (w.ask "self.loadTestsFromModule" [m] s [(cs "pattern", pattern)]) y fun t s => y = (.ok (V.list [t, .bool false]), s)) ∧
  (¬lowerT' r = lowerT' g → On (w.ask "os.path.dirname" [.str r] s) y fun d s => On (w.ask "os.path.basename" [full] s) y fun b s => Ext b w s y fun n s => On (w.ask "os.path.dirname" [full] s) y fun x s =>
    Repr n w s y fun a s => Repr d w s y fun b s => Repr x w s y fun c s => y = (.error (wrongPlaceX a b c), s))
theorem ofFile_iff {f p m w s y} : OfFile f p m w s y ↔ y = ofFile f p m w s := by
  unfold OfFile ofFile; simp only [bind_run, then_then, ite_run, pure_run, raise_run]
  exact getOr_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => ext_iff fun _ _ => on_iff fun _ _ => ext_iff fun _ _ => asT_iff fun _ => asT_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl)
    (on_iff fun _ _ => on_iff fun _ _ => ext_iff fun _ _ => on_iff fun _ _ => repr_iff fun _ _ => repr_iff fun _ _ => repr_iff fun _ _ => Iff.rfl)
/-- The tests of the package p, whose name n is in the set meanwhile; the second member says whether to go on into the directory. -/
def ofPackage (c : T) (pattern n p : V) : M V := do
  let f ← getOr p "load_tests" .none
  loading c n do return V.list [← call "self.loadTestsFromModule" [p] [(cs "pattern", pattern)], .bool (decide (f = .none))]
def OfPackage (c : T) (pattern n p : V) (w : World) (s : S) (y : R V) : Prop := GetOr p "load_tests" .none w s y fun f s =>
  Loading c n (fun s x => On (w.ask "self.loadTestsFromModule" [p] s [(cs "pattern", pattern)]) x fun t s => (f = .none → x = (.ok (V.list [t, .bool true]), s)) ∧ (¬f = .none → x = (.ok (V.list [t, .bool false]), s))) s y fun r s => y = (.ok r, s)
theorem ofPackage_iff {c q n p w s y} : OfPackage c q n p w s y ↔ y = ofPackage c q n p w s := by
  unfold OfPackage ofPackage; rw [bind_run]; refine getOr_iff fun f s => ?_
  refine (loading_iff (k := fun r s => (.ok r, s)) (fun s x => ?_) fun _ _ => Iff.rfl).trans (by rw [then_pure])
  rw [bind_run]; refine on_iff fun t s => ?_
  by_cases h : f = .none
  · rw [decide_eq_true h]; exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun q => absurd h q⟩⟩
  · rw [decide_eq_false h]; exact ⟨fun l => l.2 h, fun l => ⟨fun q => absurd q h, fun _ => l⟩⟩
/-- The import of the module at this path, and what is done with it -/
def imported (c : T) (full : V) (go : V → V → M V) : M V := do
  let n ← call "self._get_name_from_path" [full]
  match ← tryE (call "self._get_module_from_name" [n]) ["BaseException"] with
  | .inl e => notLoaded c n e
  | .inr m => go n m
def Imported (c : T) (full : V) (Go : V → V → World → S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._get_name_from_path" [full] s) y fun n s =>
  Or (w.ask "self._get_module_from_name" [n] s) ["BaseException"] y (fun e s => NotLoaded c n e w s y) fun m s => Go n m w s y
theorem imported_iff {c f Go} {go : V → V → M V} {w s y} (h : ∀ n m s, Go n m w s y ↔ y = go n m w s) : Imported c f Go w s y ↔ y = imported c f go w s := by
  unfold Imported imported; simp only [bind_run, tryE_run]; exact on_iff fun _ _ => or_iff (fun _ _ => notLoaded_iff) fun _ _ => h _ _ _
/-- `not namespace and not isfile(join(full, '__init__.py'))` -/
def noPackage (full ns : V) : M Bool := do if (← truthM ns) = true then return false else do return !(← isA "os.path.isfile" [← call "os.path.join" [full, st "__init__.py"]])
def NoPackage (full ns : V) (w : World) (s : S) (y : R V) (H K : S → Prop) : Prop := Truth ns w s y fun b s => (b = true → K s) ∧
  (¬b = true → On (w.ask "os.path.join" [full, .str (cs "__init__.py")] s) y fun i s => IsA "os.path.isfile" [i] w s y fun b s => (b = true → K s) ∧ (¬b = true → H s))
theorem noPackage_iff {f ns w s y H K} {k : Bool → S → R V} (h1 : ∀ s, H s ↔ y = k true s) (h : ∀ s, K s ↔ y = k false s) : NoPackage f ns w s y H K ↔ y = Then (noPackage f ns w s) k := by
  unfold NoPackage noPackage; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
  refine truth_iff fun _ _ => if_iff (h _) (on_iff fun _ _ => isA_iff fun b s => ?_)
  cases b with
  | true => exact ⟨fun l => (h _).1 (l.1 rfl), fun l => ⟨fun _ => (h _).2 l, fun q => absurd rfl q⟩⟩
  | false => exact ⟨fun l => (h1 _).1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => (h1 _).2 l⟩⟩
def findPath (c : T) (full pattern : V) (namespace' : Option V) : M V := do
  let b ← asT (← call "os.path.basename" [full])
  if (← isA "os.path.isfile" [full]) = true then
    if validName b = true then do
      if (← isA "self._match_path" [.str b, full, pattern]) = true then imported c full fun _ m => ofFile full pattern m else return nowhere
    else return nowhere
  else if (← isA "os.path.isdir" [full]) = true then do
    if (← noPackage full (dflt namespace' (.bool false))) = true then return nowhere else imported c full fun n p => ofPackage c pattern n p
  else return nowhere
def FindPathAt (c : T) (full pattern : V) (namespace' : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ ns, Arg namespace' (.bool false) ns → On (w.ask "os.path.basename" [full] s) y fun b s => AsT b s y fun b => IsA "os.path.isfile" [full] w s y fun i s =>
  (i = true → (ValidName b → IsA "self._match_path" [.str b, full, pattern] w s y fun i s => (i = true → Imported c full (fun _ m => OfFile full pattern m) w s y) ∧ (¬i = true → y = (.ok nowhere, s))) ∧ (¬ValidName b → y = (.ok nowhere, s))) ∧
  (¬i = true → IsA "os.path.isdir" [full] w s y fun i s => (i = true → NoPackage full ns w s y (fun s => y = (.ok nowhere, s)) fun s => Imported c full (fun n p => OfPackage c pattern n p) w s y) ∧ (¬i = true → y = (.ok nowhere, s)))
theorem findPath_iff {c f p n w s y} : FindPathAt c f p n w s y ↔ y = findPath c f p n w s := by
  unfold FindPathAt findPath; refine (one_iff fun _ => arg_iff).trans ?_; simp only [bind_run, ite_run, pure_run, validName_iff]
  refine on_iff fun _ _ => asT_iff fun _ => isA_iff fun _ _ => if_iff (if_iff (isA_iff fun _ _ => if_iff (imported_iff fun _ _ _ => ofFile_iff) Iff.rfl) Iff.rfl) (isA_iff fun _ _ => if_iff (noPackage_iff (fun _ => ?_) fun _ => ?_) Iff.rfl)
  · rw [if_pos rfl]
  · rw [if_neg (by decide)]; exact imported_iff fun _ _ _ => ofPackage_iff

/-! ### _find_tests -/
/-- `tests, should_recurse = self._find_test_path(...); if tests is not None: yield tests; if should_recurse: ...` -/
def lookAt (path pattern ns : V) (out : List V) : M (List V × Bool) := do
  let r ← pairU (← call "self._find_test_path" [path, pattern, ns])
  return (if r.1 = .none then out else out ++ [r.1], ← truthM r.2)
def LookAt {β : Type} (path pattern ns : V) (out : List V) (w : World) (s : S) (y : R β) (K : List V → Bool → S → Prop) : Prop := On (w.ask "self._find_test_path" [path, pattern, ns] s) y fun r s => PairU r s y fun t g => Truth g w s y fun g s =>
  (t = .none → K out g s) ∧ (¬t = .none → K (out ++ [t]) g s)
theorem lookAt_iff {β : Type} {p q n o w s} {y : R β} {K} {k : List V × Bool → S → R β} (h : ∀ l b s, K l b s ↔ y = k (l, b) s) : LookAt p q n o w s y K ↔ y = Then (lookAt p q n o w s) k := by
  unfold LookAt lookAt; simp only [bind_run, then_then, pure_run, then_ok]
  refine on_iff fun _ _ => pairU_iff fun t _ => truth_iff fun _ _ => ?_
  by_cases q : t = .none
  · rw [if_pos q]; exact ⟨fun l => (h _ _ _).1 (l.1 q), fun l => ⟨fun _ => (h _ _ _).2 l, fun r => absurd q r⟩⟩
  · rw [if_neg q]; exact ⟨fun l => (h _ _ _).1 (l.2 q), fun l => ⟨fun r => absurd r q, fun _ => (h _ _ _).2 l⟩⟩
/-- What is found in the directory `start` under the names l; `out` is what was given before. -/
def inside (c : T) (start pattern : V) : List T → List V → M V
  | [], out => return V.list out
  | p :: l, out => do
    let full ← call "os.path.join" [start, .str p]
    let r ← lookAt full pattern (.bool false) out
    if r.2 = true then do
      let n ← call "self._get_name_from_path" [full]
      let more ← loading c n (do iterM (← call "self._find_tests" [full, pattern, .bool false]))
      inside c start pattern l (r.1 ++ more)
    else inside c start pattern l r.1
def Inside (c : T) (start pattern : V) (w : World) (y : R V) : List T → List V → S → Prop
  | [], out, s => y = (.ok (V.list out), s)
  | p :: l, out, s => On (w.ask "os.path.join" [start, .str p] s) y fun full s => LookAt full pattern (.bool false) out w s y fun out g s =>
    (g = true → On (w.ask "self._get_name_from_path" [full] s) y fun n s => Loading c n (fun s x => On (w.ask "self._find_tests" [full, pattern, .bool false] s) x fun r s => Iter r w s x fun l s => x = (.ok l, s)) s y fun more s =>
      Inside c start pattern w y l (out ++ more) s) ∧ (¬g = true → Inside c start pattern w y l out s)
theorem inside_iff {c a q w y} : ∀ {l out s}, Inside c a q w y l out s ↔ y = inside c a q l out w s
  | [], _, _ => Iff.rfl
  | p :: l, _, _ => by
    unfold Inside inside; simp only [bind_run, ite_run]
    refine on_iff fun _ _ => lookAt_iff fun _ _ _ => if_iff (on_iff fun _ _ => loading_iff (fun _ _ => ?_) fun _ _ => inside_iff) inside_iff
    rw [bind_run]; refine on_iff fun _ _ => ?_; rw [iter_iff (k := fun r s => (.ok r, s)) fun _ _ => Iff.rfl, then_pure]
def textsAll : List V → M (List T) | [] => return [] | v :: l => do let t ← asT v; return t :: (← textsAll l)
def TextsAll {β : Type} (s : S) (y : R β) : List V → (List T → Prop) → Prop | [], K => K [] | v :: l, K => AsT v s y fun t => TextsAll s y l fun r => K (t :: r)
theorem textsAll_iff {β : Type} {w s} {y : R β} : ∀ {l K} {k : List T → S → R β}, (∀ v, K v ↔ y = k v s) → (TextsAll s y l K ↔ y = Then (textsAll l w s) k)
  | [], _, _, h => h _
  | v :: l, _, _, h => by unfold TextsAll textsAll; simp only [bind_run, then_then, pure_run, then_ok]; exact asT_iff fun _ => textsAll_iff fun _ => h _
def allOf (c : T) (start pattern : V) (out : List V) : M V := do let l ← textsAll (← iterM (← call "os.listdir" [start])); inside c start pattern (sortNames l) out
def AllOf (c : T) (start pattern : V) (out : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.listdir" [start] s) y fun d s => Iter d w s y fun l s => TextsAll s y l fun l => ∀ r, Sorted l r → Inside c start pattern w y r out s
theorem allOf_iff {c a q o w s y} : AllOf c a q o w s y ↔ y = allOf c a q o w s := by
  unfold AllOf allOf; simp only [bind_run]
  exact on_iff fun _ _ => iter_iff fun _ _ => textsAll_iff fun _ => ⟨fun h => inside_iff.1 (h _ (sorted_iff.2 rfl)), fun h r q => by rw [sorted_iff.1 q]; exact inside_iff.2 h⟩
def findBody (c : T) (start pattern ns : V) : M V := do
  let n ← call "self._get_name_from_path" [start]
  if (← truthM (← neM n (st "."))) = true then do
    if n ∈ (← packs c) then allOf c start pattern [] else do
      let r ← lookAt start pattern ns []
      if r.2 = true then allOf c start pattern r.1 else return V.list r.1
  else allOf c start pattern []
def FindBody (c : T) (start pattern ns : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._get_name_from_path" [start] s) y fun n s => NotSame n (.str (cs ".")) w s y fun b s => Truth b w s y fun b s =>
  (b = true → Packs c s y fun l => (n ∈ l → AllOf c start pattern [] w s y) ∧ (¬n ∈ l → LookAt start pattern ns [] w s y fun out g s => (g = true → AllOf c start pattern out w s y) ∧ (¬g = true → y = (.ok (V.list out), s)))) ∧
  (¬b = true → AllOf c start pattern [] w s y)
theorem findBody_iff {c a q n w s y} : FindBody c a q n w s y ↔ y = findBody c a q n w s := by
  unfold FindBody findBody; simp only [bind_run, ite_run, pure_run]
  exact on_iff fun _ _ => notSame_iff fun _ _ => truth_iff fun _ _ => if_iff (packs_iff fun _ => if_iff allOf_iff (lookAt_iff fun _ _ _ => if_iff allOf_iff Iff.rfl)) allOf_iff
/-- All that the generator gives, one after the other, when it is run to its end. A StopIteration cannot leave it. -/
def findTests (c : T) (start pattern : V) (namespace' : Option V) : M V := noStopM (findBody c start pattern (dflt namespace' (.bool false)))
def FindTestsAt (c : T) (start pattern : V) (namespace' : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ ns, Arg namespace' (.bool false) ns → ∀ x, FindBody c start pattern ns w s x → NoStop x y
theorem findTests_iff {c a q n w s y} : FindTestsAt c a q n w s y ↔ y = findTests c a q n w s := (one_iff fun _ => arg_iff).trans ((one_iff fun _ => findBody_iff).trans noStop_iff)
end PyLean.TextLibs.Pdb.Out.Dt.Ut
