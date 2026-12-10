import PyLean.ImportSys.PkgutilProps

/-!
`walk_packages` (`Lib/pkgutil.py:40-94`) does not terminate on a finite world in which a
package's `__path__` leads back to a directory the walk is already inside.

The comment at `:91` says "don't traverse path items we've seen before", and `seen` is the
recursion guard. But `seen` is a nested `def` whose default `m={}` is evaluated each time
`walk_packages` runs, and the recursive `yield from walk_packages(path, ...)` is a new run: each
level starts with an empty `seen`, so a `__path__` item seen at an outer level is walked again
at every inner level.

The statement is over static worlds: each directory's importer lists the packages in it
(`ls`), and each package's `__path__` is a list of directories (`pathOf`, by full name). Every
listed module is a package and imports succeed. When all `__path__` directories come from a
finite list `D`, a walk that did not revisit them would recurse at most `len(D) + 2` levels
deep; the property says the walk finishes for some recursion depth and all large enough loop
fuel.
-/

namespace PyLean.ImportSys.Run

/-- The heap of lists the world allocates (iterator values and `__path__` lists). -/
abbrev Heap := List (List Obj)

def alloc (l : List Obj) : RM Heap Obj := fun s => ({ s with u := s.u ++ [l] }, .ok (.ref s.u.length))

def heapGet (i : Nat) (s : St Heap) : List Obj := s.u.getD i []

/-- `bool(l)` for list `i` of the heap. -/
def heapTruthy (i : Nat) : RM Heap Bool := fun s => (s, .ok !(heapGet i s).isEmpty)

/-- The `n`-th value of iterating list `i` of the heap. -/
def heapItem (i n : Nat) : RM Heap (Option Obj) := fun s => (s, .ok (heapGet i s)[n]?)

/-- A static world: the packages each directory's importer lists, and each package's
`__path__`. -/
structure SWorld where
  ls : String → List String
  pathOf : String → List String

/-- The world as callbacks: the path hook `0` gives the importer `dir` for a directory (a `str`
object); `importer.iter_modules(prefix)` is an iterator over `prefix + name` for the listed
names, each unpacking to `(name, True)`; `__import__(name)` puts a module (the `str` `name`)
into `sys.modules`; `module.__path__` is a new list of the `pathOf` directories. -/
def swOps (W : SWorld) : Ops Heap where
  getAttr o a := match o with
    | .str x =>
      if a = "iter_modules" then pure (.str x)
      else if a = "__path__" then alloc ((W.pathOf x).map .str)
      else raise (mkE "AttributeError" a)
    | _ => raise (mkE "AttributeError" a)
  call f args := match f, args with
    | .int 0, [.str d] => pure (.str d)
    | .str d, [.str pre] => alloc ((W.ls d).map (fun c => .str (pre ++ c)))
    | _, _ => raise (mkE "TypeError" "not callable")
  truthy o := match o with
    | .ref i => heapTruthy i
    | _ => pure true
  item o n := match o with
    | .ref i => heapItem i n
    | _ => raise (mkE "TypeError" "not iterable")
  unpack2 o := pure (o, .bool true)
  import_ n := modSet n (.str n)
  importModule _ := pure .none
  findSpec _ := pure .none
  warn _ := pure ()
  exec _ _ := pure ()
  dictOf _ := pure 0
  executable := "python3"
  fsdecode o := match o with
    | .str p => pure p
    | _ => raise (mkE "TypeError" "not a path")
  abspath p := pure p
  openCode _ := pure .none
  read _ _ := pure []
  close _ := pure ()
  marshalLoad _ := pure .none
  compile _ _ _ := pure .none
  kindOf _ := .other
  zipKeys _ := pure []
  suffixes := []
  isdir _ := pure false
  isfile _ := pure false
  islink _ := pure false
  pexists _ := pure false
  listdir _ := pure []
  bootLoad _ := pure .none
  openText _ := pure .none
  getenv _ := pure none
  cacheFromSource p _ := pure p
  makedirs _ := pure ()
  getData _ := pure []
  sourceToCode _ _ _ := pure .none
  formatExcOnly _ := pure ""
  pathStats _ := pure (0, 0)
  sourceHash _ := pure []
  dumps _ := pure []
  calcMode _ := pure 0
  writeAtomic _ _ _ := pure ()
  parseArgs := pure (false, [])
  stdinLines := pure []
  cacheTag := pure .none

/-- `list(walk_packages(...))`: the consumer collects the names. -/
def collect (acc : List String) (info : ModInfo) : RM Heap (List String) := pure (acc ++ [info.name])

/-- The start state: the one path hook, nothing cached, nothing imported. -/
def s0 : St Heap := { u := [], hooks := [.int 0] }

/-- `list(walk_packages(top))` finishes on every static world whose `__path__` directories come
from a finite list: for some recursion depth, with enough loop fuel, the model does not run out
of depth. -/
def WalkTerminates : Prop :=
  ∀ (W : SWorld) (top : List String), (∃ D : List String, ∀ n d, d ∈ W.pathOf n → d ∈ D) →
    ∃ depth fuel0, ∀ fuel ≥ fuel0,
      (walk (swOps W) fuel .none collect depth (.list (top.map .str)) "" [] s0).2 ≠ .error fuelE

/-- The counterexample, the layout of the reproducer: `R/a/__init__.py` (directory `A` is
`R/a`) and `A/b/__init__.py` setting `__path__ = [A]`. -/
def W0 : SWorld where
  ls d := if d = "R" then ["a"] else if d = "A" then ["b"] else []
  pathOf _ := ["A"]

def WInv (s : St Heap) : Prop :=
  s.hooks = [.int 0] ∧ ∀ x, lk x s.pic = none ∨ lk x s.pic = some (.str x)

theorem lk_setK_eq' {β : Type} (k x : String) (v : β) (l : List (String × β)) :
    lk x (setK k v l) = if k = x then some v else lk x l := by
  by_cases h : k = x
  · subst h; simp [lk_setK_self]
  · simp [h, lk_setK_ne v (Ne.symm h)]

theorem winv_pic (s : St Heap) (X : String) (h : WInv s) (hp : lk X s.pic = none) :
    WInv { s with pic := setK X (.str X) s.pic } := by
  refine ⟨h.1, fun x => ?_⟩
  show lk x (setK X (.str X) s.pic) = none ∨ lk x (setK X (.str X) s.pic) = some (.str x)
  rw [lk_setK_eq']
  by_cases hx : X = x
  · subst hx; simp
  · simp only [hx, if_false]; exact h.2 x

/-- `get_importer(X)` in the world: the importer is the `str` `X`, cached on first use. -/
theorem w0_importer (X : String) (f : Nat) (s : St Heap) (hs : WInv s) :
    ∃ s1, getImporter (swOps W0) (f + 2) (.str X) s = (s1, .ok (.str X)) ∧ WInv s1 ∧
      s1.u = s.u ∧ s1.modules = s.modules := by
  rcases hs.2 X with hp | hp
  · refine ⟨{ s with pic := setK X (.str X) s.pic }, ?_, winv_pic s X hs hp, rfl, rfl⟩
    simp [getImporter, picGet, hp, hookLoop, hs.1, swOps]
  · exact ⟨s, by simp [getImporter, picGet, hp, swOps], hs, rfl, rfl⟩

/-- One level: from directory `X` listing the one package `c`, the walk imports `pre + c`,
reads its `__path__ = ['A']` (new to this call's `seen`), and recurses on `['A']` with prefix
`pre + c + '.'`; if every such recursion runs out of depth, so does this level. -/
theorem walk_step (X c : String) (hX : W0.ls X = [c]) (d f : Nat)
    (IH : ∀ pre acc s r, walk (swOps W0) (f + 2) .none collect d (.list [.str "A"]) pre acc s = r →
      WInv s → r.2 = .error fuelE) :
    ∀ pre acc s, WInv s → ∃ s',
      walk (swOps W0) (f + 2) .none collect (d + 1) (.list [.str X]) pre acc s = (s', .error fuelE) := by
  intro pre acc s hs
  let O := swOps W0
  obtain ⟨s1, hg, hs1, hu1, hm1⟩ := w0_importer X f s hs
  let name := pre ++ c
  let L := s1.u.length
  let s2 : St Heap := { s1 with u := s1.u ++ [[.str name]] }
  let s3 : St Heap := { s2 with modules := setK name (.str name) s2.modules }
  let L' := s3.u.length
  let s4 : St Heap := { s3 with u := s3.u ++ [[.str "A"]] }
  let rec_ := fun (l : List Obj) (pre : String) (acc : List String) =>
    walk O (f + 2) .none collect d (.list l) pre acc
  have hs4 : WInv s4 := hs1
  obtain ⟨s5, hrec⟩ : ∃ s5, rec_ [.str "A"] (name ++ ".") (acc ++ [name]) s4 = (s5, .error fuelE) := by
    have := IH (name ++ ".") (acc ++ [name]) s4 _ rfl hs4
    exact ⟨(rec_ [.str "A"] (name ++ ".") (acc ++ [name]) s4).1, by rw [← this]⟩
  let info : ModInfo := { finder := .str X, name := name, ispkg := .bool true }
  have WR := walkRules_proven Heap (List String) O (f + 2) .none collect pre (.list [.str X]) acc s2
  have hk : collect acc info s2 = (s2, .ok (acc ++ [name])) := rfl
  have ht : truthyM O info.ispkg s2 = (s2, .ok true) := rfl
  have hi : walkImport O .none info.name s2 = (s3, .ok true) :=
    (walkImportRules_proven Heap O .none name s2).1 s3 rfl
  have hm : lk info.name s3.modules = some (.str name) := lk_setK_self _ _ _
  have hga : getattrD O (.str name) "__path__" .none s3 = (s4, .ok (.ref L')) := by
    simp [getattrD, O, swOps, alloc, W0, s4, L']
  have ht' : truthyM O (.ref L') s4 = (s4, .ok true) := by
    simp [truthyM, O, swOps, heapTruthy, heapGet, s4, L']
  have hun : unseen O (.obj (.ref L')) (f + 2) 0 [] [] s4 = (s4, .ok ([.str "A"], [.str "A"])) := by
    simp only [unseen, srcItem, O, swOps, bind_run]
    simp [heapItem, heapGet, s4, L']
  have hws : walkStep O (f + 2) .none collect rec_ ([], acc) info s2 = (s5, .error fuelE) := by
    rw [(((((((WR.2.2 rec_ [] info).2 s2 (acc ++ [name]) hk).2.2 s2 ht).2.2 s3 hi).2 (.str name) hm).2
      s4 (.ref L') hga).2.2 s4 ht').2 s4 [.str "A"] [.str "A"] hun, hrec]
  have IM := iterModulesRules_proven Heap (List Obj × List String) O (f + 2) pre
    (walkStep O (f + 2) .none collect rec_) ([], acc) s2
  have hstep : imStep (walkStep O (f + 2) .none collect rec_) (.str X) ([], ([], acc)) (name, .bool true) s2 =
      (s5, .error fuelE) := by
    rw [IM.2.2.2.2.2.2 (.str X) [] ([], acc) (name, .bool true) (by simp)]
    have hws' : walkStep O (f + 2) .none collect rec_ ([], acc)
        { finder := .str X, name := (name, Obj.bool true).1, ispkg := (name, Obj.bool true).2 } s2 =
        (s5, .error fuelE) := hws
    rw [hws']
  have hha : hasattrM O (.str X) "iter_modules" s1 = (s1, .ok true) := by
    simp [hasattrM, O, swOps]
  have hca : callM O (.str X) "iter_modules" [.str pre] s1 = (s2, .ok (.ref L)) := by
    simp [callM, O, swOps, hX, alloc, s2, L, name]
  have IIM := iterImporterModulesRules_proven Heap (List String × (List Obj × List String)) O (f + 2)
    (.str X) pre (imStep (walkStep O (f + 2) .none collect rec_) (.str X)) ([], ([], acc)) s1
  have hgen : imBody O (f + 2) pre (walkStep O (f + 2) .none collect rec_) ([], ([], acc)) (.str X) s1 =
      (s5, .error fuelE) := by
    rw [IM.2.2.2.2.1, ((IIM.2.2.1 rfl).2.2 s1 hha).2 s2 (.ref L) hca]
    have FS := forSrcRules_proven Heap (List String × (List Obj × List String)) O (.obj (.ref L))
    rw [(FS _ (f + 1) 0 ([], ([], acc)) s2).2.2.2 s2 (.str name) (by simp [srcItem, O, swOps, heapItem, heapGet, s2, L])]
    have hu := ((iterImporterModulesRules_proven Heap (List String × (List Obj × List String)) O (f + 2)
      (.str X) pre (imStep (walkStep O (f + 2) .none collect rec_) (.str X)) ([], ([], acc)) s2).2.2.2.2)
      ([], ([], acc)) (.str name) s2 name (.bool true) rfl
    rw [hu, hstep]
  have FS0 := forSrcRules_proven Heap (List String × (List Obj × List String)) O (.list [.str X])
  have hfor := (FS0 (fun st item => (getImporter O (f + 2) item >>= fun i =>
      imBody O (f + 2) pre (walkStep O (f + 2) .none collect rec_) st i)) (f + 1) 0 ([], ([], acc)) s).2.2.2
      s (.str X) rfl
  refine ⟨s5, ?_⟩
  have WR0 := walkRules_proven Heap (List String) O (f + 2) .none collect pre (.list [.str X]) acc s
  show walk O (f + 2) .none collect (d + 1) (.list [.str X]) pre acc s = _
  rw [WR0.2.1 d]
  rw [((iterModulesRules_proven Heap (List Obj × List String) O (f + 2) pre
    (walkStep O (f + 2) .none collect rec_) ([], acc) s).2.2.1 [.str X])]
  rw [hfor]
  have hg' : getImporter O (f + 2) (.str X) s = (s1, .ok (.str X)) := hg
  simp only [bind_run, hg', hgen]

theorem walkTerminates_refuted : ¬ WalkTerminates := by
  intro H
  obtain ⟨depth, fuel0, hT⟩ := H W0 ["R"] ⟨["A"], fun n d h => by simpa [W0] using h⟩
  have hf := hT (fuel0 + 2) (by omega)
  have hA : ∀ d pre acc s r, walk (swOps W0) (fuel0 + 2) .none collect d (.list [.str "A"]) pre acc s = r →
      WInv s → r.2 = .error fuelE := by
    intro d
    induction d with
    | zero => intro pre acc s r h _; subst h; rfl
    | succ d ih =>
      intro pre acc s r h hs
      obtain ⟨s', h'⟩ := walk_step "A" "b" (by simp [W0]) d fuel0 ih pre acc s hs
      rw [← h, h']
  cases depth with
  | zero => exact hf rfl
  | succ d =>
    obtain ⟨s', h'⟩ := walk_step "R" "a" (by simp [W0]) d fuel0 (hA d) "" [] s0 ⟨rfl, fun x => Or.inl rfl⟩
    apply hf
    show (walk (swOps W0) (fuel0 + 2) .none collect (d + 1) (.list [.str "R"]) "" [] s0).2 = _
    rw [h']

end PyLean.ImportSys.Run
