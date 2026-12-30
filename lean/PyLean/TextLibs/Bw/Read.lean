import PyLean.TextLibs.Tn.Check

/-! Lib/pyclbr.py: the classes _Object, Function and Class, the way to the source of a module, and the walk over its tree -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff)

/-! ### What the functions share. The dicts and lists that have a number are those of Sc/Body.lean. -/
def newList : M V := fresh (V.list [])
def NewList (_ : World) (s : S) (y : R V) : Prop := Fresh (V.list []) s y fun r s => y = (.ok r, s)
theorem newList_iff {w s y} : NewList w s y ↔ y = newList w s := by
  refine (fresh_iff (w := w) (k := fun r s => (.ok r, s)) fun _ _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold newList; rcases fresh (V.list []) w s with ⟨_ | _, _⟩ <;> rfl
theorem globEnd_iff {n w s y} : (Glob s n y fun v => y = (.ok v, s)) ↔ y = glob n w s := by
  refine (glob_iff (n := n) (s := s) (w := w) (y := y) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold glob; split <;> rfl
open Lean Elab Tactic Meta in
/-- One step of a proof as `tn1`, with the clauses for dicts, lists and isinstance -/
elab "bw1" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some (l, _) := t.consumeMData.iff? | throwError "no iff"
  let some c := l.headBeta.getAppFn.constName? | throwError "no head"
  if c == ``IsA then evalTactic (← `(tactic| refine isA_iff (fun _ => ?_) fun _ => ?_))
  else if c == ``Sc.HasIn then evalTactic (← `(tactic| exact Sc.hasIn_iff))
  else if c == ``Sc.SetAt then evalTactic (← `(tactic| exact Sc.setAt_iff))
  else if c == ``Sc.GetOf then evalTactic (← `(tactic| exact Sc.getOf_iff))
  else if c == ``Sc.NewDict then evalTactic (← `(tactic| exact Sc.newDict_iff))
  else if c == ``Sc.ItemsV then evalTactic (← `(tactic| exact Sc.itemsV_iff))
  else if c == ``Gw.Hold then evalTactic (← `(tactic| exact Gw.hold_iff))
  else if c == ``Sc.OnPairs then evalTactic (← `(tactic| refine Sc.onPairs_iff (fun _ => ?_) ?_))
  else evalTactic (← `(tactic| first | tn1 | exact globEnd_iff))
macro "bw" : tactic => `(tactic| repeat' bw1)
/-- t is a, a dot and b, where b has no dot -/
def lastDot : T → Option (T × T)
  | [] => none
  | c :: t => match lastDot t with
    | some p => some (c :: p.1, p.2)
    | none => if c = 46 then some ([], t) else none
def LastDot (t : T) (r : Option (T × T)) : Prop := (46 ∉ t → r = none) ∧ ∀ a b, t = a ++ 46 :: b → 46 ∉ b → r = some (a, b)
theorem lastDot_ok : ∀ t, LastDot t (lastDot t)
  | [] => ⟨fun _ => rfl, fun a b e => by cases a <;> cases e⟩
  | c :: t => by
    have ih := lastDot_ok t
    unfold lastDot
    refine ⟨fun n => ?_, fun a b e nb => ?_⟩
    · rw [ih.1 fun m => n (List.mem_cons_of_mem _ m)]; exact if_neg fun e => n (by rw [e]; exact List.mem_cons_self ..)
    · cases a with
      | nil => cases e; rw [ih.1 nb]; rfl
      | cons d a => cases e; rw [ih.2 a b rfl nb]
theorem dot_cases : ∀ t : T, 46 ∉ t ∨ ∃ a b, t = a ++ 46 :: b ∧ 46 ∉ b
  | [] => .inl List.not_mem_nil
  | c :: t => by
    rcases dot_cases t with n | ⟨a, b, rfl, nb⟩
    · by_cases e : c = 46
      · exact .inr ⟨[], t, by rw [e]; rfl, n⟩
      · exact .inl fun m => by rcases List.mem_cons.1 m with q | q; exact e q.symm; exact n q
    · exact .inr ⟨c :: a, b, rfl, nb⟩
theorem lastDot_iff {t r} : LastDot t r ↔ r = lastDot t := by
  refine ⟨fun h => ?_, fun h => h ▸ lastDot_ok t⟩
  rcases dot_cases t with n | ⟨a, b, e, nb⟩
  · rw [h.1 n, (lastDot_ok t).1 n]
  · rw [h.2 a b e nb, (lastDot_ok t).2 a b e nb]
/-- The last two parts of `t.split(".")`, when there is more than one -/
def lastTwo (t : T) : Option (T × T) := (lastDot t).map fun p => (match lastDot p.1 with | some q => q.2 | none => p.1, p.2)
def LastTwo (t : T) (r : Option (T × T)) : Prop := (46 ∉ t → r = none) ∧ ∀ a b, t = a ++ 46 :: b → 46 ∉ b → (46 ∉ a → r = some (a, b)) ∧ ∀ c m, a = c ++ 46 :: m → 46 ∉ m → r = some (m, b)
theorem lastTwo_iff {t r} : LastTwo t r ↔ r = lastTwo t := by
  have ok : LastTwo t (lastTwo t) := by
    unfold lastTwo
    refine ⟨fun n => by rw [(lastDot_ok t).1 n]; rfl, fun a b e nb => ?_⟩
    rw [(lastDot_ok t).2 a b e nb]
    exact ⟨fun n => by simp only [Option.map_some, (lastDot_ok a).1 n], fun c m e nm => by simp only [Option.map_some, (lastDot_ok a).2 c m e nm]⟩
  refine ⟨fun h => ?_, fun h => h ▸ ok⟩
  rcases dot_cases t with n | ⟨a, b, e, nb⟩
  · rw [h.1 n, ok.1 n]
  · rcases dot_cases a with n | ⟨c, m, e', nm⟩
    · rw [(h.2 a b e nb).1 n, (ok.2 a b e nb).1 n]
    · rw [(h.2 a b e nb).2 c m e' nm, (ok.2 a b e nb).2 c m e' nm]
/-! ### _Object.__init__ (:55-64), Function.__init__ (:70-75), Class.__init__ (:80-84) -/
/-- The six arguments are kept, children is a new empty dict, and parent.children[name] is self when parent is not None. -/
def objInit (module name file lineno endl parent : V) : M V := do
  let ch ← Sc.newDict []
  let _ ← keep [("self.module", module), ("self.name", name), ("self.file", file), ("self.lineno", lineno), ("self.end_lineno", endl), ("self.parent", parent), ("self.children", ch)]
  if parent = .none then return .none else (do let c ← method ".children" parent []; let _ ← Sc.setAt c name (cls "self"); return .none)
def ObjInitAt (module name file lineno endl parent : V) (w : World) (s : S) (y : R V) : Prop := Got (Sc.NewDict [] w s) y fun ch s =>
  Got (fun z : R V => z = (.ok .none, told [("self.module", module), ("self.name", name), ("self.file", file), ("self.lineno", lineno), ("self.end_lineno", endl), ("self.parent", parent), ("self.children", ch)] s)) y fun _ s =>
  (parent = .none → y = (.ok .none, s)) ∧ (¬(parent = .none) → Got (Method ".children" parent [] [] w s) y fun c s =>
  Got (Sc.SetAt c name (cls "self") w s) y fun _ s =>
  y = (.ok .none, s))
theorem objInit_iff {module name file lineno endl parent : V} {w s y} : ObjInitAt module name file lineno endl parent w s y ↔ y = objInit module name file lineno endl parent w s := by
  unfold ObjInitAt objInit
  bw

/-- What _Object does, then is_async, and for a parent that is a Class parent.methods[name] = lineno -/
def funInit (module name file lineno : V) (parent0 async0 end0 : O) : M V := do
  let parent := dflt parent0 .none
  let asy := dflt async0 (V.bool false)
  let endl := dflt end0 .none
  let _ ← call "super().__init__" [module, name, file, lineno, endl, parent]
  let _ ← keep [("self.is_async", asy)]
  isA false parent (cls "Class") (do let d ← method ".methods" parent []; let _ ← Sc.setAt d name lineno; return .none) (return .none)
def FunInitAt (module name file lineno : V) (parent0 async0 end0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ parent, Arg parent0 .none parent → ∀ asy, Arg async0 (V.bool false) asy → ∀ endl, Arg end0 .none endl → On (w.ask "super().__init__" [module, name, file, lineno, endl, parent] s) y fun _ s =>
  Got (fun z : R V => z = (.ok .none, told [("self.is_async", asy)] s)) y fun _ s =>
  IsA false parent (cls "Class") w s y (fun s => Got (Method ".methods" parent [] [] w s) y fun d s =>
  Got (Sc.SetAt d name lineno w s) y fun _ s =>
  y = (.ok .none, s)) fun s => y = (.ok .none, s)
theorem funInit_iff {module name file lineno : V} {parent0 async0 end0 : O} {w s y} : FunInitAt module name file lineno parent0 async0 end0 w s y ↔ y = funInit module name file lineno parent0 async0 end0 w s := by
  unfold FunInitAt funInit; simp only [arg_all]
  bw

/-- What _Object does, then super, for which a new list stands when it is false, and methods, a new empty dict -/
def clsInit (module name super file lineno : V) (parent0 end0 : O) : M V := do
  let parent := dflt parent0 .none
  let endl := dflt end0 .none
  let _ ← call "super().__init__" [module, name, file, lineno, endl, parent]
  let b ← ifV super (return super) (newList)
  let _ ← keep [("self.super", b)]
  let d ← Sc.newDict []
  let _ ← keep [("self.methods", d)]
  return .none
def ClsInitAt (module name super file lineno : V) (parent0 end0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ parent, Arg parent0 .none parent → ∀ endl, Arg end0 .none endl → On (w.ask "super().__init__" [module, name, file, lineno, endl, parent] s) y fun _ s =>
  Got (fun z => IfV super w s z (fun s => z = (.ok super, s)) fun s => NewList w s z) y fun b s =>
  Got (fun z : R V => z = (.ok .none, told [("self.super", b)] s)) y fun _ s =>
  Got (Sc.NewDict [] w s) y fun d s =>
  Got (fun z : R V => z = (.ok .none, told [("self.methods", d)] s)) y fun _ s =>
  y = (.ok .none, s)
theorem clsInit_iff {module name super file lineno : V} {parent0 end0 : O} {w s y} : ClsInitAt module name super file lineno parent0 end0 w s y ↔ y = clsInit module name super file lineno parent0 end0 w s := by
  unfold ClsInitAt clsInit; simp only [arg_all]
  bw

/-! ### _nest_function (:89-92), _nest_class (:94-97) -/
/-- A Function with the module and the file of ob, whose parent is ob -/
def nestFun (ob name lineno endl : V) (async0 : O) : M V := do
  let asy := dflt async0 (V.bool false)
  let a ← method ".module" ob []
  let f ← method ".file" ob []
  call "Function" [a, name, f, lineno] [(cs "parent", ob), (cs "is_async", asy), (cs "end_lineno", endl)]
def NestFunAt (ob name lineno endl : V) (async0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ asy, Arg async0 (V.bool false) asy → Got (Method ".module" ob [] [] w s) y fun a s =>
  Got (Method ".file" ob [] [] w s) y fun f s =>
  y = w.ask "Function" [a, name, f, lineno] s [(cs "parent", ob), (cs "is_async", asy), (cs "end_lineno", endl)]
theorem nestFun_iff {ob name lineno endl : V} {async0 : O} {w s y} : NestFunAt ob name lineno endl async0 w s y ↔ y = nestFun ob name lineno endl async0 w s := by
  unfold NestFunAt nestFun; simp only [arg_all]
  bw

/-- A Class with the module and the file of ob, whose parent is ob -/
def nestCls (ob name lineno endl : V) (super0 : O) : M V := do
  let sup := dflt super0 .none
  let a ← method ".module" ob []
  let f ← method ".file" ob []
  call "Class" [a, name, sup, f, lineno] [(cs "parent", ob), (cs "end_lineno", endl)]
def NestClsAt (ob name lineno endl : V) (super0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ sup, Arg super0 .none sup → Got (Method ".module" ob [] [] w s) y fun a s =>
  Got (Method ".file" ob [] [] w s) y fun f s =>
  y = w.ask "Class" [a, name, sup, f, lineno] s [(cs "parent", ob), (cs "end_lineno", endl)]
theorem nestCls_iff {ob name lineno endl : V} {super0 : O} {w s y} : NestClsAt ob name lineno endl super0 w s y ↔ y = nestCls ob name lineno endl super0 w s := by
  unfold NestClsAt nestCls; simp only [arg_all]
  bw

/-! ### readmodule (:100-110), readmodule_ex (:112-119) -/
/-- `path or []` -/
def orEmpty (path : V) : M V := do
  ifV path (return path) (return V.list [])
def OrEmpty  (path : V) (w : World) (s : S) (y : R V) : Prop := IfV path w s y (fun s => y = (.ok path, s)) fun s => y = (.ok (V.list []), s)
theorem orEmpty_iff {path : V} {w s y} : OrEmpty  path w s y ↔ y = orEmpty path w s := by
  unfold OrEmpty  orEmpty
  bw

/-- `for key, value in ...: if isinstance(value, Class): res[key] = value` -/
def keepClass (res x : V) : M V := do
  let q ← unpack2 x
  let k := q.1
  let v := q.2
  isA false v (cls "Class") (Sc.setAt res k v) (return .none)
def KeepClass  (res x : V) (w : World) (s : S) (y : R V) : Prop := Unpack2 x w s y fun k v s =>
  IsA false v (cls "Class") w s y (fun s => Sc.SetAt res k v w s y) fun s => y = (.ok .none, s)
theorem keepClass_iff {res x : V} {w s y} : KeepClass  res x w s y ↔ y = keepClass res x w s := by
  unfold KeepClass  keepClass
  bw

/-- A new dict with those pairs of what _readmodule gives whose value is a Class -/
def readMod (n : Nat) (module : V) (path0 : O) : M V := do
  let path := dflt path0 .none
  let res ← Sc.newDict []
  let p ← orEmpty path
  let d ← call "_readmodule" [module, p]
  let l ← Sc.itemsV d
  let _ ← forA l (fun x a => keepClass res x) n V.none
  return res
def ReadModAt (n : Nat) (module : V) (path0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ path, Arg path0 .none path → Got (Sc.NewDict [] w s) y fun res s =>
  Got (OrEmpty path w s) y fun p s =>
  On (w.ask "_readmodule" [module, p] s) y fun d s =>
  Got (Sc.ItemsV d w s) y fun l s =>
  Got (fun z => ForA l (fun x a s u'' => KeepClass res x w s u'') n V.none w s z) y fun _ s =>
  y = (.ok res, s)
theorem readMod_iff {n : Nat} {module : V} {path0 : O} {w s y} : ReadModAt n module path0 w s y ↔ y = readMod n module path0 w s := by
  unfold ReadModAt readMod; simp only [arg_all]
  bw

theorem readMod_settled (m : V) (p : O) : Settled fun n => readMod n m p := settled fun n => by unfold readMod; more
/-- What _readmodule gives, the same object -/
def readModEx (module : V) (path0 : O) : M V := do
  let path := dflt path0 .none
  let p ← orEmpty path
  call "_readmodule" [module, p]
def ReadModExAt (module : V) (path0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ path, Arg path0 .none path → Got (OrEmpty path w s) y fun p s =>
  y = w.ask "_readmodule" [module, p] s
theorem readModEx_iff {module : V} {path0 : O} {w s y} : ReadModExAt module path0 w s y ↔ y = readModEx module path0 w s := by
  unfold ReadModExAt readModEx; simp only [arg_all]
  bw

/-! ### _readmodule (:122-182) -/
/-- `raise ModuleNotFoundError(f"no module named {name!r}", name=name)`: the state has the name. -/
def noModule (name : V) (r : T) : M V := fun _ s => (.error (builtinX "ModuleNotFoundError" ["ImportError"] (cs "no module named " ++ r)), s.put [(cs "raised.name", name)])
def NoModule (name : V) (r : T) (_ : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "ModuleNotFoundError" ["ImportError"] (cs "no module named " ++ r)), told [("raised.name", name)] s)
theorem noModule_iff {a r w s y} : NoModule a r w s y ↔ y = noModule a r w s := Iff.rfl
/-- What bytes and a bytearray say to a text as the argument of their rfind (parse_args_finds_byte, Objects/bytes_methods.c:403-416) -/
def noByteX : X := typeX (cs "argument should be integer or bytes-like object, not 'str'")
/-- `module.rfind('.')` with `module[:i]` and `module[i+1:]` for a text, or an instance of a subclass of str -/
def parted (v : V) : M (Option (T × T)) := fun w s => onSome (textOf (keyText s v)) (fun t => return lastDot t) (if (rawOf v).isSome = true then raise noByteX else if known v = true then raise (attrX v "rfind") else raise badShape) w s
def Parted (v : V) (_ : World) (s : S) (y : R (Option (T × T))) : Prop := OnSome (textOf (keyText s v)) (fun t => ∀ r, LastDot t r → y = (.ok r, s)) (((rawOf v).isSome = true → y = (.error noByteX, s)) ∧ (¬(rawOf v).isSome = true → (known v = true → y = (.error (attrX v "rfind"), s)) ∧ (¬known v = true → y = (.error badShape, s))))
theorem parted_iff {v w s y} : Parted v w s y ↔ y = parted v w s := onSome_iff (fun _ => by simp only [lastDot_iff, forall_eq]; exact Iff.rfl) (by simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl))
/-- The dotted name of the package t in the package inp -/
def inPack (inp : V) (t : T) : M (T) := do
  if inp = .none then return t else (do let a ← strN inp; return a ++ 46 :: t)
def InPack  (inp : V) (t : T) (w : World) (s : S) (y : R (T)) : Prop := (inp = .none → y = (.ok t, s)) ∧ (¬(inp = .none) → StrN inp w s y fun a s =>
  y = (.ok (a ++ 46 :: t), s))
theorem inPack_iff {inp : V} {t : T} {w s y} : InPack  inp t w s y ↔ y = inPack inp t w s := by
  unfold InPack  inPack
  bw

/-- The package before the last dot is read, and then what stands behind it is read in the `__path__` of that; an ImportError when it has none -/
def dotted (path inp : V) (p : T × T) : M V := do
  let parent ← call "_readmodule" [.str p.1, path, inp]
  let pk ← inPack inp p.1
  let b ← Sc.hasIn (st "__path__") parent
  ifV b (do let q ← Sc.itemAt parent (st "__path__"); call "_readmodule" [.str p.2, q, .str pk]) (raise (builtinX "ImportError" [] (cs "No package named " ++ pk)))
def Dotted  (path inp : V) (p : T × T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_readmodule" [.str p.1, path, inp] s) y fun parent s =>
  Got (InPack inp p.1 w s) y fun pk s =>
  Got (Sc.HasIn (st "__path__") parent w s) y fun b s =>
  IfV b w s y (fun s => Got (Sc.ItemAt parent (st "__path__") w s) y fun q s =>
  y = w.ask "_readmodule" [.str p.2, q, .str pk] s) fun s => y = (.error (builtinX "ImportError" [] (cs "No package named " ++ pk)), s)
theorem dotted_iff {path inp : V} {p : T × T} {w s y} : Dotted  path inp p w s y ↔ y = dotted path inp p w s := by
  unfold Dotted  dotted
  bw

/-- The `__path__` of a package -/
def setPath (spec tree : V) : M V := do
  let a ← method ".submodule_search_locations" spec []
  if a = .none then return .none else (do let a ← method ".submodule_search_locations" spec []; Sc.setAt tree (st "__path__") a)
def SetPath  (spec tree : V) (w : World) (s : S) (y : R V) : Prop := Got (Method ".submodule_search_locations" spec [] [] w s) y fun a s =>
  (a = .none → y = (.ok .none, s)) ∧ (¬(a = .none) → Got (Method ".submodule_search_locations" spec [] [] w s) y fun a s =>
  Sc.SetAt tree (st "__path__") a w s y)
theorem setPath_iff {spec tree : V} {w s y} : SetPath  spec tree w s y ↔ y = setPath spec tree w s := by
  unfold SetPath  setPath
  bw

/-- The source, or None when there is no way to it -/
def sourceOf (spec full : V) : M V := do
  tryX (do let l ← method ".loader" spec []; method "get_source" l [full]) ["AttributeError", "ImportError"] (fun _ => return .none)
def SourceOf  (spec full : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun x : R V => Got (Method ".loader" spec [] [] w s) x fun l s =>
  Method "get_source" l [full] [] w s x) ["AttributeError", "ImportError"] y (fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)
theorem sourceOf_iff {spec full : V} {w s y} : SourceOf  spec full w s y ↔ y = sourceOf spec full w s := by
  unfold SourceOf  sourceOf
  bw

/-- The spec is looked for in path + sys.path, or in path alone within a package. The dict is in the cache before the source is read; without a source it is the answer as it is. -/
def lookFor (path inp full tree : V) : M V := do
  let sp ← (if inp = .none then (do let p ← sysA "path"; addM path p) else return path)
  let spec ← call "importlib.util._find_spec_from_path" [full, sp]
  if spec = .none then (do let r ← reprV full; noModule full r) else (do let d ← glob "_modules"; let _ ← Sc.setAt d full tree; let _ ← setPath spec tree; let src ← sourceOf spec full; if src = .none then return tree else (do let l ← method ".loader" spec []; let f ← method "get_filename" l [full]; call "_create_tree" [full, path, f, src, tree, inp]))
def LookFor  (path inp full tree : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => (inp = .none → SysA s "path" z fun p =>
  AddAt path p w s z) ∧ (¬(inp = .none) → z = (.ok path, s))) y fun sp s =>
  On (w.ask "importlib.util._find_spec_from_path" [full, sp] s) y fun spec s =>
  (spec = .none → ReprV w y full s fun r s =>
  NoModule full r w s y) ∧ (¬(spec = .none) → Glob s "_modules" y fun d =>
  Got (Sc.SetAt d full tree w s) y fun _ s =>
  Got (SetPath spec tree w s) y fun _ s =>
  Got (SourceOf spec full w s) y fun src s =>
  (src = .none → y = (.ok tree, s)) ∧ (¬(src = .none) → Got (Method ".loader" spec [] [] w s) y fun l s =>
  Got (Method "get_filename" l [full] [] w s) y fun f s =>
  y = w.ask "_create_tree" [full, path, f, src, tree, inp] s))
theorem lookFor_iff {path inp full tree : V} {w s y} : LookFor  path inp full tree w s y ↔ y = lookFor path inp full tree w s := by
  unfold LookFor  lookFor
  bw

/-- `module in sys.builtin_module_names and inpackage is None` -/
def isBuiltin (module inp : V) : M V := do
  let n ← sysA "builtin_module_names"
  let b ← Xs.inM module n
  ifV b (return .bool (decide (inp = .none))) (return .bool false)
def IsBuiltin  (module inp : V) (w : World) (s : S) (y : R V) : Prop := SysA s "builtin_module_names" y fun n =>
  Got (Xs.InAt module n w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok (.bool (decide (inp = .none))), s)) fun s => y = (.ok (.bool false), s)
theorem isBuiltin_iff {module inp : V} {w s y} : IsBuiltin  module inp w s y ↔ y = isBuiltin module inp w s := by
  unfold IsBuiltin  isBuiltin
  bw

/-- A module that is not in the cache -/
def newMod (module path inp full : V) : M V := do
  let tree ← Sc.newDict []
  let c ← isBuiltin module inp
  ifV c (do let d ← glob "_modules"; let _ ← Sc.setAt d module tree; return tree) (do let o ← parted module; onSome o (fun p => dotted path inp p) (lookFor path inp full tree))
def NewMod  (module path inp full : V) (w : World) (s : S) (y : R V) : Prop := Got (Sc.NewDict [] w s) y fun tree s =>
  Got (IsBuiltin module inp w s) y fun c s =>
  IfV c w s y (fun s => Glob s "_modules" y fun d =>
  Got (Sc.SetAt d module tree w s) y fun _ s =>
  y = (.ok tree, s)) fun s => Got (Parted module w s) y fun o s =>
  OnSome o (fun p => Dotted path inp p w s y) (LookFor path inp full tree w s y)
theorem newMod_iff {module path inp full : V} {w s y} : NewMod  module path inp full w s y ↔ y = newMod module path inp full w s := by
  unfold NewMod  newMod
  bw

/-- The name with that of the package before it -/
def fullName (module inp : V) : M V := do
  if inp = .none then return module else (do let a ← strN inp; let b ← strN module; return .str (a ++ 46 :: b))
def FullName  (module inp : V) (w : World) (s : S) (y : R V) : Prop := (inp = .none → y = (.ok module, s)) ∧ (¬(inp = .none) → StrN inp w s y fun a s =>
  StrN module w s y fun b s =>
  y = (.ok (.str (a ++ 46 :: b)), s))
theorem fullName_iff {module inp : V} {w s y} : FullName  module inp w s y ↔ y = fullName module inp w s := by
  unfold FullName  fullName
  bw

/-- The dict of the cache, the same object, when the full name is there; else the module is looked for. -/
def readIt (module path : V) (inp0 : O) : M V := do
  let inp := dflt inp0 .none
  let full ← fullName module inp
  let d ← glob "_modules"
  let b ← Sc.hasIn full d
  ifV b (do let d ← glob "_modules"; Sc.itemAt d full) (newMod module path inp full)
def ReadItAt (module path : V) (inp0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ inp, Arg inp0 .none inp → Got (FullName module inp w s) y fun full s =>
  Glob s "_modules" y fun d =>
  Got (Sc.HasIn full d w s) y fun b s =>
  IfV b w s y (fun s => Glob s "_modules" y fun d =>
  Sc.ItemAt d full w s y) fun s => NewMod module path inp full w s y
theorem readIt_iff {module path : V} {inp0 : O} {w s y} : ReadItAt module path inp0 w s y ↔ y = readIt module path inp0 w s := by
  unfold ReadItAt readIt; simp only [arg_all]
  bw

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw
