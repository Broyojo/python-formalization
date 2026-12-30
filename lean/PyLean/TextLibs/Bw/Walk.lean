import PyLean.TextLibs.Bw.Read

/-! Lib/pyclbr.py: _ModuleBrowser, _create_tree and _main -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff)

/-! ### _ModuleBrowser.__init__ (:186-192) -/
/-- The five arguments are kept as they are, and stack is a new empty list. -/
def brInit (module path file tree inp : V) : M V := do
  let r ← newList
  let _ ← keep [("self.path", path), ("self.tree", tree), ("self.file", file), ("self.module", module), ("self.inpackage", inp), ("self.stack", r)]
  return .none
def BrInitAt (module path file tree inp : V) (w : World) (s : S) (y : R V) : Prop := Got (NewList w s) y fun r s =>
  Got (fun z : R V => z = (.ok .none, told [("self.path", path), ("self.tree", tree), ("self.file", file), ("self.module", module), ("self.inpackage", inp), ("self.stack", r)] s)) y fun _ s =>
  y = (.ok .none, s)
theorem brInit_iff {module path file tree inp : V} {w s y} : BrInitAt module path file tree inp w s y ↔ y = brInit module path file tree inp w s := by
  unfold BrInitAt brInit
  bw

/-! ### visit_ClassDef (:194-217) -/
/-- `self.n` of a _ModuleBrowser -/
def me (n : String) : M V := ownA n "_ModuleBrowser"
def Me (n : String) (_ : World) (s : S) (y : R V) : Prop := Own s n "_ModuleBrowser" y fun v => y = (.ok v, s)
theorem me_iff {n w s y} : Me n w s y ↔ y = me n w s := by
  refine (own_iff (n := n) (c := "_ModuleBrowser") (s := s) (w := w) (y := y) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold me; rcases ownA n "_ModuleBrowser" w s with ⟨_ | _, _⟩ <;> rfl
/-- `len(names := name.split(".")) > 1`, with the last two of names -/
def twoOf (v : V) : M (Option (T × T)) := onSome (textOf v) (fun t => return lastTwo t) (raise badShape)
def TwoOf (v : V) (_ : World) (s : S) (y : R (Option (T × T))) : Prop := OnSome (textOf v) (fun t => ∀ r, LastTwo t r → y = (.ok r, s)) (y = (.error badShape, s))
theorem twoOf_iff {v w s y} : TwoOf v w s y ↔ y = twoOf v w s := onSome_iff (fun _ => by simp only [lastTwo_iff, forall_eq]; exact Iff.rfl) Iff.rfl
/-- A base module.class: what the module of the cache has for the class, or the name; nothing at all for a module that is not in the cache -/
def outer (name : V) (p : T × T) (a : List V) : M (List V) := do
  let d ← glob "_modules"
  let b ← Sc.hasIn (.str p.1) d
  ifV b (do let d ← glob "_modules"; let e ← Sc.itemAt d (.str p.1); let v ← Sc.getOf e (.str p.2) [name]; return a ++ [v]) (return a)
def Outer  (name : V) (p : T × T) (a : List V) (w : World) (s : S) (y : R (List V)) : Prop := Glob s "_modules" y fun d =>
  Got (Sc.HasIn (.str p.1) d w s) y fun b s =>
  IfV b w s y (fun s => Glob s "_modules" y fun d =>
  Got (Sc.ItemAt d (.str p.1) w s) y fun e s =>
  Got (Sc.GetOf e (.str p.2) [name] w s) y fun v s =>
  y = (.ok (a ++ [v]), s)) fun s => y = (.ok a, s)
theorem outer_iff {name : V} {p : T × T} {a : List V} {w s y} : Outer  name p a w s y ↔ y = outer name p a w s := by
  unfold Outer  outer
  bw

/-- One base: what the tree has for its text; else as outer says when it has a dot, and else the text -/
def baseOf (x : V) (a : List V) : M (List V) := do
  let name ← call "ast.unparse" [x]
  let t ← me "self.tree"
  let b ← Sc.hasIn name t
  ifV b (do let t ← me "self.tree"; let v ← Sc.itemAt t name; return a ++ [v]) (do let o ← twoOf name; onSome o (fun p => outer name p a) (return a ++ [name]))
def BaseOf  (x : V) (a : List V) (w : World) (s : S) (y : R (List V)) : Prop := On (w.ask "ast.unparse" [x] s) y fun name s =>
  Got (Me "self.tree" w s) y fun t s =>
  Got (Sc.HasIn name t w s) y fun b s =>
  IfV b w s y (fun s => Got (Me "self.tree" w s) y fun t s =>
  Got (Sc.ItemAt t name w s) y fun v s =>
  y = (.ok (a ++ [v]), s)) fun s => Got (TwoOf name w s) y fun o s =>
  OnSome o (fun p => Outer name p a w s y) (y = (.ok (a ++ [name]), s))
theorem baseOf_iff {x : V} {a : List V} {w s y} : BaseOf  x a w s y ↔ y = baseOf x a w s := by
  unfold BaseOf  baseOf
  bw

/-- `self.stack[-1] if self.stack else None` -/
def topOf : M V := do
  let r ← me "self.stack"
  let l ← heldAs listOf r
  onSome l.getLast? (fun v => return v) (return .none)
def TopOf   (w : World) (s : S) (y : R V) : Prop := Got (Me "self.stack" w s) y fun r s =>
  HeldAs listOf r s y fun l =>
  OnSome l.getLast? (fun v => y = (.ok v, s)) (y = (.ok .none, s))
theorem topOf_iff  {w s y} : TopOf   w s y ↔ y = topOf  w s := by
  unfold TopOf  topOf
  bw

/-- `self.stack.pop()` -/
def popped : M V := do
  let r ← me "self.stack"
  let l ← heldAs listOf r
  if l = [] then raise (builtinX "IndexError" ["LookupError"] (cs "pop from empty list")) else Gw.hold r l.dropLast
def Popped   (w : World) (s : S) (y : R V) : Prop := Got (Me "self.stack" w s) y fun r s =>
  HeldAs listOf r s y fun l =>
  (l = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "pop from empty list")), s)) ∧ (¬(l = []) → Gw.Hold r l.dropLast w s y)
theorem popped_iff  {w s y} : Popped   w s y ↔ y = popped  w s := by
  unfold Popped  popped
  bw

/-- At the top level tree[node.name] is c; c is on the stack while the children of the node are visited. -/
def within (node parent c : V) : M V := do
  let _ ← (if parent = .none then (do let t ← me "self.tree"; let k ← method ".name" node []; Sc.setAt t k c) else return .none)
  let r ← me "self.stack"
  let l ← heldAs listOf r
  let _ ← Gw.hold r (l ++ [c])
  let _ ← call "self.generic_visit" [node]
  let _ ← popped
  return .none
def Within  (node parent c : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => (parent = .none → Got (Me "self.tree" w s) z fun t s =>
  Got (Method ".name" node [] [] w s) z fun k s =>
  Sc.SetAt t k c w s z) ∧ (¬(parent = .none) → z = (.ok .none, s))) y fun _ s =>
  Got (Me "self.stack" w s) y fun r s =>
  HeldAs listOf r s y fun l =>
  Got (Gw.Hold r (l ++ [c]) w s) y fun _ s =>
  On (w.ask "self.generic_visit" [node] s) y fun _ s =>
  Got (Popped w s) y fun _ s =>
  y = (.ok .none, s)
theorem within_iff {node parent c : V} {w s y} : Within  node parent c w s y ↔ y = within node parent c w s := by
  unfold Within  within
  bw

/-- A Class with the bases in their order, whose parent is the top of the stack -/
def visitClass (n : Nat) (node : V) : M V := do
  let bs ← method ".bases" node []
  let l ← forA bs (fun x a => baseOf x a) n ([] : List V)
  let parent ← topOf
  let a ← me "self.module"
  let b ← method ".name" node []
  let f ← me "self.file"
  let i ← method ".lineno" node []
  let e ← method ".end_lineno" node []
  let c ← call "Class" [a, b, V.list l, f, i] [(cs "parent", parent), (cs "end_lineno", e)]
  within node parent c
def VisitClassAt (n : Nat) (node : V) (w : World) (s : S) (y : R V) : Prop := Got (Method ".bases" node [] [] w s) y fun bs s =>
  Got (fun z => ForA bs (fun x a s u'' => BaseOf x a w s u'') n ([] : List V) w s z) y fun l s =>
  Got (TopOf w s) y fun parent s =>
  Got (Me "self.module" w s) y fun a s =>
  Got (Method ".name" node [] [] w s) y fun b s =>
  Got (Me "self.file" w s) y fun f s =>
  Got (Method ".lineno" node [] [] w s) y fun i s =>
  Got (Method ".end_lineno" node [] [] w s) y fun e s =>
  On (w.ask "Class" [a, b, V.list l, f, i] s [(cs "parent", parent), (cs "end_lineno", e)]) y fun c s =>
  Within node parent c w s y
theorem visitClass_iff {n : Nat} {node : V} {w s y} : VisitClassAt n node w s y ↔ y = visitClass n node w s := by
  unfold VisitClassAt visitClass
  bw

theorem visitClass_settled (v : V) : Settled fun n => visitClass n v := settled fun n => by unfold visitClass; more
/-! ### visit_FunctionDef (:219-227), visit_AsyncFunctionDef (:229-230) -/
/-- A Function, whose parent is the top of the stack -/
def visitFun (node : V) (async0 : O) : M V := do
  let asy := dflt async0 (V.bool false)
  let parent ← topOf
  let a ← me "self.module"
  let b ← method ".name" node []
  let f ← me "self.file"
  let i ← method ".lineno" node []
  let e ← method ".end_lineno" node []
  let c ← call "Function" [a, b, f, i, parent, asy] [(cs "end_lineno", e)]
  within node parent c
def VisitFunAt (node : V) (async0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ asy, Arg async0 (V.bool false) asy → Got (TopOf w s) y fun parent s =>
  Got (Me "self.module" w s) y fun a s =>
  Got (Method ".name" node [] [] w s) y fun b s =>
  Got (Me "self.file" w s) y fun f s =>
  Got (Method ".lineno" node [] [] w s) y fun i s =>
  Got (Method ".end_lineno" node [] [] w s) y fun e s =>
  On (w.ask "Function" [a, b, f, i, parent, asy] s [(cs "end_lineno", e)]) y fun c s =>
  Within node parent c w s y
theorem visitFun_iff {node : V} {async0 : O} {w s y} : VisitFunAt node async0 w s y ↔ y = visitFun node async0 w s := by
  unfold VisitFunAt visitFun; simp only [arg_all]
  bw

/-- visit_FunctionDef with is_async=True, and None -/
def visitAsync (node : V) : M V := do
  let _ ← call "self.visit_FunctionDef" [node] [(cs "is_async", .bool true)]
  return .none
def VisitAsyncAt (node : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.visit_FunctionDef" [node] s [(cs "is_async", .bool true)]) y fun _ s =>
  y = (.ok .none, s)
theorem visitAsync_iff {node : V} {w s y} : VisitAsyncAt node w s y ↔ y = visitAsync node w s := by
  unfold VisitAsyncAt visitAsync
  bw

/-! ### visit_Import (:232-245), visit_ImportFrom (:247-265) -/
/-- The module is read in the package, and after an ImportError as one of its own; an ImportError or SyntaxError of the second, or a SyntaxError of the first, is passed over. -/
def importOne (m : V) : M V := do
  tryX (tryX (do let k ← method ".name" m []; let p ← me "self.path"; let i ← me "self.inpackage"; call "_readmodule" [k, p, i]) ["ImportError"] (fun _ => (do let k ← method ".name" m []; call "_readmodule" [k, V.list []]))) ["ImportError", "SyntaxError"] (fun _ => return .none)
def ImportOne  (m : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun x : R V => Tried (fun x' : R V => Got (Method ".name" m [] [] w s) x' fun k s =>
  Got (Me "self.path" w s) x' fun p s =>
  Got (Me "self.inpackage" w s) x' fun i s =>
  x' = w.ask "_readmodule" [k, p, i] s) ["ImportError"] x (fun _ s => Got (Method ".name" m [] [] w s) x fun k s =>
  x = w.ask "_readmodule" [k, V.list []] s) fun v s => x = (.ok v, s)) ["ImportError", "SyntaxError"] y (fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)
theorem importOne_iff {m : V} {w s y} : ImportOne  m w s y ↔ y = importOne m w s := by
  unfold ImportOne  importOne
  bw

/-- Each module of an import at the left edge is read. -/
def visitImport (n : Nat) (node : V) : M V := do
  let c ← method ".col_offset" node []
  let b ← Sc.neV c (.int 0)
  ifV b (return .none) (do let ns ← method ".names" node []; let _ ← forA ns (fun x a => importOne x) n V.none; return .none)
def VisitImportAt (n : Nat) (node : V) (w : World) (s : S) (y : R V) : Prop := Got (Method ".col_offset" node [] [] w s) y fun c s =>
  Got (Sc.NeV c (.int 0) w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok .none, s)) fun s => Got (Method ".names" node [] [] w s) y fun ns s =>
  Got (fun z => ForA ns (fun x a s u'' => ImportOne x w s u'') n V.none w s z) y fun _ s =>
  y = (.ok .none, s)
theorem visitImport_iff {n : Nat} {node : V} {w s y} : VisitImportAt n node w s y ↔ y = visitImport n node w s := by
  unfold VisitImportAt visitImport
  bw

theorem visitImport_settled (v : V) : Settled fun n => visitImport n v := settled fun n => by unfold visitImport; more
/-- The number of times that an int says is out of the range of a Py_ssize_t. -/
def farX : X := builtinX "OverflowError" ["ArithmeticError"] (cs "cannot fit 'int' into an index-sized integer")
/-- `c * n` for a text c of one character -/
def times (c : Nat) (v : V) : M T := onSome (numOf v) (fun i => if -2 ^ 63 ≤ i ∧ i < 2 ^ 63 then return List.replicate i.toNat c else raise farX) (if known v = true then raise (typeX (cs "can't multiply sequence by non-int of type '" ++ (kindOf v ++ cs "'"))) else raise badShape)
def Times (c : Nat) (v : V) (_ : World) (s : S) (y : R T) : Prop := OnSome (numOf v) (fun i => (-2 ^ 63 ≤ i ∧ i < 2 ^ 63 → ∀ t : T, (t.length = i.toNat ∧ ∀ d ∈ t, d = c) → y = (.ok t, s)) ∧ (¬(-2 ^ 63 ≤ i ∧ i < 2 ^ 63) → y = (.error farX, s))) ((known v = true → y = (.error (typeX (cs "can't multiply sequence by non-int of type '" ++ (kindOf v ++ cs "'"))), s)) ∧ (¬known v = true → y = (.error badShape, s)))
theorem times_iff {c v w s y} : Times c v w s y ↔ y = times c v w s := onSome_iff (fun i => by rw [ite_run]; exact if_iff ⟨fun h => h _ ⟨List.length_replicate, fun _ m => List.eq_of_mem_replicate m⟩, fun h t q => by rw [List.eq_replicate_iff.2 q]; exact h⟩ Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
/-- `"." * n` -/
def dots (v : V) : M V := do let t ← times 46 v; return .str t
def Dots (v : V) (w : World) (s : S) (y : R V) : Prop := Got (Times 46 v w s) y fun t s => y = (.ok (.str t), s)
theorem dots_iff {v w s y} : Dots v w s y ↔ y = dots v w s := by unfold dots; rw [bind_run]; exact got_iff (fun _ => times_iff) fun _ _ => Iff.rfl
/-- One pair for `import *`: a name with _ at its head is left out. -/
def starOne (x : V) : M V := do
  let q ← unpack2 x
  let k := q.1
  let v := q.2
  let b ← startsT "_" k
  ifV b (return .none) (do let t ← me "self.tree"; Sc.setAt t k v)
def StarOne  (x : V) (w : World) (s : S) (y : R V) : Prop := Unpack2 x w s y fun k v s =>
  Got (StartsT "_" k w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok .none, s)) fun s => Got (Me "self.tree" w s) y fun t s =>
  Sc.SetAt t k v w s y
theorem starOne_iff {x : V} {w s y} : StarOne  x w s y ↔ y = starOne x w s := by
  unfold StarOne  starOne
  bw

/-- One name of `from module import ...`, under its asname when that is true; what the module does not have is passed over. -/
def importName (n : Nat) (d x : V) : M V := do
  let k ← method ".name" x []
  let b ← Sc.hasIn k d
  ifV b (do let k ← method ".name" x []; let v ← Sc.itemAt d k; let t ← me "self.tree"; let a ← method ".asname" x []; let k ← ifV a (return a) (method ".name" x []); Sc.setAt t k v) (do let k ← method ".name" x []; let q ← eqT k "*"; ifV q (do let l ← Sc.itemsV d; forA l (fun x a => starOne x) n V.none) (return .none))
def ImportName  (n : Nat) (d x : V) (w : World) (s : S) (y : R V) : Prop := Got (Method ".name" x [] [] w s) y fun k s =>
  Got (Sc.HasIn k d w s) y fun b s =>
  IfV b w s y (fun s => Got (Method ".name" x [] [] w s) y fun k s =>
  Got (Sc.ItemAt d k w s) y fun v s =>
  Got (Me "self.tree" w s) y fun t s =>
  Got (Method ".asname" x [] [] w s) y fun a s =>
  Got (fun z => IfV a w s z (fun s => z = (.ok a, s)) fun s => Method ".name" x [] [] w s z) y fun k s =>
  Sc.SetAt t k v w s y) fun s => Got (Method ".name" x [] [] w s) y fun k s =>
  Got (EqT k "*" w s) y fun q s =>
  IfV q w s y (fun s => Got (Sc.ItemsV d w s) y fun l s =>
  ForA l (fun x a s u' => StarOne x w s u') n V.none w s y) fun s => y = (.ok .none, s)
theorem importName_iff {n : Nat} {d x : V} {w s y} : ImportName  n d x w s y ↔ y = importName n d x w s := by
  unfold ImportName  importName
  bw

/-- The dict of the module, or none after an ImportError or a SyntaxError -/
def fromWhere (node : V) : M (Option V) := do
  tryX (do let i ← method ".level" node []; let t ← dots i; let q ← method ".module" node []; let t ← ifV q (do let q ← method ".module" node []; addM t q) (return t); let p ← me "self.path"; let i ← me "self.inpackage"; let r ← call "_readmodule" [t, p, i]; return some r) ["ImportError", "SyntaxError"] (fun _ => return none)
def FromWhere  (node : V) (w : World) (s : S) (y : R (Option V)) : Prop := Tried (fun x : R (Option V) => Got (Method ".level" node [] [] w s) x fun i s =>
  Got (Dots i w s) x fun t s =>
  Got (Method ".module" node [] [] w s) x fun q s =>
  Got (fun z' => IfV q w s z' (fun s => Got (Method ".module" node [] [] w s) z' fun q s =>
  AddAt t q w s z') fun s => z' = (.ok t, s)) x fun t s =>
  Got (Me "self.path" w s) x fun p s =>
  Got (Me "self.inpackage" w s) x fun i s =>
  On (w.ask "_readmodule" [t, p, i] s) x fun r s =>
  x = (.ok (some r), s)) ["ImportError", "SyntaxError"] y (fun _ s => y = (.ok none, s)) fun v s => y = (.ok v, s)
theorem fromWhere_iff {node : V} {w s y} : FromWhere  node w s y ↔ y = fromWhere node w s := by
  unfold FromWhere  fromWhere
  bw

/-- The names of an import at the left edge go into the tree. -/
def visitFrom (n : Nat) (node : V) : M V := do
  let c ← method ".col_offset" node []
  let b ← Sc.neV c (.int 0)
  ifV b (return .none) (do let o ← fromWhere node; onSome o (fun d => (do let ns ← method ".names" node []; let _ ← forA ns (fun x a => importName n d x) n V.none; return .none)) (return .none))
def VisitFromAt (n : Nat) (node : V) (w : World) (s : S) (y : R V) : Prop := Got (Method ".col_offset" node [] [] w s) y fun c s =>
  Got (Sc.NeV c (.int 0) w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok .none, s)) fun s => Got (FromWhere node w s) y fun o s =>
  OnSome o (fun d => Got (Method ".names" node [] [] w s) y fun ns s =>
  Got (fun z => ForA ns (fun x a s u'' => ImportName n d x w s u'') n V.none w s z) y fun _ s =>
  y = (.ok .none, s)) (y = (.ok .none, s))
theorem visitFrom_iff {n : Nat} {node : V} {w s y} : VisitFromAt n node w s y ↔ y = visitFrom n node w s := by
  unfold VisitFromAt visitFrom
  bw

theorem importName_le {n d x} : Le (importName n d x) (importName (n + 1) d x) := by unfold importName; more
theorem visitFrom_settled (v : V) : Settled fun n => visitFrom n v := settled fun n => by
  unfold visitFrom
  repeat' first | with_reducible exact le_refl _ | exact forA_le fun _ _ => importName_le | refine le_bind ?_ (fun _ => ?_) | refine le_onSome (fun _ => ?_) ?_ | refine le_ifV ?_ ?_
/-! ### _create_tree (:268-271) -/
/-- `mbrowser.visit(ast.parse(source))`: visit is looked up before the source is parsed. -/
def visitAll (b source : V) : M V := attrFirst b "visit" (do let a ← call "ast.parse" [source]; call "visit" [b, a])
def VisitAll (b source : V) (w : World) (s : S) (y : R V) : Prop := AttrFirst b "visit" s y (On (w.ask "ast.parse" [source] s) y fun a s => y = w.ask "visit" [b, a] s)
theorem visitAll_iff {b c w s y} : VisitAll b c w s y ↔ y = visitAll b c w s := attrFirst_iff (by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl)
/-- A _ModuleBrowser visits the tree of the source; its tree is the answer. -/
def createTree (full path fname source tree inp : V) : M V := do
  let b ← call "_ModuleBrowser" [full, path, fname, tree, inp]
  let _ ← visitAll b source
  method ".tree" b []
def CreateTreeAt (full path fname source tree inp : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_ModuleBrowser" [full, path, fname, tree, inp] s) y fun b s =>
  Got (VisitAll b source w s) y fun _ s =>
  Method ".tree" b [] [] w s y
theorem createTree_iff {full path fname source tree inp : V} {w s y} : CreateTreeAt full path fname source tree inp w s y ↔ y = createTree full path fname source tree inp w s := by
  unfold CreateTreeAt createTree
  bw

/-! ### _main (:274-310) -/
/-- What a call of the lambda lineno_key gives: `getattr(a, 'lineno', 0)` -/
def linenoKey (a : V) : M V := call "getattr" [a, st "lineno", .int 0]
def LinenoKeyAt (a : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "getattr" [a, st "lineno", .int 0] s
theorem linenoKey_iff {a w s y} : LinenoKeyAt a w s y ↔ y = linenoKey a w s := Iff.rfl
/-- `d.values()` as a list -/
def valuesV (d : V) : M V := Sc.onPairs d (fun l => return V.list (l.map (·.2))) (method "values" d [])
def ValuesV (d : V) (w : World) (s : S) (y : R V) : Prop := Sc.OnPairs d s (fun l => y = (.ok (V.list (l.map (·.2))), s)) (Method "values" d [] [] w s y)
theorem valuesV_iff {d w s y} : ValuesV d w s y ↔ y = valuesV d w s := Sc.onPairs_iff (fun _ => Iff.rfl) method_iff
/-- `sorted(d.values(), key=lineno_key, reverse=True)` -/
def sortedV (d : V) : M (List V) := do let v ← valuesV d; let r ← call "sorted" [v] [(cs "key", cls "lineno_key"), (cs "reverse", .bool true)]; onSome (listOf r) (fun l => return l) (raise badShape)
def SortedV (d : V) (w : World) (s : S) (y : R (List V)) : Prop := Got (ValuesV d w s) y fun v s => On (w.ask "sorted" [v] s [(cs "key", cls "lineno_key"), (cs "reverse", .bool true)]) y fun r s => OnSome (listOf r) (fun l => y = (.ok l, s)) (y = (.error badShape, s))
theorem sortedV_iff {d w s y} : SortedV d w s y ↔ y = sortedV d w s := by
  unfold sortedV; simp only [bind_run]; exact got_iff (fun _ => valuesV_iff) fun _ _ => on_iff fun _ _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl
/-- `ob.indent = i`: what is no object, as a list, has no such attribute. -/
def indentAs (x i : V) : M V := if known x = true then raise (noSetX x "indent") else call "setattr" [x, st "indent", i]
def IndentAs (x i : V) (w : World) (s : S) (y : R V) : Prop := (known x = true → y = (.error (noSetX x "indent"), s)) ∧ (¬known x = true → y = w.ask "setattr" [x, st "indent", i] s)
theorem indentAs_iff {x i w s y} : IndentAs x i w s y ↔ y = indentAs x i w s := by unfold indentAs; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- `for ob in l: ob.indent = obj.indent + indent_level` -/
def deeper (obj : V) : List V → M V
  | [] => return .none
  | x :: l => do let i ← method ".indent" obj []; let i ← addM i (.int 2); let _ ← indentAs x i; deeper obj l
def Deeper (obj : V) (w : World) (y : R V) : List V → S → Prop
  | [], s => y = (.ok .none, s)
  | x :: l, s => Got (Method ".indent" obj [] [] w s) y fun i s => Got (AddAt i (.int 2) w s) y fun i s => Got (IndentAs x i w s) y fun _ s => Deeper obj w y l s
theorem deeper_iff {o w y} : ∀ l s, Deeper o w y l s ↔ y = deeper o l w s
  | [], _ => Iff.rfl
  | x :: l, _ => by unfold Deeper deeper; simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => indentAs_iff) fun _ _ => deeper_iff l _
def deeperAll (obj : V) (l : List V) : M V := deeper obj l
def DeeperAll (obj : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := Deeper obj w y l s
theorem deeperAll_iff {o l w s y} : DeeperAll o l w s y ↔ y = deeperAll o l w s := deeper_iff l s
/-- `' ' * n` -/
def blanks (v : V) : M T := times 32 v
def Blanks (v : V) (w : World) (s : S) (y : R T) : Prop := Times 32 v w s y
theorem blanks_iff {v w s y} : Blanks v w s y ↔ y = blanks v w s := times_iff
/-- The line of a class or of a function; nothing for another object -/
def showOne (obj : V) : M V := do
  isA false obj (cls "Class") (do let i ← method ".indent" obj []; let b ← blanks i; let a ← method ".name" obj []; let p ← method ".super" obj []; let l ← method ".lineno" obj []; let a ← fmt a; let p ← fmt p; let l ← fmt l; call "print" [.str (b ++ (cs "class " ++ (a ++ 32 :: (p ++ 32 :: l))))]) (isA false obj (cls "Function") (do let i ← method ".indent" obj []; let b ← blanks i; let a ← method ".name" obj []; let l ← method ".lineno" obj []; let a ← fmt a; let l ← fmt l; call "print" [.str (b ++ (cs "def " ++ (a ++ 32 :: l)))]) (return .none))
def ShowOne  (obj : V) (w : World) (s : S) (y : R V) : Prop := IsA false obj (cls "Class") w s y (fun s => Got (Method ".indent" obj [] [] w s) y fun i s =>
  Got (Blanks i w s) y fun b s =>
  Got (Method ".name" obj [] [] w s) y fun a s =>
  Got (Method ".super" obj [] [] w s) y fun p s =>
  Got (Method ".lineno" obj [] [] w s) y fun l s =>
  Fmt a w s y fun a s =>
  Fmt p w s y fun p s =>
  Fmt l w s y fun l s =>
  y = w.ask "print" [.str (b ++ (cs "class " ++ (a ++ 32 :: (p ++ 32 :: l))))] s) fun s => IsA false obj (cls "Function") w s y (fun s => Got (Method ".indent" obj [] [] w s) y fun i s =>
  Got (Blanks i w s) y fun b s =>
  Got (Method ".name" obj [] [] w s) y fun a s =>
  Got (Method ".lineno" obj [] [] w s) y fun l s =>
  Fmt a w s y fun a s =>
  Fmt l w s y fun l s =>
  y = w.ask "print" [.str (b ++ (cs "def " ++ (a ++ 32 :: l)))] s) fun s => y = (.ok .none, s)
theorem showOne_iff {obj : V} {w s y} : ShowOne  obj w s y ↔ y = showOne obj w s := by
  unfold ShowOne  showOne
  bw

/-- One turn: a list is passed over; an object without an indent gets 0; its children in the order of their lines, two deeper, are put behind the others; then its line is printed. What is left for the next turns -/
def showObj (obj : V) (rest : List V) : M (List V) := do
  if known obj = true then if (listOf obj).isSome = true then return rest else raise badShape else (do let q ← call "isinstance" [obj, cls "list"]; ifV q (return rest) (do let q ← call "hasattr" [obj, st "indent"]; let _ ← ifV q (return .none) (call "setattr" [obj, st "indent", .int 0]); let more ← isA false obj (cls "_Object") (do let c ← method ".children" obj []; let l ← sortedV c; let _ ← deeperAll obj l; return l) (return ([] : List V)); let _ ← showOne obj; return rest ++ more))
def ShowObj  (obj : V) (rest : List V) (w : World) (s : S) (y : R (List V)) : Prop := (known obj = true → ((listOf obj).isSome = true → y = (.ok rest, s)) ∧ (¬((listOf obj).isSome = true) → y = (.error badShape, s))) ∧ (¬(known obj = true) → On (w.ask "isinstance" [obj, cls "list"] s) y fun q s =>
  IfV q w s y (fun s => y = (.ok rest, s)) fun s => On (w.ask "hasattr" [obj, st "indent"] s) y fun q s =>
  Got (fun z => IfV q w s z (fun s => z = (.ok .none, s)) fun s => z = w.ask "setattr" [obj, st "indent", .int 0] s) y fun _ s =>
  Got (fun z => IsA false obj (cls "_Object") w s z (fun s => Got (Method ".children" obj [] [] w s) z fun c s =>
  Got (SortedV c w s) z fun l s =>
  Got (DeeperAll obj l w s) z fun _ s =>
  z = (.ok l, s)) fun s => z = (.ok ([] : List V), s)) y fun more s =>
  Got (ShowOne obj w s) y fun _ s =>
  y = (.ok (rest ++ more), s))
theorem showObj_iff {obj : V} {rest : List V} {w s y} : ShowObj  obj rest w s y ↔ y = showObj obj rest w s := by
  unfold ShowObj  showObj
  bw

/-- `while objs: obj = objs.pop()`: from the end -/
def showAll : Nat → List V → M V
  | 0, _ => raise fuelX
  | n + 1, l => match l.getLast? with | none => return .none | some o => do let r ← showObj o l.dropLast; showAll n r
def ShowAll (w : World) (y : R V) : Nat → List V → S → Prop
  | 0, _, s => y = (.error fuelX, s)
  | n + 1, l, s => (l = [] → y = (.ok .none, s)) ∧ ∀ r o, l = r ++ [o] → Got (ShowObj o r w s) y fun r s => ShowAll w y n r s
theorem showAll_iff {w y} : ∀ n l s, ShowAll w y n l s ↔ y = showAll n l w s
  | 0, _, _ => Iff.rfl
  | n + 1, l, s => by
    unfold ShowAll showAll
    rcases List.eq_nil_or_concat l with rfl | ⟨r, o, rfl⟩
    · exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun r o e => by simp at e⟩⟩
    · rw [List.concat_eq_append, List.getLast?_append]
      show _ ↔ y = (do let r ← showObj o (r ++ [o]).dropLast; showAll n r : M V) w s
      rw [bind_run, List.dropLast_concat]
      refine Iff.trans ⟨fun q => q.2 r o rfl, fun q => ⟨fun e => by simp at e, fun a b e => ?_⟩⟩ (got_iff (fun _ => showObj_iff) fun _ _ => showAll_iff n _ _)
      obtain ⟨rfl, e⟩ := List.append_inj' e rfl; obtain rfl : o = b := by simpa using e
      exact q
theorem showAll_le : ∀ n l, Le (showAll n l) (showAll (n + 1) l)
  | 0, _ => le_none _
  | n + 1, l => by
    show Le (match l.getLast? with | none => return .none | some o => do let r ← showObj o l.dropLast; showAll n r) (match l.getLast? with | none => return .none | some o => do let r ← showObj o l.dropLast; showAll (n + 1) r)
    cases l.getLast? with
    | none => exact le_refl _
    | some o => exact le_bind (le_refl _) fun _ => showAll_le n _
def shownAll (n : Nat) (l : List V) : M V := showAll n l
def ShownAll (n : Nat) (l : List V) (w : World) (s : S) (y : R V) : Prop := ShowAll w y n l s
theorem shownAll_iff {n l w s y} : ShownAll n l w s y ↔ y = shownAll n l w s := showAll_iff n l s
/-- `mod.lower().endswith(".py")` and `mod[:-3]` for a text -/
def noPy (v : V) : M V := do let l ← lowerM v; onSome (textOf l) (fun t => if cs ".py" <:+ t then sliceD v "[:-3]" "slice(None, -3, None)" (fun l => l.take (l.length - 3)) else return v) (raise badShape)
def NoPy (v : V) (w : World) (s : S) (y : R V) : Prop := Got (LowerAt v w s) y fun l s => OnSome (textOf l) (fun t => (cs ".py" <:+ t → SliceD v "[:-3]" "slice(None, -3, None)" (fun l => l.take (l.length - 3)) w s y) ∧ (¬cs ".py" <:+ t → y = (.ok v, s))) (y = (.error badShape, s))
theorem noPy_iff {v w s y} : NoPy v w s y ↔ y = noPy v w s := by unfold NoPy noPy; bw
/-- The first argument, or the file of the module after any exception -/
def argMod : M V := do
  tryX (do let v ← sysA "argv"; Sc.itemAt v (.int 1)) ["BaseException"] (fun _ => (do let v ← glob "__file__"; return v))
def ArgMod   (w : World) (s : S) (y : R V) : Prop := Tried (fun x : R V => SysA s "argv" x fun v =>
  Sc.ItemAt v (.int 1) w s x) ["BaseException"] y (fun _ s => Glob s "__file__" y fun v =>
  y = (.ok v, s)) fun v s => y = (.ok v, s)
theorem argMod_iff  {w s y} : ArgMod   w s y ↔ y = argMod  w s := by
  unfold ArgMod  argMod
  bw

/-- The name and the path for readmodule_ex -/
def whereIs (e m : V) : M (V × V) := do
  ifV e (do let d ← call "os.path.dirname" [m]; let b ← call "os.path.basename" [m]; let k ← noPy b; return (k, V.list [d])) (return (m, V.list []))
def WhereIs  (e m : V) (w : World) (s : S) (y : R (V × V)) : Prop := IfV e w s y (fun s => On (w.ask "os.path.dirname" [m] s) y fun d s =>
  On (w.ask "os.path.basename" [m] s) y fun b s =>
  Got (NoPy b w s) y fun k s =>
  y = (.ok (k, V.list [d]), s)) fun s => y = (.ok (m, V.list []), s)
theorem whereIs_iff {e m : V} {w s y} : WhereIs  e m w s y ↔ y = whereIs e m w s := by
  unfold WhereIs  whereIs
  bw

/-- The module of sys.argv[1], a file by its directory and its name without .py, or this file, is read, and each class and function with what is in it is printed, by the order of the lines. -/
def mainB (n : Nat) : M V := do
  let _ ← call "import" [st "os"]
  let m ← argMod
  let e ← call "os.path.exists" [m]
  let a ← whereIs e m
  let d ← call "readmodule_ex" [a.1, a.2]
  let l ← sortedV d
  shownAll n l
def MainBAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [st "os"] s) y fun _ s =>
  Got (ArgMod w s) y fun m s =>
  On (w.ask "os.path.exists" [m] s) y fun e s =>
  Got (WhereIs e m w s) y fun a s =>
  On (w.ask "readmodule_ex" [a.1, a.2] s) y fun d s =>
  Got (SortedV d w s) y fun l s =>
  ShownAll n l w s y
theorem mainB_iff {n : Nat} {w s y} : MainBAt n w s y ↔ y = mainB n w s := by
  unfold MainBAt mainB
  bw

theorem mainB_settled : Settled mainB := settled fun n => by
  unfold mainB; repeat' first | exact le_refl _ | exact showAll_le _ _ | refine le_bind ?_ (fun _ => ?_)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw
