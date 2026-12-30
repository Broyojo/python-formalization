import PyLean.TextLibs.Bw.Walk
import PyLean.TextLibs.Gw.Wrong
import PyLean.TextLibs.Sx.Usual

/-! The laws of Bw/Read.lean and Bw/Walk.lean for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw (errG ob yes_ no_ thenKeep)

/-! ### What the wrong functions are made of. The objects 0 to 3 are the cache, the tree, the stack, and the dict of the module os. -/
def nsb : List String := ["_modules", "object 0", "object 1", "object 2", "object 3", "object 4", "object 5", "raised.name", "self.module", "self.name", "self.file", "self.lineno", "self.end_lineno", "self.parent", "self.children", "self.is_async", "self.super", "self.methods", "self.path", "self.tree", "self.inpackage", "self.stack"]
def bwS (stack : List V) : S := have_ [("_modules", refV 0), ("object 0", dictV [(st "os", refV 3)]), ("object 1", dictV [(st "B", .obj 8)]), ("object 2", V.list stack), ("object 3", dictV [(st "K", .obj 7), (st "_h", .obj 8)]), ("the next object", .int 4),
  ("sys.path", V.list [st "/lib"]), ("sys.builtin_module_names", Dt.tupleV [st "sys"]), ("sys.argv", V.list [st "pyclbr", st "m.py"]), ("__file__", st "/pyclbr.py"),
  ("self.module", st "m"), ("self.path", V.list [st "/q"]), ("self.file", st "m.py"), ("self.tree", refV 1), ("self.inpackage", .none), ("self.stack", refV 2)]
def b0 : S := bwS []
/-- Within the class or function that the object 4 stands for -/
def b1 : S := bwS [.obj 4]
def okV (v : V) : A := .ok v
def okI (i : Int) : A := .ok (.int i)
/-- m, and v is then written into d -/
def andSet (d k v : V) (m : M V) : M V := do let r ← m; let _ ← Sc.setAt d k v; return r
/-- One argument for another -/
def other (f : String) (a b : V) (m : M V) : M V := withArgs f (fun l => l.map fun x => if x = a then b else x) m
/-- The calls after the first k are missing. -/
def cut (k : Nat) (m : M V) : M V := fun w s => match m w s with | (r, t) => (r, { t with log := t.log.take k })
/-- m, and then the exception -/
def endsIn (n : String) (m : M V) : M V := do let _ ← m; raise (builtinX n [] (cs "m"))
/-! ### The constructors and the two helpers of the tests -/
def ObjInitLaw (p : V → V → V → V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : V) (f : V), ∀ w s, Usual w s → ObjInitAt a b c d e f w s (p a b c d e f w s)
theorem objInitLaw : ObjInitLaw objInit := fun _ _ _ _ _ _ _ _ _ => objInit_iff.2 rfl
theorem objInit_wrong {p : V → V → V → V → V → V → M V} (a : V) (b : V) (c : V) (d : V) (e : V) (f : V) (w : World) (s : S) (dif : look nsb (p a b c d e f w s) ≠ look nsb (objInit a b c d e f w s)) (u : Usual w s := by usual) : ¬ObjInitLaw p := fun L => law_wrong (fun _ _ _ => objInit_iff) nsb w s dif (L a b c d e f w s u)
/-- children is a dict that was there. -/
theorem objInit_wrong1 : ¬ObjInitLaw (fun a b c d e f => thenKeep [("self.children", refV 1)] (objInit a b c d e f)) := objInit_wrong (st "m") (st "C") (st "f") (.int 1) (.int 2) .none (tell []) b0 (by decide +kernel)
/-- The parent is not told. -/
theorem objInit_wrong2 : ¬ObjInitLaw (fun a b c d e f => thenKeep [("self.parent", f)] (objInit a b c d e .none)) := objInit_wrong (st "m") (st "C") (st "f") (.int 1) (.int 2) (.obj 5) (tell [okV (refV 1)]) b0 (by decide +kernel)
/-- The two lines change places. -/
theorem objInit_wrong3 : ¬ObjInitLaw (fun a b c d e f => objInit a b c e d f) := objInit_wrong (st "m") (st "C") (st "f") (.int 1) (.int 2) .none (tell []) b0 (by decide +kernel)
/-- The children of the parent have the line. -/
theorem objInit_wrong4 : ¬ObjInitLaw (fun a b c d e f => andSet (refV 1) b d (objInit a b c d e f)) := objInit_wrong (st "m") (st "C") (st "f") (.int 1) (.int 2) (.obj 5) (tell [okV (refV 1)]) b0 (by decide +kernel)
/-- A parent without children is passed over. -/
theorem objInit_wrong5 : ¬ObjInitLaw (fun a b c d e f => calm "AttributeError" .none (objInit a b c d e f)) := objInit_wrong (st "m") (st "C") (st "f") (.int 1) (.int 2) (.obj 5) (tell [errG "AttributeError"]) b0 (by decide +kernel)
def FunInitLaw (p : V → V → V → V → O → O → O → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : O) (f : O) (g : O), ∀ w s, Usual w s → FunInitAt a b c d e f g w s (p a b c d e f g w s)
theorem funInitLaw : FunInitLaw funInit := fun _ _ _ _ _ _ _ _ _ _ => funInit_iff.2 rfl
theorem funInit_wrong {p : V → V → V → V → O → O → O → M V} (a : V) (b : V) (c : V) (d : V) (e : O) (f : O) (g : O) (w : World) (s : S) (dif : look nsb (p a b c d e f g w s) ≠ look nsb (funInit a b c d e f g w s)) (u : Usual w s := by usual) : ¬FunInitLaw p := fun L => law_wrong (fun _ _ _ => funInit_iff) nsb w s dif (L a b c d e f g w s u)
/-- is_async is None when it is left out. -/
theorem funInit_wrong1 : ¬FunInitLaw (fun a b c d e f g => funInit a b c d e (some (f.getD .none)) g) := funInit_wrong (st "m") (st "f") (st "x") (.int 1) none none none (tell []) b0 (by decide +kernel)
/-- The class is not told of its method. -/
theorem funInit_wrong2 : ¬FunInitLaw (fun a b c d e f g => unsaved "object 1" (funInit a b c d e f g)) := funInit_wrong (st "m") (st "f") (st "x") (.int 1) (some (.obj 5)) none none (tell [okN, yes_, okV (refV 1)]) b0 (by decide +kernel)
/-- methods has the function. -/
theorem funInit_wrong3 : ¬FunInitLaw (fun a b c d e f g => andSet (refV 1) b (cls "self") (funInit a b c d e f g)) := funInit_wrong (st "m") (st "f") (st "x") (.int 1) (some (.obj 5)) none none (tell [okN, yes_, okV (refV 1)]) b0 (by decide +kernel)
/-- The end and the parent change places. -/
theorem funInit_wrong4 : ¬FunInitLaw (fun a b c d e f g => withArgs "super().__init__" (fun l => l.take 4 ++ [l.getD 5 .none, l.getD 4 .none]) (funInit a b c d e f g)) := funInit_wrong (st "m") (st "f") (st "x") (.int 1) (some (.obj 5)) none (some (.int 9)) (tell []) b0 (by decide +kernel)
/-- end_lineno is the line when it is left out. -/
theorem funInit_wrong5 : ¬FunInitLaw (fun a b c d e f g => funInit a b c d e f (some (g.getD d))) := funInit_wrong (st "m") (st "f") (st "x") (.int 1) none none none (tell []) b0 (by decide +kernel)
def ClsInitLaw (p : V → V → V → V → V → O → O → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : V) (f : O) (g : O), ∀ w s, Usual w s → ClsInitAt a b c d e f g w s (p a b c d e f g w s)
theorem clsInitLaw : ClsInitLaw clsInit := fun _ _ _ _ _ _ _ _ _ _ => clsInit_iff.2 rfl
theorem clsInit_wrong {p : V → V → V → V → V → O → O → M V} (a : V) (b : V) (c : V) (d : V) (e : V) (f : O) (g : O) (w : World) (s : S) (dif : look nsb (p a b c d e f g w s) ≠ look nsb (clsInit a b c d e f g w s)) (u : Usual w s := by usual) : ¬ClsInitLaw p := fun L => law_wrong (fun _ _ _ => clsInit_iff) nsb w s dif (L a b c d e f g w s u)
/-- super stays None. -/
theorem clsInit_wrong1 : ¬ClsInitLaw (fun a b c d e f g => thenKeep [("self.super", c)] (clsInit a b c d e f g)) := clsInit_wrong (st "m") (st "C") .none (st "f") (.int 1) none none (tell []) b0 (by decide +kernel)
/-- Only the first base -/
theorem clsInit_wrong2 : ¬ClsInitLaw (fun a b c d e f g => thenKeep [("self.super", V.list (((listOf c).getD []).take 1))] (clsInit a b c d e f g)) := clsInit_wrong (st "m") (st "C") (V.list [.obj 3, st "B"]) (st "f") (.int 1) none none (tell []) b0 (by decide +kernel)
/-- methods is a dict that was there. -/
theorem clsInit_wrong3 : ¬ClsInitLaw (fun a b c d e f g => thenKeep [("self.methods", refV 1)] (clsInit a b c d e f g)) := clsInit_wrong (st "m") (st "C") .none (st "f") (.int 1) none none (tell []) b0 (by decide +kernel)
/-- super and methods are one object. -/
theorem clsInit_wrong4 : ¬ClsInitLaw (fun a b c d e f g => thenKeep [("self.methods", refV 4)] (clsInit a b c d e f g)) := clsInit_wrong (st "m") (st "C") .none (st "f") (.int 1) none none (tell []) b0 (by decide +kernel)
/-- The parent is not given on. -/
theorem clsInit_wrong5 : ¬ClsInitLaw (fun a b c d e _ g => clsInit a b c d e none g) := clsInit_wrong (st "m") (st "C") .none (st "f") (.int 1) (some (.obj 5)) none (tell []) b0 (by decide +kernel)
def NestFunLaw (p : V → V → V → V → O → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : O), ∀ w s, Usual w s → NestFunAt a b c d e w s (p a b c d e w s)
theorem nestFunLaw : NestFunLaw nestFun := fun _ _ _ _ _ _ _ _ => nestFun_iff.2 rfl
theorem nestFun_wrong {p : V → V → V → V → O → M V} (a : V) (b : V) (c : V) (d : V) (e : O) (w : World) (s : S) (dif : look nsb (p a b c d e w s) ≠ look nsb (nestFun a b c d e w s)) (u : Usual w s := by usual) : ¬NestFunLaw p := fun L => law_wrong (fun _ _ _ => nestFun_iff) nsb w s dif (L a b c d e w s u)
/-- No parent -/
theorem nestFun_wrong1 : ¬NestFunLaw (fun a b c d e => noKw "Function" (nestFun a b c d e)) := nestFun_wrong (.obj 5) (st "f") (.int 1) (.int 2) none (tell [okS "m", okS "x.py", ob 7]) b0 (by decide +kernel)
/-- is_async is None when it is left out. -/
theorem nestFun_wrong2 : ¬NestFunLaw (fun a b c d e => nestFun a b c d (some (e.getD .none))) := nestFun_wrong (.obj 5) (st "f") (.int 1) (.int 2) none (tell [okS "m", okS "x.py", ob 7]) b0 (by decide +kernel)
/-- The module and the file change places. -/
theorem nestFun_wrong3 : ¬NestFunLaw (fun a b c d e => withArgs "Function" (fun l => [l.getD 2 .none, l.getD 1 .none, l.getD 0 .none, l.getD 3 .none]) (nestFun a b c d e)) := nestFun_wrong (.obj 5) (st "f") (.int 1) (.int 2) none (tell [okS "m", okS "x.py", ob 7]) b0 (by decide +kernel)
/-- None instead of the function -/
theorem nestFun_wrong4 : ¬NestFunLaw (fun a b c d e => do let _ ← nestFun a b c d e; return .none) := nestFun_wrong (.obj 5) (st "f") (.int 1) (.int 2) none (tell [okS "m", okS "x.py", ob 7]) b0 (by decide +kernel)
def NestClsLaw (p : V → V → V → V → O → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : O), ∀ w s, Usual w s → NestClsAt a b c d e w s (p a b c d e w s)
theorem nestClsLaw : NestClsLaw nestCls := fun _ _ _ _ _ _ _ _ => nestCls_iff.2 rfl
theorem nestCls_wrong {p : V → V → V → V → O → M V} (a : V) (b : V) (c : V) (d : V) (e : O) (w : World) (s : S) (dif : look nsb (p a b c d e w s) ≠ look nsb (nestCls a b c d e w s)) (u : Usual w s := by usual) : ¬NestClsLaw p := fun L => law_wrong (fun _ _ _ => nestCls_iff) nsb w s dif (L a b c d e w s u)
/-- No parent -/
theorem nestCls_wrong1 : ¬NestClsLaw (fun a b c d e => noKw "Class" (nestCls a b c d e)) := nestCls_wrong (.obj 5) (st "f") (.int 1) (.int 2) none (tell [okS "m", okS "x.py", ob 7]) b0 (by decide +kernel)
/-- super is [] when it is left out. -/
theorem nestCls_wrong2 : ¬NestClsLaw (fun a b c d e => nestCls a b c d (some (e.getD (V.list [])))) := nestCls_wrong (.obj 5) (st "f") (.int 1) (.int 2) none (tell [okS "m", okS "x.py", ob 7]) b0 (by decide +kernel)
/-- The bases are lost. -/
theorem nestCls_wrong3 : ¬NestClsLaw (fun a b c d e => withArgs "Class" (fun l => l.eraseIdx 2) (nestCls a b c d e)) := nestCls_wrong (.obj 5) (st "f") (.int 1) (.int 2) none (tell [okS "m", okS "x.py", ob 7]) b0 (by decide +kernel)
/-! ### The way to a module -/
def ReadModLaw (p : Nat → V → O → M V) : Prop := ∀ (a : V) (b : O), (∀ n w s, Usual w s → ReadModAt n a b w s (p n a b w s)) ∧ Settled fun n => p n a b
theorem readModLaw : ReadModLaw readMod := fun _ _ => ⟨fun _ _ _ _ => readMod_iff.2 rfl, readMod_settled _ _⟩
theorem readMod_wrong {p : Nat → V → O → M V} (a : V) (b : O) (w : World) (s : S) (dif : look nsb (p 9 a b w s) ≠ look nsb (readMod 9 a b w s)) (u : Usual w s := by usual) : ¬ReadModLaw p := fun L => law_wrong (fun _ _ _ => readMod_iff) nsb w s dif ((L a b).1 9 w s u)
/-- Functions too -/
theorem readMod_wrong1 : ¬ReadModLaw (fun n a b => andSet (refV 4) (st "f") (.obj 6) (readMod n a b)) := readMod_wrong (st "m") none (tell [okV (dictV [(st "C", .obj 5), (st "f", .obj 6)]), yes_, no_]) b0 (by decide +kernel)
/-- The dict of _readmodule -/
theorem readMod_wrong2 : ¬ReadModLaw (fun _ a b => readModEx a b) := readMod_wrong (st "m") none (tell [okV (dictV [(st "C", .obj 5), (st "f", .obj 6)]), yes_, no_]) b0 (by decide +kernel)
/-- The path is None when it is left out. -/
theorem readMod_wrong3 : ¬ReadModLaw (fun n a b => withArgs "_readmodule" (fun l => [l.headD .none, .none]) (readMod n a b)) := readMod_wrong (st "m") none (tell [okV (dictV [(st "C", .obj 5), (st "f", .obj 6)]), yes_, no_]) b0 (by decide +kernel)
/-- A module that is not found has no classes. -/
theorem readMod_wrong4 : ¬ReadModLaw (fun n a b => calm "ImportError" (dictV []) (readMod n a b)) := readMod_wrong (st "m") none (tell [errG "ImportError"]) b0 (by decide +kernel)
def ReadModExLaw (p : V → O → M V) : Prop := ∀ (a : V) (b : O), ∀ w s, Usual w s → ReadModExAt a b w s (p a b w s)
theorem readModExLaw : ReadModExLaw readModEx := fun _ _ _ _ _ => readModEx_iff.2 rfl
theorem readModEx_wrong {p : V → O → M V} (a : V) (b : O) (w : World) (s : S) (dif : look nsb (p a b w s) ≠ look nsb (readModEx a b w s)) (u : Usual w s := by usual) : ¬ReadModExLaw p := fun L => law_wrong (fun _ _ _ => readModEx_iff) nsb w s dif (L a b w s u)
/-- A copy -/
theorem readModEx_wrong1 : ¬ReadModExLaw (fun a b => Sc.copied (readModEx a b)) := readModEx_wrong (st "m") none (tell [okV (refV 3)]) b0 (by decide +kernel)
/-- The path is None when it is left out. -/
theorem readModEx_wrong2 : ¬ReadModExLaw (fun a b => withArgs "_readmodule" (fun l => [l.headD .none, .none]) (readModEx a b)) := readModEx_wrong (st "m") none (tell []) b0 (by decide +kernel)
/-- The path is not looked at. -/
theorem readModEx_wrong3 : ¬ReadModExLaw (fun a _ => readModEx a none) := readModEx_wrong (st "m") (some (V.list [st "/p"])) (tell []) b0 (by decide +kernel)
/-- A module that is not found is an empty one. -/
theorem readModEx_wrong4 : ¬ReadModExLaw (fun a b => calm "ImportError" (dictV []) (readModEx a b)) := readModEx_wrong (st "m") none (tell [errG "ImportError"]) b0 (by decide +kernel)
def ReadItLaw (p : V → V → O → M V) : Prop := ∀ (a : V) (b : V) (c : O), ∀ w s, Usual w s → ReadItAt a b c w s (p a b c w s)
theorem readItLaw : ReadItLaw readIt := fun _ _ _ _ _ _ => readIt_iff.2 rfl
theorem readIt_wrong {p : V → V → O → M V} (a : V) (b : V) (c : O) (w : World) (s : S) (dif : look nsb (p a b c w s) ≠ look nsb (readIt a b c w s)) (u : Usual w s := by usual) : ¬ReadItLaw p := fun L => law_wrong (fun _ _ _ => readIt_iff) nsb w s dif (L a b c w s u)
/-- sys.path is not looked in. -/
theorem readIt_wrong1 : ¬ReadItLaw (fun a b c => seen "sys.path" (V.list []) (readIt a b c)) := readIt_wrong (st "m") (V.list [st "/p"]) none (tell [ob 5, okN, ob 6, okS "x = 1", ob 6, okS "/p/m.py", okV (refV 4)]) b0 (by decide +kernel)
/-- The cache is not looked at. -/
theorem readIt_wrong2 : ¬ReadItLaw (fun a b c => seen "object 0" (dictV []) (readIt a b c)) := readIt_wrong (st "os") (V.list [st "/p"]) none (tell []) b0 (by decide +kernel)
/-- A copy of the dict of the cache -/
theorem readIt_wrong3 : ¬ReadItLaw (fun a b c => Sc.copied (readIt a b c)) := readIt_wrong (st "os") (V.list [st "/p"]) none (tell []) b0 (by decide +kernel)
/-- A module of a package that has the name of a built-in one -/
theorem readIt_wrong4 : ¬ReadItLaw (fun a b c => if a = st "sys" then readIt a b none else readIt a b c) := readIt_wrong (st "sys") (V.list [st "/p"]) (some (st "pkg")) (tell [ob 5, okN, ob 6, okS "x = 1", ob 6, okS "/p/m.py", okV (refV 4)]) b0 (by decide +kernel)
/-- The first dot -/
theorem readIt_wrong5 : ¬ReadItLaw (fun a b c => withArgs "_readmodule" (fun l => st "a" :: l.drop 1) (readIt a b c)) := readIt_wrong (st "a.b.c") (V.list [st "/p"]) none (tell [okV (refV 3)]) b0 (by decide +kernel)
/-- What stands before the dot need not be a package. -/
theorem readIt_wrong6 : ¬ReadItLaw (fun a b c => calm "ImportError" (refV 3) (readIt a b c)) := readIt_wrong (st "os.x") (V.list [st "/p"]) none (tell [okV (refV 3)]) b0 (by decide +kernel)
/-- The module is not kept in the cache. -/
theorem readIt_wrong7 : ¬ReadItLaw (fun a b c => unsaved "object 0" (readIt a b c)) := readIt_wrong (st "m") (V.list [st "/p"]) none (tell [ob 5, okN, ob 6, okS "x = 1", ob 6, okS "/p/m.py", okV (refV 4)]) b0 (by decide +kernel)
/-- The package has no __path__. -/
theorem readIt_wrong8 : ¬ReadItLaw (fun a b c => unsaved "object 4" (readIt a b c)) := readIt_wrong (st "m") (V.list [st "/p"]) none (tell [ob 5, okV (V.list [st "/p/m"]), okV (V.list [st "/p/m"]), errG "ImportError"]) b0 (by decide +kernel)
/-- An OSError of get_source is passed over. -/
theorem readIt_wrong9 : ¬ReadItLaw (fun a b c => calm "OSError" (refV 4) (readIt a b c)) := readIt_wrong (st "m") (V.list [st "/p"]) none (tell [ob 5, okN, ob 6, errG "OSError"]) b0 (by decide +kernel)
/-- The error does not name the module. -/
theorem readIt_wrong10 : ¬ReadItLaw (fun a b c => fun w s => match readIt a b c w s with | (r, t) => (r, t.put [(cs "raised.name", .none)])) := readIt_wrong (st "m") (V.list [st "/p"]) none (tell [okN]) b0 (by decide +kernel)
/-- A module without source is parsed. -/
theorem readIt_wrong11 : ¬ReadItLaw (fun a b c => do let r ← readIt a b c; let _ ← call "_create_tree" [a]; return r) := readIt_wrong (st "m") (V.list [st "/p"]) none (tell [ob 5, okN, ob 6, okN]) b0 (by decide +kernel)
/-- inpackage is the empty text when it is left out. -/
theorem readIt_wrong12 : ¬ReadItLaw (fun a b c => readIt a b (some (c.getD (st "")))) := readIt_wrong (st "m") (V.list [st "/p"]) none (tell [ob 5, okN, ob 6, okS "x = 1", ob 6, okS "/p/m.py", okV (refV 4)]) b0 (by decide +kernel)
/-! ### _ModuleBrowser -/
def BrInitLaw (p : V → V → V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : V), ∀ w s, Usual w s → BrInitAt a b c d e w s (p a b c d e w s)
theorem brInitLaw : BrInitLaw brInit := fun _ _ _ _ _ _ _ _ => brInit_iff.2 rfl
theorem brInit_wrong {p : V → V → V → V → V → M V} (a : V) (b : V) (c : V) (d : V) (e : V) (w : World) (s : S) (dif : look nsb (p a b c d e w s) ≠ look nsb (brInit a b c d e w s)) (u : Usual w s := by usual) : ¬BrInitLaw p := fun L => law_wrong (fun _ _ _ => brInit_iff) nsb w s dif (L a b c d e w s u)
/-- The stack is a list that was there. -/
theorem brInit_wrong1 : ¬BrInitLaw (fun a b c d e => thenKeep [("self.stack", refV 2)] (brInit a b c d e)) := brInit_wrong (st "m") (V.list []) (st "f") (refV 1) .none (tell []) b0 (by decide +kernel)
/-- A new tree -/
theorem brInit_wrong2 : ¬BrInitLaw (fun a b c _ e => do let d ← Sc.newDict []; brInit a b c d e) := brInit_wrong (st "m") (V.list []) (st "f") (refV 1) .none (tell []) b0 (by decide +kernel)
/-- The path and the file change places. -/
theorem brInit_wrong3 : ¬BrInitLaw (fun a b c d e => brInit a c b d e) := brInit_wrong (st "m") (V.list []) (st "f") (refV 1) .none (tell []) b0 (by decide +kernel)
def VisitClassLaw (p : Nat → V → M V) : Prop := ∀ (a : V), (∀ n w s, Usual w s → VisitClassAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem visitClassLaw : VisitClassLaw visitClass := fun _ => ⟨fun _ _ _ _ => visitClass_iff.2 rfl, visitClass_settled _⟩
theorem visitClass_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nsb (p 9 a w s) ≠ look nsb (visitClass 9 a w s)) (u : Usual w s := by usual) : ¬VisitClassLaw p := fun L => law_wrong (fun _ _ _ => visitClass_iff) nsb w s dif ((L a).1 9 w s u)
/-- A base that is known is a text. -/
theorem visitClass_wrong1 : ¬VisitClassLaw (fun n a => other "Class" (V.list [.obj 8]) (V.list [st "B"]) (visitClass n a)) := visitClass_wrong (.obj 5) (tell [okV (V.list [.obj 6]), okS "B", okS "C", okI 3, okI 4, ob 9, okS "C"]) b0 (by decide +kernel)
/-- A base of a module that was not read is a text. -/
theorem visitClass_wrong2 : ¬VisitClassLaw (fun n a => other "Class" (V.list []) (V.list [st "z.K"]) (visitClass n a)) := visitClass_wrong (.obj 5) (tell [okV (V.list [.obj 6]), okS "z.K", okS "C", okI 3, okI 4, ob 9, okS "C"]) b0 (by decide +kernel)
/-- A class that is not in its module is left out. -/
theorem visitClass_wrong3 : ¬VisitClassLaw (fun n a => other "Class" (V.list [st "os.L"]) (V.list []) (visitClass n a)) := visitClass_wrong (.obj 5) (tell [okV (V.list [.obj 6]), okS "os.L", okS "C", okI 3, okI 4, ob 9, okS "C"]) b0 (by decide +kernel)
/-- The class of a module as a text -/
theorem visitClass_wrong4 : ¬VisitClassLaw (fun n a => other "Class" (V.list [.obj 7]) (V.list [st "os.K"]) (visitClass n a)) := visitClass_wrong (.obj 5) (tell [okV (V.list [.obj 6]), okS "os.K", okS "C", okI 3, okI 4, ob 9, okS "C"]) b0 (by decide +kernel)
/-- A class in a class is in the tree too. -/
theorem visitClass_wrong5 : ¬VisitClassLaw (fun n a => andSet (refV 1) (st "C") (.obj 9) (visitClass n a)) := visitClass_wrong (.obj 5) (tell [okV (V.list [.obj 6]), okS "B", okS "C", okI 3, okI 4, ob 9, okS "C"]) b1 (by decide +kernel)
/-- The class stays on the stack. -/
theorem visitClass_wrong6 : ¬VisitClassLaw (fun n a => do let r ← visitClass n a; let _ ← Gw.hold (refV 2) [.obj 9]; return r) := visitClass_wrong (.obj 5) (tell [okV (V.list [.obj 6]), okS "B", okS "C", okI 3, okI 4, ob 9, okS "C"]) b0 (by decide +kernel)
/-- The class leaves the stack after an error too. -/
theorem visitClass_wrong7 : ¬VisitClassLaw (fun n a => tryX (visitClass n a) ["ValueError"] fun e => do let _ ← Gw.hold (refV 2) []; raise e) := visitClass_wrong (.obj 5) (tell [okV (V.list []), okS "C", okI 3, okI 4, ob 9, okS "C", errG "ValueError"]) b0 (by decide +kernel)
/-- What is in the class is not visited. -/
theorem visitClass_wrong8 : ¬VisitClassLaw (fun n a => without "self.generic_visit" (visitClass n a)) := visitClass_wrong (.obj 5) (tell [okV (V.list [.obj 6]), okS "B", okS "C", okI 3, okI 4, ob 9, okS "C"]) b0 (by decide +kernel)
/-- No parent -/
theorem visitClass_wrong9 : ¬VisitClassLaw (fun n a => noKw "Class" (visitClass n a)) := visitClass_wrong (.obj 5) (tell [okV (V.list [.obj 6]), okS "B", okS "C", okI 3, okI 4, ob 9, okS "C"]) b1 (by decide +kernel)
def VisitFunLaw (p : V → O → M V) : Prop := ∀ (a : V) (b : O), ∀ w s, Usual w s → VisitFunAt a b w s (p a b w s)
theorem visitFunLaw : VisitFunLaw visitFun := fun _ _ _ _ _ => visitFun_iff.2 rfl
theorem visitFun_wrong {p : V → O → M V} (a : V) (b : O) (w : World) (s : S) (dif : look nsb (p a b w s) ≠ look nsb (visitFun a b w s)) (u : Usual w s := by usual) : ¬VisitFunLaw p := fun L => law_wrong (fun _ _ _ => visitFun_iff) nsb w s dif (L a b w s u)
/-- is_async is None when it is left out. -/
theorem visitFun_wrong1 : ¬VisitFunLaw (fun a b => visitFun a (some (b.getD .none))) := visitFun_wrong (.obj 5) none (tell [okS "f", okI 3, okI 4, ob 9, okS "f"]) b0 (by decide +kernel)
/-- The end of the function is lost. -/
theorem visitFun_wrong2 : ¬VisitFunLaw (fun a b => noKw "Function" (visitFun a b)) := visitFun_wrong (.obj 5) none (tell [okS "f", okI 3, okI 4, ob 9, okS "f"]) b0 (by decide +kernel)
/-- A function in a function is in the tree too. -/
theorem visitFun_wrong3 : ¬VisitFunLaw (fun a b => andSet (refV 1) (st "f") (.obj 9) (visitFun a b)) := visitFun_wrong (.obj 5) none (tell [okS "f", okI 3, okI 4, ob 9, okS "f"]) b1 (by decide +kernel)
/-- What is in the function is not visited. -/
theorem visitFun_wrong4 : ¬VisitFunLaw (fun a b => without "self.generic_visit" (visitFun a b)) := visitFun_wrong (.obj 5) none (tell [okS "f", okI 3, okI 4, ob 9, okS "f"]) b0 (by decide +kernel)
/-- The parent is the first of the stack. -/
theorem visitFun_wrong5 : ¬VisitFunLaw (fun a b => other "Function" (.obj 4) (.obj 3) (visitFun a b)) := visitFun_wrong (.obj 5) none (tell [okS "f", okI 3, okI 4, ob 9, okS "f"]) (bwS [.obj 3, .obj 4]) (by decide +kernel)
def VisitAsyncLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, Usual w s → VisitAsyncAt a w s (p a w s)
theorem visitAsyncLaw : VisitAsyncLaw visitAsync := fun _ _ _ _ => visitAsync_iff.2 rfl
theorem visitAsync_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsb (p a w s) ≠ look nsb (visitAsync a w s)) (u : Usual w s := by usual) : ¬VisitAsyncLaw p := fun L => law_wrong (fun _ _ _ => visitAsync_iff) nsb w s dif (L a w s u)
/-- As a plain function -/
theorem visitAsync_wrong1 : ¬VisitAsyncLaw (fun a => noKw "self.visit_FunctionDef" (visitAsync a)) := visitAsync_wrong (.obj 5) (tell []) b0 (by decide +kernel)
/-- The answer of visit_FunctionDef -/
theorem visitAsync_wrong2 : ¬VisitAsyncLaw (fun a => call "self.visit_FunctionDef" [a] [(cs "is_async", .bool true)]) := visitAsync_wrong (.obj 5) (tell [ob 6]) b0 (by decide +kernel)
/-- An error is passed over. -/
theorem visitAsync_wrong3 : ¬VisitAsyncLaw (fun a => calm "ValueError" .none (visitAsync a)) := visitAsync_wrong (.obj 5) (tell [errG "ValueError"]) b0 (by decide +kernel)
def VisitImportLaw (p : Nat → V → M V) : Prop := ∀ (a : V), (∀ n w s, Usual w s → VisitImportAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem visitImportLaw : VisitImportLaw visitImport := fun _ => ⟨fun _ _ _ _ => visitImport_iff.2 rfl, visitImport_settled _⟩
theorem visitImport_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nsb (p 9 a w s) ≠ look nsb (visitImport 9 a w s)) (u : Usual w s := by usual) : ¬VisitImportLaw p := fun L => law_wrong (fun _ _ _ => visitImport_iff) nsb w s dif ((L a).1 9 w s u)
/-- An import that is indented is read. -/
theorem visitImport_wrong1 : ¬VisitImportLaw (fun n a => do let r ← visitImport n a; let _ ← method ".names" a []; return r) := visitImport_wrong (.obj 5) (tell [okI 4]) b0 (by decide +kernel)
/-- There is one place only. -/
theorem visitImport_wrong2 : ¬VisitImportLaw (fun n a => cut 4 (visitImport n a)) := visitImport_wrong (.obj 5) (tell [okI 0, okV (V.list [.obj 6]), okS "m", errG "ImportError", okS "m"]) b0 (by decide +kernel)
/-- The ImportError of the second place goes out. -/
theorem visitImport_wrong3 : ¬VisitImportLaw (fun n a => endsIn "ImportError" (visitImport n a)) := visitImport_wrong (.obj 5) (tell [okI 0, okV (V.list [.obj 6]), okS "m", errG "ImportError", okS "m", errG "ImportError"]) b0 (by decide +kernel)
/-- The second place is looked in after a SyntaxError too. -/
theorem visitImport_wrong4 : ¬VisitImportLaw (fun n a => do let r ← visitImport n a; let _ ← call "_readmodule" [st "m", V.list []]; return r) := visitImport_wrong (.obj 5) (tell [okI 0, okV (V.list [.obj 6]), okS "m", errG "SyntaxError"]) b0 (by decide +kernel)
/-- Any error is passed over. -/
theorem visitImport_wrong5 : ¬VisitImportLaw (fun n a => calm "ValueError" .none (visitImport n a)) := visitImport_wrong (.obj 5) (tell [okI 0, okV (V.list [.obj 6]), okS "m", errG "ValueError"]) b0 (by decide +kernel)
/-- The second place is self.path again. -/
theorem visitImport_wrong6 : ¬VisitImportLaw (fun n a => other "_readmodule" (V.list []) (V.list [st "/q"]) (visitImport n a)) := visitImport_wrong (.obj 5) (tell [okI 0, okV (V.list [.obj 6]), okS "m", errG "ImportError", okS "m"]) b0 (by decide +kernel)
def VisitFromLaw (p : Nat → V → M V) : Prop := ∀ (a : V), (∀ n w s, Usual w s → VisitFromAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem visitFromLaw : VisitFromLaw visitFrom := fun _ => ⟨fun _ _ _ _ => visitFrom_iff.2 rfl, visitFrom_settled _⟩
theorem visitFrom_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nsb (p 9 a w s) ≠ look nsb (visitFrom 9 a w s)) (u : Usual w s := by usual) : ¬VisitFromLaw p := fun L => law_wrong (fun _ _ _ => visitFrom_iff) nsb w s dif ((L a).1 9 w s u)
/-- The name of the module it comes from is kept too. -/
theorem visitFrom_wrong1 : ¬VisitFromLaw (fun n a => andSet (refV 1) (st "K") (.obj 7) (visitFrom n a)) := visitFrom_wrong (.obj 5) (tell [okI 0, okI 1, okS "m", okS "m", okV (refV 3), okV (V.list [.obj 6]), okS "K", okS "K", okS "D"]) b0 (by decide +kernel)
/-- A level that is too large is passed over. -/
theorem visitFrom_wrong2 : ¬VisitFromLaw (fun n a => calm "OverflowError" .none (visitFrom n a)) := visitFrom_wrong (.obj 5) (tell [okI 0, okI (2 ^ 64)]) b0 (by decide +kernel)
/-- The dots are lost. -/
theorem visitFrom_wrong3 : ¬VisitFromLaw (fun n a => other "_readmodule" (st ".m") (st "m") (visitFrom n a)) := visitFrom_wrong (.obj 5) (tell [okI 0, okI 1, okS "m", okS "m", okV (refV 3), okV (V.list [.obj 6]), okS "K", okS "K", okS "D"]) b0 (by decide +kernel)
/-- `*` takes the names with _ too. -/
theorem visitFrom_wrong4 : ¬VisitFromLaw (fun n a => andSet (refV 1) (st "_h") (.obj 8) (visitFrom n a)) := visitFrom_wrong (.obj 5) (tell [okI 0, okI 1, okS "m", okS "m", okV (refV 3), okV (V.list [.obj 6]), okS "*", okS "*"]) b0 (by decide +kernel)
/-- `*` takes nothing. -/
theorem visitFrom_wrong5 : ¬VisitFromLaw (fun n a => unsaved "object 1" (visitFrom n a)) := visitFrom_wrong (.obj 5) (tell [okI 0, okI 1, okS "m", okS "m", okV (refV 3), okV (V.list [.obj 6]), okS "*", okS "*"]) b0 (by decide +kernel)
/-- A name that is not there is a KeyError. -/
theorem visitFrom_wrong6 : ¬VisitFromLaw (fun n a => endsIn "KeyError" (visitFrom n a)) := visitFrom_wrong (.obj 5) (tell [okI 0, okI 1, okS "m", okS "m", okV (refV 3), okV (V.list [.obj 6]), okS "z", okS "z"]) b0 (by decide +kernel)
/-- A module that is not found is an error. -/
theorem visitFrom_wrong7 : ¬VisitFromLaw (fun n a => endsIn "ImportError" (visitFrom n a)) := visitFrom_wrong (.obj 5) (tell [okI 0, okI 1, okS "m", okS "m", errG "ImportError"]) b0 (by decide +kernel)
/-- An import that is indented is read. -/
theorem visitFrom_wrong8 : ¬VisitFromLaw (fun n a => do let r ← visitFrom n a; let _ ← method ".level" a []; return r) := visitFrom_wrong (.obj 5) (tell [okI 4]) b0 (by decide +kernel)
def CreateTreeLaw (p : V → V → V → V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : V) (f : V), ∀ w s, Usual w s → CreateTreeAt a b c d e f w s (p a b c d e f w s)
theorem createTreeLaw : CreateTreeLaw createTree := fun _ _ _ _ _ _ _ _ _ => createTree_iff.2 rfl
theorem createTree_wrong {p : V → V → V → V → V → V → M V} (a : V) (b : V) (c : V) (d : V) (e : V) (f : V) (w : World) (s : S) (dif : look nsb (p a b c d e f w s) ≠ look nsb (createTree a b c d e f w s)) (u : Usual w s := by usual) : ¬CreateTreeLaw p := fun L => law_wrong (fun _ _ _ => createTree_iff) nsb w s dif (L a b c d e f w s u)
/-- The tree that was given -/
theorem createTree_wrong1 : ¬CreateTreeLaw (fun a b c d e f => do let _ ← createTree a b c d e f; return e) := createTree_wrong (st "m") (V.list []) (st "f") (st "x = 1") (refV 1) .none (tell [ob 5, ob 6, okN, ob 7]) b0 (by decide +kernel)
/-- A source with an error gives the tree as it is. -/
theorem createTree_wrong2 : ¬CreateTreeLaw (fun a b c d e f => calm "SyntaxError" e (createTree a b c d e f)) := createTree_wrong (st "m") (V.list []) (st "f") (st "x = 1") (refV 1) .none (tell [ob 5, errG "SyntaxError"]) b0 (by decide +kernel)
/-- The path and the file change places. -/
theorem createTree_wrong3 : ¬CreateTreeLaw (fun a b c d e f => createTree a c b d e f) := createTree_wrong (st "m") (V.list []) (st "f") (st "x = 1") (refV 1) .none (tell [ob 5]) b0 (by decide +kernel)
/-- The source itself is visited. -/
theorem createTree_wrong4 : ¬CreateTreeLaw (fun a b c d e f => other "visit" (.obj 6) d (createTree a b c d e f)) := createTree_wrong (st "m") (V.list []) (st "f") (st "x = 1") (refV 1) .none (tell [ob 5, ob 6]) b0 (by decide +kernel)
def MainBLaw (p : Nat → M V) : Prop := (∀ n w s, Usual w s → MainBAt n  w s (p n  w s)) ∧ Settled fun n => p n 
theorem mainBLaw : MainBLaw mainB := ⟨fun _ _ _ _ => mainB_iff.2 rfl, mainB_settled⟩
theorem mainB_wrong {p : Nat → M V}  (w : World) (s : S) (dif : look nsb (p 9  w s) ≠ look nsb (mainB 9  w s)) (u : Usual w s := by usual) : ¬MainBLaw p := fun L => law_wrong (fun _ _ _ => mainB_iff) nsb w s dif (L.1 9 w s u)
/-- The name keeps its .py. -/
theorem mainB_wrong1 : ¬MainBLaw (fun n => other "readmodule_ex" (st "m") (st "m.py") (mainB n)) := mainB_wrong (tell [okN, yes_, okS "d", okS "m.py", okV (dictV [(st "C", .obj 5)]), okV (V.list [.obj 5]), no_, no_, okN, yes_, okV (dictV []), okV (V.list [.obj 6]), okI 0, okN, yes_, okI 0, okS "C", okV (V.list []), okI 3]) b0 (by decide +kernel)
/-- The directory is not given on. -/
theorem mainB_wrong2 : ¬MainBLaw (fun n => withArgs "readmodule_ex" (fun l => l.take 1) (mainB n)) := mainB_wrong (tell [okN, yes_, okS "d", okS "m.py", okV (dictV [(st "C", .obj 5)]), okV (V.list [.obj 5]), no_, no_, okN, yes_, okV (dictV []), okV (V.list [.obj 6]), okI 0, okN, yes_, okI 0, okS "C", okV (V.list []), okI 3]) b0 (by decide +kernel)
/-- The last comes first. -/
theorem mainB_wrong3 : ¬MainBLaw (fun n => noKw "sorted" (mainB n)) := mainB_wrong (tell [okN, yes_, okS "d", okS "m.py", okV (dictV [(st "C", .obj 5)]), okV (V.list [.obj 5]), no_, no_, okN, yes_, okV (dictV []), okV (V.list [.obj 6]), okI 0, okN, yes_, okI 0, okS "C", okV (V.list []), okI 3]) b0 (by decide +kernel)
/-- Four blanks for each step -/
theorem mainB_wrong4 : ¬MainBLaw (fun n => other "setattr" (.int 2) (.int 4) (mainB n)) := mainB_wrong (tell [okN, yes_, okS "d", okS "m.py", okV (dictV [(st "C", .obj 5)]), okV (V.list [.obj 5]), no_, no_, okN, yes_, okV (dictV []), okV (V.list [.obj 6]), okI 0, okN, yes_, okI 0, okS "C", okV (V.list []), okI 3]) b0 (by decide +kernel)
/-- Nothing but the class at the top -/
theorem mainB_wrong5 : ¬MainBLaw (fun n => cut 20 (mainB n)) := mainB_wrong (tell [okN, yes_, okS "d", okS "m.py", okV (dictV [(st "C", .obj 5)]), okV (V.list [.obj 5]), no_, no_, okN, yes_, okV (dictV []), okV (V.list [.obj 6]), okI 0, okN, yes_, okI 0, okS "C", okV (V.list []), okI 3]) b0 (by decide +kernel)
/-- The bases are not printed. -/
theorem mainB_wrong6 : ¬MainBLaw (fun n => other "print" (st "class C [] 3") (st "class C 3") (mainB n)) := mainB_wrong (tell [okN, yes_, okS "d", okS "m.py", okV (dictV [(st "C", .obj 5)]), okV (V.list [.obj 5]), no_, no_, okN, yes_, okV (dictV []), okV (V.list [.obj 6]), okI 0, okN, yes_, okI 0, okS "C", okV (V.list []), okI 3]) b0 (by decide +kernel)
/-- An indent that is too large ends the listing. -/
theorem mainB_wrong7 : ¬MainBLaw (fun n => calm "OverflowError" .none (mainB n)) := mainB_wrong (tell [okN, yes_, okS "d", okS "m.py", okV (dictV [(st "C", .obj 5)]), okV (V.list [.obj 5]), no_, yes_, no_, yes_, okI (2 ^ 64)]) b0 (by decide +kernel)
/-- A list among the children is passed over. -/
theorem mainB_wrong8 : ¬MainBLaw (fun n => calm "AttributeError" .none (mainB n)) := mainB_wrong (tell [okN, yes_, okS "d", okS "m.py", okV (dictV [(st "C", .obj 5)]), okV (V.list [.obj 5]), no_, yes_, yes_, okV (dictV []), okV (V.list [V.list []]), okI 0]) b0 (by decide +kernel)
/-- Without an argument there is nothing to do. -/
theorem mainB_wrong9 : ¬MainBLaw (fun n => do let v ← sysA "argv"; if v = V.list [st "pyclbr"] then return .none else mainB n) := mainB_wrong (tell []) { b0 with attrs := fun k => if k = cs "sys.argv" then some (V.list [st "pyclbr"]) else b0.attrs k } (by decide +kernel)
def LinenoKeyLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, Usual w s → LinenoKeyAt a w s (p a w s)
theorem linenoKeyLaw : LinenoKeyLaw linenoKey := fun _ _ _ _ => linenoKey_iff.2 rfl
theorem linenoKey_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsb (p a w s) ≠ look nsb (linenoKey a w s)) (u : Usual w s := by usual) : ¬LinenoKeyLaw p := fun L => law_wrong (fun _ _ _ => linenoKey_iff) nsb w s dif (L a w s u)
/-- None for an object without a line -/
theorem linenoKey_wrong1 : ¬LinenoKeyLaw (fun a => call "getattr" [a, st "lineno", .none]) := linenoKey_wrong (.obj 5) (tell []) b0 (by decide +kernel)
/-- The end of the object -/
theorem linenoKey_wrong2 : ¬LinenoKeyLaw (fun a => call "getattr" [a, st "end_lineno", .int 0]) := linenoKey_wrong (.obj 5) (tell []) b0 (by decide +kernel)
/-- An object without a line is an error. -/
theorem linenoKey_wrong3 : ¬LinenoKeyLaw (fun a => call "getattr" [a, st "lineno"]) := linenoKey_wrong (.obj 5) (tell []) b0 (by decide +kernel)
/-- The constructors, _nest_function and _nest_class -/
def ObjHere : Prop := ObjInitLaw objInit ∧ FunInitLaw funInit ∧ ClsInitLaw clsInit ∧ NestFunLaw nestFun ∧ NestClsLaw nestCls
theorem objHere : ObjHere := ⟨objInitLaw, funInitLaw, clsInitLaw, nestFunLaw, nestClsLaw⟩
/-- readmodule, readmodule_ex and _readmodule -/
def ReadHere : Prop := ReadModLaw readMod ∧ ReadModExLaw readModEx ∧ ReadItLaw readIt
theorem readHere : ReadHere := ⟨readModLaw, readModExLaw, readItLaw⟩
/-- _ModuleBrowser and _create_tree -/
def WalkHere : Prop := BrInitLaw brInit ∧ VisitClassLaw visitClass ∧ VisitFunLaw visitFun ∧ VisitAsyncLaw visitAsync ∧ VisitImportLaw visitImport ∧ VisitFromLaw visitFrom ∧ CreateTreeLaw createTree
theorem walkHere : WalkHere := ⟨brInitLaw, visitClassLaw, visitFunLaw, visitAsyncLaw, visitImportLaw, visitFromLaw, createTreeLaw⟩
/-- _main and its lambda -/
def MainHere : Prop := MainBLaw mainB ∧ LinenoKeyLaw linenoKey
theorem mainHere : MainHere := ⟨mainBLaw, linenoKeyLaw⟩
/-! ### A base that is lost -/
/-- visit_ClassDef gives Class one base for each base of the class statement, as Doc/library/pyclbr.rst:156-162 says of Class.super: a class that is not found is there as a text. -/
def BaseKept : Prop := ∀ (n : Nat) (node : V) (w : World) (s : S), Usual w s → s.log = [] → ∀ bs, (method ".bases" node [] [] w s).1 = .ok (V.list bs) → ∀ c ∈ (visitClass n node w s).2.log, c.fn = cs "Class" → ∀ l, c.args[2]? = some (V.list l) → l.length = bs.length
def lostW : World := tell [okV (V.list [.obj 6]), okS "z.K", okS "C", okI 3, okI 4, ob 9, okS "C"]
/-- `class C(z.K)` has no base when z is not in _modules (:205-211). -/
theorem baseKept_refuted : ¬BaseKept := fun h => absurd (h 9 (.obj 5) lostW b0 (by usual) rfl [.obj 6] rfl { fn := cs "Class", args := [st "m", st "C", V.list [], st "m.py", .int 3], kw := [(cs "parent", .none), (cs "end_lineno", .int 4)] } (by decide +kernel) rfl [] rfl) (by decide)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw
