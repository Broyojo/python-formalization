import PyLean.TextLibs.Mf.Find

/-! Lib/modulefinder.py: import_module, load_package and ensure_fromlist, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `if fp: fp.close()` -/
def closing (fp : V) : M V := do if (← truthM fp) = true then do let _ ← meth fp "close"; return .none else return .none
def Closing (fp : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := Truth fp w s y fun b s => (b = true → Meth fp "close" [] w s y fun _ s => K s) ∧ (¬b = true → K s)
theorem closing_iff {fp w s} {y : R V} {K} {k : V → S → R V} (h : ∀ v s, K s ↔ y = k v s) : Closing fp w s y K ↔ y = Then (closing fp w s) k := by
  unfold Closing closing; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact truth_iff fun _ _ => if_iff (meth_iff fun _ _ => h _ _) (h _ _)
/-- isObj v says that v is an object known by identity: its type name is not in the frame. `setattr(o, n, v)` with a name that is a value -/
def putNamed (o n v : V) : M V := textOr n (fun t => call "setattr" [o, .str t, v]) (if ¬isObj n = true then raise (typeX (cs "attribute name must be string, not '" ++ (kindName n ++ cs "'"))) else raise badShape)
def PutNamed {β : Type} (o n v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := TextOr n (fun t => On (w.ask "setattr" [o, .str t, v] s) y fun _ s => K s)
  ((¬isObj n = true → y = (.error (typeX (cs "attribute name must be string, not '" ++ (kindName n ++ cs "'"))), s)) ∧ (¬¬isObj n = true → y = (.error badShape, s)))
theorem putNamed_iff {β : Type} {o n v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : PutNamed o n v w s y K ↔ y = Then (putNamed o n v w s) k := by
  unfold PutNamed putNamed; exact textOr_then (fun _ => on_iff h) (by rw [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl)

/-! ### import_module (:302-332) -/
/-- `fp, pathname, stuff = self.find_module(partname, parent and parent.__path__, parent)` -/
def findPart (o part parent : V) : M (V × V × V) := do
  let f ← readP o "find_module"
  let p ← (do if (← truthM parent) = true then readP parent "__path__" else return parent : M V)
  unpack3 (← callV f [part, p, parent])
def FindPart {β : Type} (o part parent : V) (w : World) (s : S) (y : R β) (K : V × V × V → S → Prop) : Prop := ReadP o "find_module" w s y fun f s =>
  let Go : V → S → Prop := fun p s => Called f [part, p, parent] [] w s y fun v s => Unpack3 v w s y fun a b c s => K (a, b, c) s
  Truth parent w s y fun b s => (b = true → ReadP parent "__path__" w s y Go) ∧ (¬b = true → Go parent s)
theorem findPart_iff {β : Type} {o n p w s} {y : R β} {K} {k : V × V × V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FindPart o n p w s y K ↔ y = Then (findPart o n p w s) k := by
  unfold FindPart findPart; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => called_iff fun _ _ => unpack3_iff fun _ _ _ _ => h _ _) (called_iff fun _ _ => unpack3_iff fun _ _ _ _ => h _ _)
/-- a is self, partname, fqname and parent. -/
def importModule (a : V × V × V × V) : M V := do
  let o := a.1; let fq := a.2.2.1; let par := a.2.2.2
  tell o "msgin" 3 "import_module" [a.2.1, fq, par]
  match ← tryE (do itemGet (← readP o "modules") fq) ["KeyError"] with
  | .inr m => tell o "msgout" 3 "import_module ->" [m]; return m
  | .inl _ =>
    let none_ : M V := do tell o "msgout" 3 "import_module -> None" []; return .none
    let last : V → M V := fun m => do tell o "msgout" 3 "import_module ->" [m]; return m
    let load : M V := do
      match ← tryE (findPart o a.2.1 par) ["ImportError"] with
      | .inl _ => last .none
      | .inr (fp, path, stuff) =>
        let m ← finalM (meth o "load_module" [fq, fp, path, stuff]) (closing fp)
        if (← truthM par) = true then do let _ ← putNamed par a.2.1 m; last m else last m
    if (← inM fq (← readP o "badmodules")) = true then none_
    else if (← truthM par) = true then do if (← readP par "__path__") = .none then none_ else load
    else load
def ImportModuleAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop :=
  let o := a.1; let fq := a.2.2.1; let par := a.2.2.2
  let None_ : S → Prop := fun s => Tell o "msgout" 3 "import_module -> None" [] w s y fun s => y = (.ok .none, s)
  let Last : V → S → Prop := fun m s => Tell o "msgout" 3 "import_module ->" [m] w s y fun s => y = (.ok m, s)
  let Load : S → Prop := fun s => Attempt (fun r : R (V × V × V) => FindPart o a.2.1 par w s r fun v s => r = (.ok v, s)) ["ImportError"] y (fun _ s => Last .none s) fun v s =>
    ∀ z : R V, Final (fun r => Meth o "load_module" [fq, v.1, v.2.1, v.2.2] w s r fun m s => r = (.ok m, s)) z (fun s K => Closing v.1 w s z K) → On z y fun m s =>
      Truth par w s y fun b s => (b = true → PutNamed par a.2.1 m w s y (Last m)) ∧ (¬b = true → Last m s)
  Tell o "msgin" 3 "import_module" [a.2.1, fq, par] w s y fun s =>
    Attempt (fun r : R V => ReadP o "modules" w s r fun d s => ItemGet d fq w s r fun m s => r = (.ok m, s)) ["KeyError"] y (fun _ s =>
      ReadP o "badmodules" w s y fun d s => InAt fq d w s y fun b s => (b = true → None_ s) ∧ (¬b = true → Truth par w s y fun b s =>
        (b = true → ReadP par "__path__" w s y fun p s => (p = .none → None_ s) ∧ (¬p = .none → Load s)) ∧ (¬b = true → Load s))) Last
theorem importModule_iff {a w s y} : ImportModuleAt a w s y ↔ y = importModule a w s := by
  unfold ImportModuleAt importModule; simp only [bind_run, ite_run, tryE_run]
  have last : ∀ m s, (Tell a.1 "msgout" 3 "import_module ->" [m] w s y fun s => y = (.ok m, s)) ↔ y = Then (tell a.1 "msgout" 3 "import_module ->" [m] w s) fun _ s => (.ok m, s) := fun _ _ => tell_iff fun _ => Iff.rfl
  have load : ∀ s, (Attempt (fun r : R (V × V × V) => FindPart a.1 a.2.1 a.2.2.2 w s r fun v s => r = (.ok v, s)) ["ImportError"] y (fun _ s => Tell a.1 "msgout" 3 "import_module ->" [.none] w s y fun s => y = (.ok .none, s)) fun v s =>
    ∀ z : R V, Final (fun r => Meth a.1 "load_module" [a.2.2.1, v.1, v.2.1, v.2.2] w s r fun m s => r = (.ok m, s)) z (fun s K => Closing v.1 w s z K) → On z y fun m s =>
      Truth a.2.2.2 w s y fun b s => (b = true → PutNamed a.2.2.2 a.2.1 m w s y fun s => Tell a.1 "msgout" 3 "import_module ->" [m] w s y fun s => y = (.ok m, s)) ∧ (¬b = true → Tell a.1 "msgout" 3 "import_module ->" [m] w s y fun s => y = (.ok m, s))) ↔
      y = Else (findPart a.1 a.2.1 a.2.2.2 w s) ["ImportError"] (fun _ s => Then (tell a.1 "msgout" 3 "import_module ->" [.none] w s) fun _ s => (.ok .none, s)) fun v s =>
        Then (finalM (meth a.1 "load_module" [a.2.2.1, v.1, v.2.1, v.2.2]) (closing v.1) w s) fun m s => Then (truthM a.2.2.2 w s) fun b s =>
          if b = true then Then (putNamed a.2.2.2 a.2.1 m w s) fun _ s => Then (tell a.1 "msgout" 3 "import_module ->" [m] w s) fun _ s => (.ok m, s) else Then (tell a.1 "msgout" 3 "import_module ->" [m] w s) fun _ s => (.ok m, s) := fun s =>
    attempt_iff (fun _ => (findPart_iff fun _ _ => Iff.rfl).trans (by rw [then_pure])) (fun _ _ => last _ _) fun v s => by
      rw [one_iff fun z => final_iff (fun _ => meth_last) fun _ _ => closing_iff fun _ _ => Iff.rfl]
      exact on_iff fun _ _ => truth_iff fun _ _ => if_iff (putNamed_iff fun _ _ => last _ _) (last _ _)
  refine tell_iff fun _ => attempt_iff (fun _ => readP_iff fun _ _ => (itemGet_iff fun _ _ => Iff.rfl).trans (by rw [then_pure])) (fun _ _ => ?_) fun _ _ => last _ _
  exact readP_iff fun _ _ => in_iff fun _ _ => if_iff (tell_iff fun _ => Iff.rfl) (truth_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff (tell_iff fun _ => Iff.rfl) (load _)) (load _))

/-! ### load_package (:455-479) -/
def spaceV : V := cls "importlib.machinery.NamespacePath"
/-- a is self, fqname and pathname. -/
def loadPackage (a : V × V × V) : M V := do
  let o := a.1; let path := a.2.2
  tell o "msgin" 2 "load_package" [a.2.1, path]
  let n ← meth (cls "replacePackageMap") "get" [a.2.1]
  let go : V → M V := fun fq => do
    let m ← meth o "add_module" [fq]
    if (← isA "isinstance" [path, spaceV]) = true then do let _ ← setV m "__path__" path; return m
    else do
      let _ ← setV m "__file__" path
      let _ ← setV m "__path__" (← newM 0 (V.list [path]))
      let p ← readP m "__path__"; let g ← readP (cls "packagePathMap") "get"; let e ← newM 0 (V.list [])
      let v ← plusM "+" p (← callV g [fq, e])
      let _ ← setV m "__path__" v
      let f ← readP o "find_module"; let p ← readP m "__path__"
      let (fp, buf, stuff) ← unpack3 (← callV f [st "__init__", p])
      finalM (do let _ ← meth o "load_module" [fq, fp, buf, stuff]; tell o "msgout" 2 "load_package ->" [m]; return m) (closing fp)
  if (← truthM n) = true then go n else go a.2.1
def LoadPackageAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop :=
  let o := a.1; let path := a.2.2
  let Go : V → S → Prop := fun fq s => Meth o "add_module" [fq] w s y fun m s => IsA "isinstance" [path, .meth (cs "importlib.machinery.NamespacePath")] w s y fun b s =>
    (b = true → Put m "__path__" path w s y fun s => y = (.ok m, s)) ∧
    (¬b = true → Put m "__file__" path w s y fun s => Put m "__path__" (newV s 0 (V.list [path])) w s y fun s => ReadP m "__path__" w s y fun p s => ReadP (.meth (cs "packagePathMap")) "get" w s y fun g s =>
      Called g [fq, newV s 0 (V.list [])] [] w s y fun e s => PlusAt "+" p e w s y fun v s => Put m "__path__" v w s y fun s => ReadP o "find_module" w s y fun f s => ReadP m "__path__" w s y fun p s =>
        Called f [.str (cs "__init__"), p] [] w s y fun v s => Unpack3 v w s y fun fp buf stuff s =>
          Final (fun r => Meth o "load_module" [fq, fp, buf, stuff] w s r fun _ s => Tell o "msgout" 2 "load_package ->" [m] w s r fun s => r = (.ok m, s)) y fun s K => Closing fp w s y K)
  Tell o "msgin" 2 "load_package" [a.2.1, path] w s y fun s => Meth (.meth (cs "replacePackageMap")) "get" [a.2.1] w s y fun n s => Truth n w s y fun b s => (b = true → Go n s) ∧ (¬b = true → Go a.2.1 s)
theorem loadPackage_iff {a w s y} : LoadPackageAt a w s y ↔ y = loadPackage a w s := by
  unfold LoadPackageAt loadPackage spaceV cls; simp only [bind_run, ite_run, newM_run, then_ok]
  refine tell_iff fun _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff ?_ ?_ <;>
    exact meth_iff fun _ _ => isA_iff fun _ _ => if_iff (put_iff fun _ _ => Iff.rfl) (put_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => plusAt_iff fun _ _ => put_iff fun _ _ =>
      readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => unpack3_iff fun _ _ _ _ => final_iff (fun _ => by simp only [bind_run]; exact meth_iff fun _ _ => tell_iff fun _ => Iff.rfl) fun _ _ => closing_iff fun _ _ => Iff.rfl)

/-- `m == t` for a text t: an object is asked, and a list, a tuple, bytes and a float are never one. -/
def isName (m : V) (t : T) : M Bool := if isObj m = true ∨ plain m = true then do truthM (← eqM m (.str t)) else return false
def IsName {β : Type} (m : V) (t : T) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj m = true ∨ plain m = true → Compared m (.str t) w s y fun e s => Truth e w s y K) ∧ (¬(isObj m = true ∨ plain m = true) → K false s)
theorem isName_iff {β : Type} {m t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : IsName m t w s y K ↔ y = Then (isName m t w s) k := by
  unfold IsName isName; simp only [ite_run, then_ite, bind_run, then_then, pure_run, then_ok]; exact if_iff (compared_iff fun _ _ => truth_iff h) (h _ _)

/-- The names of the attributes that every object has, and those of None, of an int and a bool, and of a text beside them, as dir() lists them in CPython 3.15.2 -/
def objNames : List String := ["__class__", "__delattr__", "__dir__", "__doc__", "__eq__", "__format__", "__ge__", "__getattribute__", "__getstate__", "__gt__", "__hash__", "__init__", "__init_subclass__", "__le__", "__lt__", "__ne__", "__new__", "__reduce__", "__reduce_ex__", "__repr__", "__setattr__", "__sizeof__", "__str__", "__subclasshook__"]
def intNames : List String := ["__abs__", "__add__", "__and__", "__bool__", "__ceil__", "__divmod__", "__float__", "__floor__", "__floordiv__", "__getnewargs__", "__index__", "__int__", "__invert__", "__lshift__", "__mod__", "__mul__", "__neg__", "__or__", "__pos__", "__pow__", "__radd__", "__rand__", "__rdivmod__", "__rfloordiv__", "__rlshift__", "__rmod__", "__rmul__", "__ror__", "__round__", "__rpow__", "__rrshift__", "__rshift__", "__rsub__", "__rtruediv__", "__rxor__", "__sub__", "__truediv__", "__trunc__", "__xor__", "as_integer_ratio", "bit_count", "bit_length", "conjugate", "denominator", "from_bytes", "imag", "is_integer", "numerator", "real", "to_bytes"]
def strNames : List String := ["__add__", "__contains__", "__getitem__", "__getnewargs__", "__iter__", "__len__", "__mod__", "__mul__", "__rmod__", "__rmul__", "capitalize", "casefold", "center", "count", "encode", "endswith", "expandtabs", "find", "format", "format_map", "index", "isalnum", "isalpha", "isascii", "isdecimal", "isdigit", "isidentifier", "islower", "isnumeric", "isprintable", "isspace", "istitle", "isupper", "join", "ljust", "lower", "lstrip", "maketrans", "partition", "removeprefix", "removesuffix", "replace", "rfind", "rindex", "rjust", "rpartition", "rsplit", "rstrip", "split", "splitlines", "startswith", "strip", "swapcase", "title", "translate", "upper", "zfill"]
def namesOf (o : V) : List T := (objNames ++ (match o with | .none => ["__bool__"] | .str _ => strNames | _ => intNames)).map cs
/-- `hasattr(o, t)` for a text t: None, a bool, an int and a text have the attributes of their types; another object is asked. -/
def hasA (o : V) (t : T) : M Bool := if plain o = true then return decide (t ∈ namesOf o) else hasT o t
def HasA {β : Type} (o : V) (t : T) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (plain o = true → (t ∈ namesOf o → K true s) ∧ (t ∉ namesOf o → K false s)) ∧
  (¬plain o = true → Or (w.ask "getattr" [o, .str t] s) ["AttributeError"] y (fun _ s => K false s) fun _ s => K true s)
theorem hasA_iff {β : Type} {o t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : HasA o t w s y K ↔ y = Then (hasA o t w s) k := by
  unfold HasA hasA; rw [ite_run, then_ite]; refine if_iff2 (fun _ => ?_) fun n => ?_
  · rw [pure_run, then_ok]; by_cases m : t ∈ namesOf o <;> simp [m, h]
  · exact Iff.trans ⟨fun g => ⟨fun p => absurd p n, fun _ => g⟩, fun g => g.2 n⟩ (hasT_iff h)

/-! ### ensure_fromlist (:260-272) -/
/-- One name of the list; a name that is an object is outside of the law. -/
def ensureOne (o m r sub : V) : M Unit := do
  if (← isName sub (cs "*")) = true then do
    if (← truthM r) = true then return ()
    else do
      let l ← meth o "find_all_submodules" [m]
      if (← truthM l) = true then do let _ ← meth o "ensure_fromlist" [m, l, .int 1]; return () else return ()
  else match sub with
    | .str t =>
      if (← hasA m t) = true then return ()
      else do
        let n := (← strA (← readP m "__name__")) ++ (46 :: t)
        if (← truthM (← meth o "import_module" [sub, .str n, m])) = true then return () else raise (importX n)
    | v => if ¬isObj v = true then raise (typeX (cs "attribute name must be string, not '" ++ (kindName v ++ cs "'"))) else raise badShape
def EnsureOne (o m r : V) (w : World) (y : R V) (sub : V) (s : S) (K : S → Prop) : Prop := IsName sub (cs "*") w s y fun b s =>
  (b = true → Truth r w s y fun b s => (b = true → K s) ∧ (¬b = true → Meth o "find_all_submodules" [m] w s y fun l s => Truth l w s y fun b s => (b = true → Meth o "ensure_fromlist" [m, l, .int 1] w s y fun _ s => K s) ∧ (¬b = true → K s))) ∧
  (¬b = true → TextOr sub (fun t => HasA m t w s y fun b s => (b = true → K s) ∧ (¬b = true → ReadP m "__name__" w s y fun v s => StrA v w s y fun p s => Meth o "import_module" [.str t, .str (p ++ (cs "." ++ t)), m] w s y fun q s => Truth q w s y fun b s =>
      (b = true → K s) ∧ (¬b = true → y = (.error (builtinX "ImportError" [] (cs "No module named " ++ (p ++ (cs "." ++ t)))), s))))
    ((¬isObj sub = true → y = (.error (typeX (cs "attribute name must be string, not '" ++ (kindName sub ++ cs "'"))), s)) ∧ (¬¬isObj sub = true → y = (.error badShape, s))))
theorem ensureOne_iff {o m r w} {y : R V} (sub s K) (k : Unit → S → R V) (h : ∀ s, K s ↔ y = k () s) : EnsureOne o m r w y sub s K ↔ y = Then (ensureOne o m r sub w s) k := by
  unfold EnsureOne ensureOne; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  refine isName_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff (h _) (meth_iff fun _ _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => h _) (h _))) ?_
  cases sub with
  | str t =>
    refine Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => absurd rfl (q t)⟩⟩ ?_
    simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
    exact hasA_iff fun _ _ => if_iff (h _) (readP_iff fun _ _ => strA_iff fun _ _ => meth_iff fun _ _ => truth_iff fun _ _ => if_iff (h _) Iff.rfl)
  | _ =>
    refine Iff.trans ⟨fun g => g.2 (fun _ q => by cases q), fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ ?_
    simp only [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl
/-- a is self, m, fromlist and recursive. -/
def ensureFromlist (a : V × V × V × Option V) : M V := do let r := dflt a.2.2.2 (.int 0); tell a.1 "msg" 4 "ensure_fromlist" [a.2.1, a.2.2.1, r]; let l ← iterM a.2.2.1; Ut.eachM (ensureOne a.1 a.2.1 r) l; return .none
def EnsureFromlistAt (a : V × V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ r, Arg a.2.2.2 (.int 0) r → Tell a.1 "msg" 4 "ensure_fromlist" [a.2.1, a.2.2.1, r] w s y fun s => Iter a.2.2.1 w s y fun l s => Ut.Each (EnsureOne a.1 a.2.1 r w y) l s fun s => y = (.ok .none, s)
theorem ensureFromlist_iff {a w s y} : EnsureFromlistAt a w s y ↔ y = ensureFromlist a w s := by
  unfold EnsureFromlistAt ensureFromlist; rw [arg_all]; simp only [bind_run]; exact tell_iff fun _ => iter_iff fun _ _ => Ut.each_iff (fun v s K k h => ensureOne_iff v s K k h) fun _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
