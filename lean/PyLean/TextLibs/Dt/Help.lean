import PyLean.TextLibs.Dt.Text
import PyLean.UnicodeObj.Repr

/-! Lib/doctest.py: the helpers that call others (:114-127, :215-288, :375-445, :1709-1715), and their laws. The frame is that of Pdb/Out.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def me : V := .meth (cs "self")
def limitX : X := builtinX "ValueError" [] (cs limitMsg)
def numT (i : Int) : M T := if Long i then raise limitX else pure (Bd.num i)
/-- `'%s' % v` and `f'{v}'`: what is no text, int, bool or None is asked by a call. -/
def shown (v : V) : M T := match v with
  | .str t => pure t
  | .int i => numT i
  | .bool b => pure (boolText b)
  | .none => pure (cs "None")
  | v => do text (← call "format" [v])
/-- `'%r' % v`, for no tuple -/
def reprM (v : V) : M T := match v with
  | .str t => pure (UnicodeObj.unicodeRepr t)
  | .int i => numT i
  | .bool b => pure (boolText b)
  | .none => pure (cs "None")
  | v => do text (← call "repr" [v])
def IsNumT {β : Type} (i : Int) (s : S) (y : R β) (K : T → Prop) : Prop := (Long i → y = (.error limitX, s)) ∧ (¬Long i → K (Bd.num i))
/-- K holds of the text of v and of the state behind the call that gives it, if there is one. -/
def Shown {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := match v with
  | .str t => K t s
  | .int i => IsNumT i s y fun t => K t s
  | .bool true => K (cs "True") s
  | .bool false => K (cs "False") s
  | .none => K (cs "None") s
  | v => On (w.ask "format" [v] s) y fun r s => IsText r s y fun t => K t s
def Repr {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := match v with
  | .str t => K (UnicodeObj.unicodeRepr t) s
  | .int i => IsNumT i s y fun t => K t s
  | .bool true => K (cs "True") s
  | .bool false => K (cs "False") s
  | .none => K (cs "None") s
  | v => On (w.ask "repr" [v] s) y fun r s => IsText r s y fun t => K t s
theorem isNumT_iff {β : Type} {i s w} {y : R β} {K : T → Prop} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : IsNumT i s y K ↔ y = Then (numT i w s) k := by
  unfold IsNumT numT; rw [ite_run, then_ite]; exact if_iff Iff.rfl (h _)
theorem shown_iff {β : Type} {v w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : Shown v w s y K ↔ y = Then (shown v w s) k := by
  have o : ∀ v, (On (w.ask "format" [v] s) y fun r s => IsText r s y fun t => K t s) ↔ y = Then ((do text (← call "format" [v])) w s) k := fun v => by
    rw [bind_run, ask_run, then_then]; exact on_iff fun _ _ => isText_iff fun _ => h _ _
  cases v with
  | none => exact h _ _
  | bool b => cases b <;> exact h _ _
  | int i => show IsNumT i s y (fun t => K t s) ↔ y = Then (numT i w s) k; exact isNumT_iff (K := fun t => K t s) fun t => h t s
  | str t => exact h _ _
  | obj n => exact o _
  | meth n => exact o _
  | nil => exact o _
  | cons a b => exact o _
  | dict l => exact o _
theorem repr_iff {β : Type} {v w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : Repr v w s y K ↔ y = Then (reprM v w s) k := by
  have o : ∀ v, (On (w.ask "repr" [v] s) y fun r s => IsText r s y fun t => K t s) ↔ y = Then ((do text (← call "repr" [v])) w s) k := fun v => by
    rw [bind_run, ask_run, then_then]; exact on_iff fun _ _ => isText_iff fun _ => h _ _
  cases v with
  | none => exact h _ _
  | bool b => cases b <;> exact h _ _
  | int i => show IsNumT i s y (fun t => K t s) ↔ y = Then (numT i w s) k; exact isNumT_iff (K := fun t => K t s) fun t => h t s
  | str t => exact h _ _
  | obj n => exact o _
  | meth n => exact o _
  | nil => exact o _
  | cons a b => exact o _
  | dict l => exact o _

/-! ### An attribute of a module, and `%` with a value that may be a tuple -/
/-- The error for an attribute that the module m does not have -/
def modX (m a : String) : X := builtinX "AttributeError" [] (cs "module '" ++ (cs m ++ (cs "' has no attribute '" ++ (cs a ++ cs "'"))))
/-- `m.a` for a module m that the source imports: the state has it under the name m.a. -/
def modA (m a : String) : M V := fun _ s => match s.attrs (cs (m ++ "." ++ a)) with | some v => (.ok v, s) | none => (.error (modX m a), s)
def OfMod {β : Type} (s : S) (m a : String) (y : R β) (K : V → Prop) : Prop := (s.attrs (cs (m ++ "." ++ a)) = none → y = (.error (modX m a), s)) ∧ ∀ v, s.attrs (cs (m ++ "." ++ a)) = some v → K v
theorem ofMod_iff {β : Type} {s : S} {m a} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : OfMod s m a y K ↔ y = Then (modA m a w s) k := by
  unfold OfMod modA
  cases hs : s.attrs (cs (m ++ "." ++ a)) with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some v => exact ⟨fun l => (h v).1 (l.2 v rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact (h v).2 l⟩⟩
/-- A tuple where the difference to a list is seen: the name of its type and its members -/
def tupleV (l : List V) : V := .cons (.meth (cs "tuple")) (V.list l)
def tupleOf (v : V) : Option (List V) := match v with | .cons (.meth n) r => if n = cs "tuple" then r.members else none | _ => none
def fewX : X := builtinX "TypeError" [] (cs "not enough arguments for format string (got 0)")
def manyX (n : Nat) : X := builtinX "TypeError" [] (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num n ++ cs ")"))
/-- `'...%r...' % v` and `'...%s...' % v`: the text for the one place; f is repr or str. A tuple is taken apart. -/
def pctOne (f : V → M T) (v : V) : M T := match tupleOf v with
  | none => f v
  | some [] => raise fewX
  | some [x] => f x
  | some (x :: y :: l) => do let _ ← f x; raise (manyX (l.length + 2))
def PctOne {β : Type} (F : V → (T → S → Prop) → Prop) (v : V) (s : S) (y : R β) (K : T → S → Prop) : Prop :=
  ((∀ l, v ≠ tupleV l) → F v K) ∧ (v = tupleV [] → y = (.error fewX, s)) ∧ (∀ x, v = tupleV [x] → F x K) ∧
  (∀ x l, v = tupleV (x :: l) → l ≠ [] → F x fun _ s => y = (.error (manyX (l.length + 1)), s))
theorem tupleOf_iff {v : V} {l : List V} : tupleOf v = some l ↔ v = tupleV l := by
  constructor
  · intro h; unfold tupleOf at h; split at h
    · split at h
      · rename_i e; rw [e, members_some h]; rfl
      · cases h
    · cases h
  · rintro rfl; unfold tupleOf tupleV; simp only [if_true]; exact members_list l
theorem pctOne_iff {β : Type} {f : V → M T} {F : V → (T → S → Prop) → Prop} {v w s} {y : R β} (hF : ∀ v (K : T → S → Prop) (k : T → S → R β), (∀ t s, K t s ↔ y = k t s) → (F v K ↔ y = Then (f v w s) k))
    {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : PctOne F v s y K ↔ y = Then (pctOne f v w s) k := by
  have inj : ∀ {a b : List V}, tupleV a = tupleV b → a = b := fun q => Option.some.inj ((tupleOf_iff.2 rfl).symm.trans (q ▸ tupleOf_iff.2 rfl))
  unfold PctOne pctOne
  cases ht : tupleOf v with
  | none =>
    have n : ∀ l, v ≠ tupleV l := fun l q => by rw [tupleOf_iff.2 q] at ht; cases ht
    exact ⟨fun l => (hF _ _ _ h).1 (l.1 n), fun l => ⟨fun _ => (hF _ _ _ h).2 l, fun q => absurd q (n _), fun _ q => absurd q (n _), fun _ _ q => absurd q (n _)⟩⟩
  | some l =>
    have e := tupleOf_iff.1 ht; subst e
    match l with
    | [] => exact ⟨fun l => l.2.1 rfl, fun l => ⟨fun q => absurd rfl (q _), fun _ => l, fun _ q => (by cases inj q), fun _ _ q => by cases inj q⟩⟩
    | [x] => exact ⟨fun l => (hF _ _ _ h).1 (l.2.2.1 x rfl), fun l => ⟨fun q => absurd rfl (q _), fun q => (by cases inj q), fun _ q => (by cases inj q; exact (hF _ _ _ h).2 l), fun _ _ q n => by cases inj q; exact absurd rfl n⟩⟩
    | x :: z :: l =>
      have k2 : (F x fun _ s => y = (.error (manyX ((z :: l).length + 1)), s)) ↔ y = Then ((do let _ ← f x; raise (manyX (l.length + 2)) : M T) w s) k := by
        rw [bind_run, then_then]; exact hF _ _ _ fun _ _ => Iff.rfl
      exact ⟨fun h => k2.1 (h.2.2.2 x _ rfl (by simp)), fun h => ⟨fun q => absurd rfl (q _), fun q => (by cases inj q), fun _ q => (by cases inj q), fun _ _ q _ => by cases inj q; exact k2.2 h⟩⟩
/-- Where the state has the members of the object n, when n is an instance of a subclass of tuple, such as a namedtuple -/
def memberSlot (n : Nat) : T := cs "members of " ++ Bd.num (n : Int)
/-- What `%` sees in its right side: an instance of a subclass of tuple is taken for the tuple of its members (PyTuple_Check in Objects/unicodeobject.c), everything else for itself. -/
def asTuple (s : S) (v : V) : V := match v with
  | .obj n => match (s.attrs (memberSlot n)).bind V.members with | some l => tupleV l | none => v
  | _ => v
def pctM (f : V → M T) (v : V) : M T := fun w s => pctOne f (asTuple s v) w s
def pctR (v : V) : M T := pctM reprM v
def PctAt {β : Type} (F : V → (T → S → Prop) → Prop) (v : V) (s : S) (y : R β) (K : T → S → Prop) : Prop := PctOne F (asTuple s v) s y K
def PctR {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := PctAt (fun v K => Repr v w s y K) v s y K
theorem pctM_iff {β : Type} {f : V → M T} {F : V → (T → S → Prop) → Prop} {v w s} {y : R β} (hF : ∀ v (K : T → S → Prop) (k : T → S → R β), (∀ t s, K t s ↔ y = k t s) → (F v K ↔ y = Then (f v w s) k))
    {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : PctAt F v s y K ↔ y = Then (pctM f v w s) k := pctOne_iff hF h
theorem pctR_iff {β : Type} {v w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : PctR v w s y K ↔ y = Then (pctR v w s) k := pctM_iff (f := reprM) (F := fun v K => Repr v w s y K) (fun _ _ _ h => repr_iff h) h

/-! ### TestResults, and _n_items -/
/-- `__new__` (:114-117) -/
def resultsNew (cls failed attempted skipped : V) : M V := do
  let results ← call "super().__new__" [cls, failed, attempted]
  let _ ← call "setattr" [results, st "skipped", skipped]
  return results
def resultsNewA (cls failed attempted : V) (skipped : Option V) : M V := resultsNew cls failed attempted (dflt skipped (.int 0))
def ResultsNewAt (cls failed attempted skipped : V) (w : World) (s : S) (y : R V) : Prop :=
  On (w.ask "super().__new__" [cls, failed, attempted] s) y fun r s => On (w.ask "setattr" [r, st "skipped", skipped] s) y fun _ s => y = (.ok r, s)
theorem resultsNew_iff {a b c d w s y} : ResultsNewAt a b c d w s y ↔ y = resultsNew a b c d w s := on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
def tr (n : String) : M V := getA (cs n) "TestResults"
/-- `__repr__` (:119-127) -/
def resultsRepr : M V := do
  if (← tr "self.skipped").truth = true then
    let a ← shown (← tr "self.failed")
    let b ← shown (← tr "self.attempted")
    let c ← shown (← tr "self.skipped")
    return .str (cs "TestResults(failed=" ++ a ++ cs ", attempted=" ++ b ++ cs ", skipped=" ++ c ++ cs ")")
  else call "super().__repr__"
def ResultsReprAt (w : World) (s : S) (y : R V) : Prop := Get s "self.skipped" "TestResults" y fun k =>
  (k.truth = true → Get s "self.failed" "TestResults" y fun a => Shown a w s y fun a s => Get s "self.attempted" "TestResults" y fun b => Shown b w s y fun b s => Get s "self.skipped" "TestResults" y fun c => Shown c w s y fun c s =>
    y = (.ok (.str (cs "TestResults(failed=" ++ a ++ cs ", attempted=" ++ b ++ cs ", skipped=" ++ c ++ cs ")")), s)) ∧
  (¬k.truth = true → y = w.ask "super().__repr__" [] s)
theorem resultsRepr_iff {w s y} : ResultsReprAt w s y ↔ y = resultsRepr w s := by
  unfold resultsRepr tr; simp only [bind_run, ite_run]
  exact get_iff fun _ => if_iff (get_iff fun _ => shown_iff fun _ _ => get_iff fun _ => shown_iff fun _ _ => get_iff fun _ => shown_iff fun _ _ => Iff.rfl) Iff.rfl
/-- `_n_items` (:1709-1715), for a list or a dict of any members -/
def nItems {α : Type} (items : List α) : T := Bd.num items.length ++ cs " item" ++ if items.length = 1 then [] else cs "s"
def NItemsLaw (p : (α : Type) → List α → T) : Prop := ∀ α (items : List α), (items.length = 1 → p α items = cs "1 item") ∧ (items.length ≠ 1 → p α items = Bd.num items.length ++ cs " items")
theorem nItems_proven : NItemsLaw fun _ => nItems := fun α items => ⟨fun h => by show nItems items = _; unfold nItems; rw [h]; decide, fun h => by show nItems items = _; unfold nItems; rw [if_neg h, List.append_assoc]; rfl⟩

/-! ### _normalize_module (:215-238) and _load_testfile (:240-255) -/
def normalizeModule (module depth : V) : M V := do
  if (← call "inspect.ismodule" [module]).truth = true then return module
  else match module with
    | .str _ => call "__import__" [module, .meth (cs "globals"), dictV [(cs "module", module), (cs "depth", depth)], V.list [st "*"]]
    | .none =>
      tryX (tryX (do call "sys.modules[]" [← call "sys._getframemodulename" [depth]]) ["AttributeError"] fun _ => do
        let frame ← call "sys._getframe" [depth]
        call "sys.modules[]" [← call "f_globals['__name__']" [frame]]) ["KeyError"] fun _ => return .none
    | _ => raise (builtinX "TypeError" [] (cs "Expected a module, string, or None"))
def normalizeModuleA (module : V) (depth : Option V) : M V := normalizeModule module (dflt depth (.int 2))
def NormalizeAt (module depth : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "inspect.ismodule" [module] s) y fun b s =>
  (b.truth = true → y = (.ok module, s)) ∧ (¬b.truth = true → match module with
    | .str _ => y = w.ask "__import__" [module, .meth (cs "globals"), dictV [(cs "module", module), (cs "depth", depth)], V.list [st "*"]] s
    | .none => Tried (fun x : R V => Tried (fun x => On (w.ask "sys._getframemodulename" [depth] s) x fun n s => x = w.ask "sys.modules[]" [n] s) ["AttributeError"] x
          (fun _ s => On (w.ask "sys._getframe" [depth] s) x fun f s => On (w.ask "f_globals['__name__']" [f] s) x fun n s => x = w.ask "sys.modules[]" [n] s) fun v s => x = (.ok v, s))
        ["KeyError"] y (fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)
    | _ => y = (.error (builtinX "TypeError" [] (cs "Expected a module, string, or None")), s))
theorem normalize_iff {a b w s y} : NormalizeAt a b w s y ↔ y = normalizeModule a b w s := by
  unfold normalizeModule; rw [bind_run]; simp only [ite_run]
  refine on_iff fun _ s => if_iff Iff.rfl ?_
  cases a with
  | none => simp only [try_run]; exact tried_iff (fun _ => tried_iff (fun _ => on_iff fun _ _ => Iff.rfl) (fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  | _ => exact Iff.rfl
/-- The loader: `package.__loader__`, or `package.__spec__.loader` -/
def loaderOf (package : V) : M V := do
  let loader ← call "getattr" [package, st "__loader__", .none]
  if loader = .none then tryX (do call "getattr" [← call "getattr" [package, st "__spec__"], st "loader"]) ["AttributeError"] fun _ => return .none
  else return loader
def readFile (filename encoding : V) : M V := do
  let f ← call "open" [filename] [(cs "encoding", encoding)]
  let g ← call "__enter__" [f]
  fun w s => leavingF f w ((do let t ← call "read" [g]; return V.list [t, filename] : M V) w s)
def loadTestfile (filename package relative encoding : V) : M V := do
  if relative.truth = true then
    let package ← call "_normalize_module" [package, .int 3]
    let filename ← call "_module_relative_path" [package, filename]
    let loader ← loaderOf package
    if (← call "hasattr" [loader, st "get_data"]).truth = true then
      let contents ← call "get_data" [loader, filename]
      let b ← call "BytesIO" [contents]
      let t ← call "TextIOWrapper" [b] [(cs "encoding", encoding), (cs "newline", .none)]
      return V.list [← call "read" [t], filename]
    else readFile filename encoding
  else readFile filename encoding
def LoaderAt (package : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "getattr" [package, st "__loader__", .none] s) y fun l s =>
  (l = .none → Tried (fun x => On (w.ask "getattr" [package, st "__spec__"] s) x fun p s => x = w.ask "getattr" [p, st "loader"] s) ["AttributeError"] y (fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)) ∧
  (¬l = .none → y = (.ok l, s))
/-- The file is opened, entered and read, and left whatever happened; its exit may take an exception away, and then the answer is None. -/
def ReadAt (filename encoding : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "open" [filename] s [(cs "encoding", encoding)]) y fun f s => On (w.ask "__enter__" [f] s) y fun g s =>
  ∀ x : R V, (On (w.ask "read" [g] s) x fun t s => x = (.ok (V.list [t, filename]), s)) → FileLeft f w x y
def LoadAt (filename package relative encoding : V) (w : World) (s : S) (y : R V) : Prop :=
  (relative.truth = true → On (w.ask "_normalize_module" [package, .int 3] s) y fun package s => On (w.ask "_module_relative_path" [package, filename] s) y fun filename s =>
    Step (LoaderAt package w s) y fun loader s => On (w.ask "hasattr" [loader, st "get_data"] s) y fun b s =>
      (b.truth = true → On (w.ask "get_data" [loader, filename] s) y fun c s => On (w.ask "BytesIO" [c] s) y fun b s =>
        On (w.ask "TextIOWrapper" [b] s [(cs "encoding", encoding), (cs "newline", .none)]) y fun t s => On (w.ask "read" [t] s) y fun r s => y = (.ok (V.list [r, filename]), s)) ∧
      (¬b.truth = true → ReadAt filename encoding w s y)) ∧
  (¬relative.truth = true → ReadAt filename encoding w s y)
theorem loader_iff {a w s y} : LoaderAt a w s y ↔ y = loaderOf a w s := by
  unfold loaderOf; rw [bind_run]; simp only [ite_run, try_run]
  exact on_iff fun _ _ => if_iff (tried_iff (fun _ => on_iff fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) Iff.rfl
theorem readFile_iff {a b w s y} : ReadAt a b w s y ↔ y = readFile a b w s := by
  unfold readFile; simp only [bind_run, ask_run]
  refine on_iff fun f _ => on_iff fun g s => ?_
  have k : ∀ x : R V, (On (w.ask "read" [g] s) x fun t s => x = (.ok (V.list [t, a]), s)) ↔ x = Then (w.ask "read" [g] s) fun t s => (.ok (V.list [t, a]), s) := fun _ => on_iff fun _ _ => Iff.rfl
  exact ⟨fun l => fileLeft_iff.1 (l _ ((k _).2 rfl)), fun l x hx => by rw [(k x).1 hx]; exact fileLeft_iff.2 l⟩
theorem load_iff {a b c d w s y} : LoadAt a b c d w s y ↔ y = loadTestfile a b c d w s := by
  unfold loadTestfile; simp only [ite_run, bind_run, ask_run]
  exact if_iff (on_iff fun _ _ => on_iff fun _ _ => step_iff (fun _ => loader_iff) fun _ _ => on_iff fun _ _ =>
    if_iff (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) readFile_iff) readFile_iff

/-! ### _exception_traceback (:265-274) and _SpoofOut (:277-290) -/
def exceptionTraceback (excInfo : V) : M V := do
  let excout ← call "StringIO"
  let (a, b, c) ← triple excInfo
  let _ ← call "traceback.print_exception" [a, b, c] [(cs "file", excout)]
  call "getvalue" [excout]
def TracebackAt (excInfo : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "StringIO" [] s) y fun o s => IsTriple excInfo s y fun a b c =>
  On (w.ask "traceback.print_exception" [a, b, c] s [(cs "file", o)]) y fun _ s => y = w.ask "getvalue" [o] s
theorem traceback_iff {a w s y} : TracebackAt a w s y ↔ y = exceptionTraceback a w s := on_iff fun _ _ => isTriple_iff fun _ _ _ => on_iff fun _ _ => Iff.rfl
def spoofValue : M V := do
  let result ← text (← call "StringIO.getvalue" [me])
  if result ≠ [] ∧ result.getLast? ≠ some 10 then return .str (result ++ [10]) else return .str result
/-- What was written, ended by a line end when it is not empty and has none -/
def SpoofValueAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "StringIO.getvalue" [me] s) y fun r s => IsText r s y fun t =>
  ((t = [] ∨ ∃ a, t = a ++ [10]) → y = (.ok (.str t), s)) ∧ (¬(t = [] ∨ ∃ a, t = a ++ [10]) → y = (.ok (.str (t ++ [10])), s))
theorem ended_iff (t : T) : (t = [] ∨ ∃ a, t = a ++ [10]) ↔ ¬(t ≠ [] ∧ t.getLast? ≠ some 10) := by
  constructor
  · rintro (rfl | ⟨a, rfl⟩) <;> simp
  · intro h; by_cases e : t = []
    · exact .inl e
    · right; have : t.getLast? = some 10 := Classical.byContradiction fun q => h ⟨e, q⟩
      obtain ⟨a, ha⟩ := List.getLast?_eq_some_iff.1 this; exact ⟨a, ha⟩
theorem spoofValue_iff {w s y} : SpoofValueAt w s y ↔ y = spoofValue w s := by
  unfold spoofValue; simp only [bind_run, ite_run]
  refine on_iff fun r s => isText_iff fun t => ?_
  rw [ended_iff, Classical.not_not, And.comm]; exact if_iff Iff.rfl Iff.rfl
def spoofTruncate (size : V) : M V := do
  if size ≠ .none then let _ ← call "self.seek" [size]
  let _ ← call "StringIO.truncate" [me]
  return .none
def spoofTruncateA (size : Option V) : M V := spoofTruncate (dflt size .none)
/-- The place goes to size first, and what is behind it is cut off then. -/
def SpoofTruncateAt (size : V) (w : World) (s : S) (y : R V) : Prop :=
  (size = .none → On (w.ask "StringIO.truncate" [me] s) y fun _ s => y = (.ok .none, s)) ∧
  (¬size = .none → On (w.ask "self.seek" [size] s) y fun _ s => On (w.ask "StringIO.truncate" [me] s) y fun _ s => y = (.ok .none, s))
theorem spoofTruncate_iff {a w s y} : SpoofTruncateAt a w s y ↔ y = spoofTruncate a w s := by
  by_cases h : a = .none
  · subst h; exact ⟨fun l => (on_iff fun _ _ => Iff.rfl).1 (l.1 rfl), fun l => ⟨fun _ => (on_iff fun _ _ => Iff.rfl).2 l, fun q => absurd rfl q⟩⟩
  · have e : spoofTruncate a w s = Then (w.ask "self.seek" [a] s) fun _ s => Then (w.ask "StringIO.truncate" [me] s) fun _ s => (.ok .none, s) := by
      unfold spoofTruncate; simp only [ne_eq, h, not_false_eq_true, if_true, bind_run, ask_run, pure_run]
      try rfl
    rw [e]
    exact ⟨fun l => (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl).1 (l.2 h), fun l => ⟨fun q => absurd q h, fun _ => (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl).2 l⟩⟩

/-! ### _OutputRedirectingPdb (:376-410) -/
def orp (n : String) : M V := getA (cs n) "_OutputRedirectingPdb"
def redirectInit (out : V) : M V := do
  puts [(cs "self._OutputRedirectingPdb__out", out), (cs "self._OutputRedirectingPdb__debugger_used", .bool false)]
  let _ ← call "super().__init__" [] [(cs "stdout", out), (cs "nosigint", .bool true)]
  set "self.use_rawinput" (.int 1)
  return .none
def RedirectInitAt (out : V) (w : World) (s : S) (y : R V) : Prop :=
  On (w.ask "super().__init__" [] (s.put [(cs "self._OutputRedirectingPdb__out", out), (cs "self._OutputRedirectingPdb__debugger_used", .bool false)]) [(cs "stdout", out), (cs "nosigint", .bool true)]) y fun _ s =>
    y = (.ok .none, s.put [(cs "self.use_rawinput", .int 1)])
theorem redirectInit_iff {a w s y} : RedirectInitAt a w s y ↔ y = redirectInit a w s := on_iff fun _ _ => Iff.rfl
def redirectTrace (frame commands : V) : M V := do
  set "self._OutputRedirectingPdb__debugger_used" (.bool true)
  let frame ← if frame = .none then (do call "getattr" [← call "sys._getframe", st "f_back"]) else pure frame
  let _ ← call "pdb.Pdb.set_trace" [me, frame] [(cs "commands", commands)]
  return .none
def redirectTraceA (frame commands : Option V) : M V := redirectTrace (dflt frame .none) (dflt commands .none)
def RedirectTraceAt (frame commands : V) (w : World) (s : S) (y : R V) : Prop :=
  let Then_ (frame : V) (s : S) : Prop := On (w.ask "pdb.Pdb.set_trace" [me, frame] s [(cs "commands", commands)]) y fun _ s => y = (.ok .none, s)
  let s := s.put [(cs "self._OutputRedirectingPdb__debugger_used", .bool true)]
  (frame = .none → On (w.ask "sys._getframe" [] s) y fun f s => On (w.ask "getattr" [f, st "f_back"] s) y Then_) ∧ (¬frame = .none → Then_ frame s)
theorem redirectTrace_iff {a b w s y} : RedirectTraceAt a b w s y ↔ y = redirectTrace a b w s := by
  unfold redirectTrace; simp only [bind_run, set_run, then_ok, ite_run, then_ite, ask_run, then_then]
  exact if_iff (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)
def redirectContinue : M V := do
  if (← orp "self._OutputRedirectingPdb__debugger_used").truth = true then
    let _ ← call "pdb.Pdb.set_continue" [me]
    return .none
  else return .none
def RedirectContinueAt (w : World) (s : S) (y : R V) : Prop := Get s "self._OutputRedirectingPdb__debugger_used" "_OutputRedirectingPdb" y fun u =>
  (u.truth = true → On (w.ask "pdb.Pdb.set_continue" [me] s) y fun _ s => y = (.ok .none, s)) ∧ (¬u.truth = true → y = (.ok .none, s))
theorem redirectContinue_iff {w s y} : RedirectContinueAt w s y ↔ y = redirectContinue w s := by
  unfold redirectContinue orp; simp only [bind_run, ite_run]
  exact get_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl
def stdoutM : M V := fun _ s => match s.attrs (cs "sys.stdout") with | some v => (.ok v, s) | none => (.error (builtinX "AttributeError" [] (cs "module 'sys' has no attribute 'stdout'")), s)
theorem stdoutM_eq : stdoutM = modA "sys" "stdout" := rfl
def redirectDispatch (args : List V) : M V := do
  let save ← stdoutM
  set "sys.stdout" (← orp "self._OutputRedirectingPdb__out")
  finally_ (call "pdb.Pdb.trace_dispatch" (me :: args)) (set "sys.stdout" save)
/-- sys.stdout is the stream for the time of the call, and what it was before behind it, whatever happened. -/
def RedirectDispatchAt (args : List V) (w : World) (s : S) (y : R V) : Prop :=
  (s.attrs (cs "sys.stdout") = none → y = (.error (builtinX "AttributeError" [] (cs "module 'sys' has no attribute 'stdout'")), s)) ∧
  ∀ save, s.attrs (cs "sys.stdout") = some save → Get s "self._OutputRedirectingPdb__out" "_OutputRedirectingPdb" y fun out =>
    ∀ r s1, w.ask "pdb.Pdb.trace_dispatch" (me :: args) (s.put [(cs "sys.stdout", out)]) = (r, s1) → y = (r, s1.put [(cs "sys.stdout", save)])
theorem redirectDispatch_iff {a w s y} : RedirectDispatchAt a w s y ↔ y = redirectDispatch a w s := by
  unfold RedirectDispatchAt redirectDispatch stdoutM orp; rw [bind_run]
  cases s.attrs (cs "sys.stdout") with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some v =>
    have k : (Get s "self._OutputRedirectingPdb__out" "_OutputRedirectingPdb" y fun out => ∀ r s1, w.ask "pdb.Pdb.trace_dispatch" (me :: a) (s.put [(cs "sys.stdout", out)]) = (r, s1) → y = (r, s1.put [(cs "sys.stdout", v)])) ↔ _ :=
      get_iff (w := w) (k := fun out s => finally_ (call "pdb.Pdb.trace_dispatch" (me :: a)) (set "sys.stdout" v) w (s.put [(cs "sys.stdout", out)])) fun out =>
        ⟨fun l => l _ _ rfl, fun l r s1 q => by rw [l]; unfold finally_; rw [ask_run, q]; rfl⟩
    exact ⟨fun l => k.1 (l.2 v rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact k.2 l⟩⟩

/-! ### _module_relative_path (:413-445) -/
/-- The first of the directories that has the file -/
def firstPath (path : V) : List V → M (Option V)
  | [] => return none
  | d :: l => do
    let full ← call "os.path.join" [d, path]
    if (← call "os.path.exists" [full]).truth = true then return some full else firstPath path l
def firstV (v : V) : M V := do return (← pair v).1
def noPath (module : V) : M V := do raise (builtinX "ValueError" [] (cs "Can't resolve paths relative to the module " ++ (← pctR (← call "getattr" [module, st "__name__"])) ++ cs " (it has no __file__)"))
def relativePath (module : V) (path : T) : M V := do
  if (← call "inspect.ismodule" [module]).truth = false then raise (builtinX "TypeError" [] (cs "Expected a module: " ++ (← pctR module))) else
  if path.head? = some 47 then raise (builtinX "ValueError" [] (cs "Module-relative files may not have absolute paths")) else
  let path ← call "os.path.join" ((splitC 47 path).map .str)
  if (← call "hasattr" [module, st "__file__"]).truth = true then
    let base ← firstV (← call "os.path.split" [← call "getattr" [module, st "__file__"]])
    call "os.path.join" [base, path]
  else if (← call "getattr" [module, st "__name__"]) = st "__main__" then
    match ← listM (← modA "sys" "argv") with
    | a :: _ => if a ≠ st "" then (do call "os.path.join" [← firstV (← call "os.path.split" [a]), path]) else call "os.path.join" [st ".", path]
    | [] => call "os.path.join" [st ".", path]
  else
    let found ← if (← call "hasattr" [module, st "__path__"]).truth = true then (do firstPath path (← listM (← call "getattr" [module, st "__path__"]))) else pure none
    match found with
    | some full => return full
    | none => noPath module
def FirstPathAt (path : V) (w : World) (y : R V) (K : S → Prop) : List V → S → Prop
  | [], s => K s
  | d :: l, s => On (w.ask "os.path.join" [d, path] s) y fun f s => On (w.ask "os.path.exists" [f] s) y fun b s => (b.truth = true → y = (.ok f, s)) ∧ (¬b.truth = true → FirstPathAt path w y K l s)
def RelativeAt (module : V) (path : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "inspect.ismodule" [module] s) y fun b s =>
  (b.truth = false → PctR module w s y fun t s => y = (.error (builtinX "TypeError" [] (cs "Expected a module: " ++ t)), s)) ∧ (¬b.truth = false →
  (path.head? = some 47 → y = (.error (builtinX "ValueError" [] (cs "Module-relative files may not have absolute paths")), s)) ∧ (¬path.head? = some 47 →
  ∀ parts, Parts 47 path parts → On (w.ask "os.path.join" (parts.map .str) s) y fun path s => On (w.ask "hasattr" [module, st "__file__"] s) y fun b s =>
    let From (a : V) (s : S) : Prop := On (w.ask "os.path.split" [a] s) y fun p s => IsPair p s y fun base _ => y = w.ask "os.path.join" [base, path] s
    (b.truth = true → On (w.ask "getattr" [module, st "__file__"] s) y From) ∧ (¬b.truth = true → On (w.ask "getattr" [module, st "__name__"] s) y fun name s =>
      (name = st "__main__" → OfMod s "sys" "argv" y fun argv => IsList argv s y fun argv =>
        (∀ a l, argv = a :: l → (a ≠ st "" → From a s) ∧ (¬a ≠ st "" → y = w.ask "os.path.join" [st ".", path] s)) ∧ (argv = [] → y = w.ask "os.path.join" [st ".", path] s)) ∧
      (¬name = st "__main__" →
        let No (s : S) : Prop := On (w.ask "getattr" [module, st "__name__"] s) y fun n s => PctR n w s y fun t s => y = (.error (builtinX "ValueError" [] (cs "Can't resolve paths relative to the module " ++ t ++ cs " (it has no __file__)")), s)
        On (w.ask "hasattr" [module, st "__path__"] s) y fun b s => (b.truth = true → On (w.ask "getattr" [module, st "__path__"] s) y fun d s => IsList d s y fun d => FirstPathAt path w y No d s) ∧ (¬b.truth = true → No s)))))
theorem firstPath_iff {path w y K} {k : S → R V} (h : ∀ s, K s ↔ y = k s) : ∀ l s, FirstPathAt path w y K l s ↔ y = Then (firstPath path l w s) fun o s => match o with | some f => (.ok f, s) | none => k s
  | [], s => h s
  | d :: l, s => by
    unfold firstPath; simp only [bind_run, ite_run, ask_run, then_then, then_ite]
    exact on_iff fun _ _ => on_iff fun _ _ => if_iff Iff.rfl (firstPath_iff h l _)
theorem relative_iff {a b w s y} : RelativeAt a b w s y ↔ y = relativePath a b w s := by
  have no : ∀ s, (On (w.ask "getattr" [a, st "__name__"] s) y fun n s => PctR n w s y fun t s => y = (.error (builtinX "ValueError" [] (cs "Can't resolve paths relative to the module " ++ t ++ cs " (it has no __file__)")), s)) ↔ y = noPath a w s := fun s => by
    unfold noPath; simp only [bind_run, ask_run]; exact on_iff fun _ _ => pctR_iff fun _ _ => Iff.rfl
  have mt : ∀ (o : Option V) s, (match o with | some full => pure full | none => noPath a : M V) w s = match o with | some f => (.ok f, s) | none => noPath a w s := fun o _ => by cases o <;> rfl
  unfold relativePath firstV
  simp only [bind_run, ite_run, ask_run]
  refine on_iff fun _ _ => if_iff (pctR_iff fun _ _ => Iff.rfl) (if_iff Iff.rfl ?_)
  simp only [parts_iff, forall_eq]
  refine on_iff fun p _ => on_iff fun _ _ => if_iff (on_iff fun _ _ => ?_) (on_iff fun _ _ => if_iff (ofMod_iff fun _ => isList_iff fun l => ?_) ?_)
  · simp only [then_then]; exact on_iff fun _ _ => isPair_iff fun _ _ => Iff.rfl
  · cases l with
    | nil => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ _ q => (by cases q), fun _ => l⟩⟩
    | cons a l =>
      refine Iff.trans ⟨fun h => h.1 a l rfl, fun h => ⟨fun _ _ q => (by cases q; exact h), fun q => by cases q⟩⟩ ?_
      show _ ↔ y = (if a ≠ st "" then _ else _ : M V) w _
      rw [ite_run]; simp only [bind_run, ask_run, then_then]
      exact if_iff (on_iff fun _ _ => isPair_iff fun _ _ => Iff.rfl) Iff.rfl
  · simp only [then_then, then_ite, ite_run, pure_run, then_ok, mt]
    exact on_iff fun _ _ => if_iff (on_iff fun _ _ => isList_iff fun _ => firstPath_iff no _ _) (no _)
end PyLean.TextLibs.Pdb.Out.Dt
