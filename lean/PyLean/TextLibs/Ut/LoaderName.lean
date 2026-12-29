import PyLean.TextLibs.Ut.Loader

/-! Lib/unittest/loader.py, second part: the tests of a name and of several names (:125-215), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The parts of a name -/
/-- `t.split('.')` -/
def splitDots : T → List T
  | [] => [[]]
  | c :: t => if c = 46 then [] :: splitDots t else match splitDots t with | [] => [[c]] | p :: l => (c :: p) :: l
/-- The parts, which have no dot, give t when they are joined with dots; there is one at least. -/
def IsSplit (t : T) (l : List T) : Prop := l ≠ [] ∧ joinT [46] l = t ∧ ∀ p ∈ l, 46 ∉ p
theorem split_part {p : T} (h : 46 ∉ p) : splitDots p = [p] := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [List.mem_cons, not_or] at h
    unfold splitDots; rw [if_neg (fun q => h.1 q.symm), ih h.2]
theorem split_more {p t : T} (h : 46 ∉ p) : splitDots (p ++ 46 :: t) = p :: splitDots t := by
  induction p with
  | nil => rw [List.nil_append, splitDots, if_pos rfl]
  | cons c p ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, splitDots, if_neg (fun q => h.1 q.symm), ih h.2]
theorem split_ne (t) : splitDots t ≠ [] := by
  cases t with
  | nil => simp [splitDots]
  | cons c t => unfold splitDots; split; · simp
                split <;> simp
theorem split_is (t) : IsSplit t (splitDots t) := by
  induction t with
  | nil => exact ⟨by simp [splitDots], rfl, by simp [splitDots]⟩
  | cons c t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    unfold splitDots
    by_cases h : c = 46
    · rw [if_pos h]; subst h
      refine ⟨by simp, ?_, ?_⟩
      · cases hs : splitDots t with
        | nil => exact absurd hs h1
        | cons p l => rw [hs] at h2; simp [joinT, h2]
      · intro p hp; rcases List.mem_cons.1 hp with rfl | hp; · simp
        exact h3 p hp
    · rw [if_neg h]
      cases hs : splitDots t with
      | nil => exact absurd hs h1
      | cons p l =>
        rw [hs] at h2 h3
        refine ⟨by simp, ?_, ?_⟩
        · cases l with
          | nil => simp only [joinT] at *; rw [h2]
          | cons q l => simp only [joinT] at *; rw [← h2]; rfl
        · intro q hq; rcases List.mem_cons.1 hq with rfl | hq
          · have := h3 p (List.mem_cons_self ..); simp only [List.mem_cons, not_or]; exact ⟨fun q => h q.symm, this⟩
          · exact h3 q (List.mem_cons_of_mem _ hq)
theorem split_iff {t l} : IsSplit t l ↔ l = splitDots t := by
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun h => h ▸ split_is t⟩
  induction l generalizing t with
  | nil => exact absurd rfl h1
  | cons p l ih =>
    cases l with
    | nil => simp only [joinT] at h2; subst h2; exact (split_part (h3 _ (List.mem_cons_self ..))).symm
    | cons q l =>
      simp only [joinT] at h2; subst h2
      rw [List.singleton_append, split_more (h3 _ (List.mem_cons_self ..)), ← ih ⟨by simp, rfl, fun p hp => h3 p (List.mem_cons_of_mem _ hp)⟩ (by simp) rfl fun p hp => h3 p (List.mem_cons_of_mem _ hp)]

/-! ### The import of the longest beginning that is a module -/
/-- r is the name but for its last part p, from the end; e the last test and text for what failed. The left answer is what loadTestsFromName gives at once. -/
def importFrom (c : T) : List T → V × V → M (V ⊕ V × V × V)
  | [], e => return .inr (.none, e)
  | p :: r, e => do
    match ← tryE (call "__import__" [.str (joinT [46] (r.reverse ++ [p]))]) ["ImportError"] with
    | .inr m => return .inr (m, e)
    | .inl x => do
      let sc ← suiteC
      let e ← mkImport (.str p) sc (excObj x)
      if r = [] then do addErr c e.2; return .inl e.1 else importFrom c r e
def ImportFrom (c : T) (w : World) (y : R V) (H : V → S → Prop) (K : V → V × V → S → Prop) : List T → V × V → S → Prop
  | [], e, s => K .none e s
  | p :: r, e, s => Or (w.ask "__import__" [.str (joinT [46] (r.reverse ++ [p]))] s) ["ImportError"] y (fun x s => SuiteC s fun sc => MkImport (.str p) sc (excObj x) w s y fun e s =>
      (r = [] → AddErr c e.2 w s y fun s => H e.1 s) ∧ (¬r = [] → ImportFrom c w y H K r e s)) fun m s => K m e s
theorem importFrom_iff {c w} {y : R V} {H K} {k : V ⊕ V × V × V → S → R V} (h1 : ∀ v s, H v s ↔ y = k (.inl v) s) (h : ∀ m e s, K m e s ↔ y = k (.inr (m, e)) s) : ∀ {l e s}, ImportFrom c w y H K l e s ↔ y = Then (importFrom c l e w s) k
  | [], _, _ => h _ _ _
  | p :: r, _, _ => by
    unfold ImportFrom importFrom; rw [bind_run, then_then, tryE_run]
    refine or_iff (fun _ _ => ?_) fun _ _ => h _ _ _
    dsimp only; simp only [bind_run, then_then, ite_run, then_ite]
    exact suiteC_iff fun _ => mkImport_iff fun _ _ => if_iff (addErr_iff fun _ => h1 _ _) (importFrom_iff h1 h)

/-! ### The way along the attributes -/
def pathText (f : T) : V := .str (cs "Failed to access attribute:\n" ++ f)
def walk (c : T) : List T → Option V → V → V × V → M (V ⊕ Option V × V)
  | [], pa, o, _ => return .inr (pa, o)
  | p :: l, _, o, e => do
    match ← tryE (readN o p) ["AttributeError"] with
    | .inr q => walk c l (some o) q e
    | .inl x => do
      let path ← getOr o "__path__" .none
      if ¬path = .none ∧ ¬e.1 = .none then do addErr c e.2; return .inl e.1
      else do
        let sc ← suiteC
        let f ← strM (← call "traceback.format_exc" [excObj x])
        let r ← mkTest (.str p) (excObj x) sc (pathText f)
        addErr c r.2
        return .inl r.1
/-- What reading an attribute gives, and what an AttributeError of it does -/
def TriedRead (o : V) (t : T) (w : World) (s : S) (y : R V) (H : X → S → Prop) (K : V → S → Prop) : Prop := (plain o = true → H (noAttrT o t) s) ∧ (¬plain o = true → Or (w.ask "getattr" [o, .str t] s) ["AttributeError"] y H K)
theorem triedRead_iff {o t w s} {y : R V} {H K} {k : X ⊕ V → S → R V} (h1 : ∀ e s, H e s ↔ y = k (.inl e) s) (h : ∀ v s, K v s ↔ y = k (.inr v) s) : TriedRead o t w s y H K ↔ y = Then (tryE (readN o t) ["AttributeError"] w s) k := by
  unfold TriedRead; rw [tryE_run]; unfold readN; rw [ite_run]
  by_cases hp : plain o = true
  · rw [if_pos hp]; exact ⟨fun l => (h1 _ _).1 (l.1 hp), fun l => ⟨fun _ => (h1 _ _).2 l, fun q => absurd hp q⟩⟩
  · rw [if_neg hp]; exact Iff.trans ⟨fun l => l.2 hp, fun l => ⟨fun q => absurd q hp, fun _ => l⟩⟩ (or_iff h1 h)
def Walk (c : T) (w : World) (y : R V) (H : V → S → Prop) (K : Option V → V → S → Prop) : List T → Option V → V → V × V → S → Prop
  | [], pa, o, _, s => K pa o s
  | p :: l, _, o, e, s => TriedRead o p w s y (fun x s => GetOr o "__path__" .none w s y fun path s => (¬path = .none ∧ ¬e.1 = .none → AddErr c e.2 w s y fun s => H e.1 s) ∧
      (¬(¬path = .none ∧ ¬e.1 = .none) → SuiteC s fun sc => On (w.ask "traceback.format_exc" [excObj x] s) y fun f s => Str f w s y fun f s => MkTest (.str p) (excObj x) sc (.str (cs "Failed to access attribute:\n" ++ f)) w s y fun r s => AddErr c r.2 w s y fun s => H r.1 s))
    fun q s => Walk c w y H K l (some o) q e s
theorem walk_iff {c w} {y : R V} {H K} {k : V ⊕ Option V × V → S → R V} (h1 : ∀ v s, H v s ↔ y = k (.inl v) s) (h : ∀ p o s, K p o s ↔ y = k (.inr (p, o)) s) : ∀ {l pa o e s}, Walk c w y H K l pa o e s ↔ y = Then (walk c l pa o e w s) k
  | [], _, _, _, _ => h _ _ _
  | p :: l, _, _, _, _ => by
    unfold Walk walk; rw [bind_run, then_then]
    refine triedRead_iff (fun _ _ => ?_) fun _ _ => walk_iff h1 h
    dsimp only; simp only [bind_run, then_then, ite_run, then_ite]
    exact getOr_iff fun _ _ => if_iff (addErr_iff fun _ => h1 _ _) (suiteC_iff fun _ => on_iff fun _ _ => str_iff fun _ _ => mkTest_iff fun _ _ => addErr_iff fun _ => h1 _ _)

/-! ### What the object of the name gives -/
def noParentX : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'parent' where it is not associated with a value")
/-- `isinstance(o, types.FunctionType) and isinstance(parent, type) and issubclass(parent, case.TestCase)`: a name of one part has no parent. -/
def isMethod (o : V) (pa : Option V) : M Bool := do
  if (← isA "isinstance" [o, cls "function"]) = true then match pa with
    | none => raise noParentX
    | some p => do if (← isA "isinstance" [p, cls "type"]) = true then isA "issubclass" [p, cls "TestCase"] else return false
  else return false
def IsMethod {β : Type} (o : V) (pa : Option V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := IsA "isinstance" [o, cls "function"] w s y fun b s => (b = true → match pa with
  | none => y = (.error noParentX, s)
  | some p => IsA "isinstance" [p, cls "type"] w s y fun b s => (b = true → IsA "issubclass" [p, cls "TestCase"] w s y K) ∧ (¬b = true → K false s)) ∧ (¬b = true → K false s)
theorem isMethod_iff {β : Type} {o pa w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : IsMethod o pa w s y K ↔ y = Then (isMethod o pa w s) k := by
  unfold IsMethod isMethod; cases pa with
  | none => simp only [bind_run, then_then, ite_run, then_ite]; exact isA_iff fun _ _ => if_iff Iff.rfl (h _ _)
  | some p => simp only [bind_run, then_then, ite_run, then_ite]; exact isA_iff fun _ _ => if_iff (isA_iff fun _ _ => if_iff (isA_iff h) (h _ _)) (h _ _)
def noTestX (a b : T) : X := typeX (cs "calling " ++ (a ++ (cs " returned " ++ (b ++ cs ", not a test"))))
def dontKnowX (a : T) : X := typeX (cs "don't know how to make test from: " ++ a)
/-- `if callable(obj): ...` -/
def made (o : V) : M V := do
  if (← isA "callable" [o]) = true then do
    let t ← callV o
    if (← isA "isinstance" [t, cls "TestSuite"]) = true then return t
    else if (← isA "isinstance" [t, cls "TestCase"]) = true then do let sc ← suiteC; callV sc [listV [t]]
    else do let a ← strM o; let b ← strM t; raise (noTestX a b)
  else do raise (dontKnowX (← oneS o))
def Made (o : V) (w : World) (s : S) (y : R V) : Prop := IsA "callable" [o] w s y fun b s => (b = true → Called o [] [] w s y fun t s => IsA "isinstance" [t, cls "TestSuite"] w s y fun b s => (b = true → y = (.ok t, s)) ∧
    (¬b = true → IsA "isinstance" [t, cls "TestCase"] w s y fun b s => (b = true → SuiteC s fun sc => Called sc [listV [t]] [] w s y fun r s => y = (.ok r, s)) ∧
      (¬b = true → Str o w s y fun a s => Str t w s y fun b s => y = (.error (noTestX a b), s)))) ∧
  (¬b = true → OneS o w s y fun a s => y = (.error (dontKnowX a), s))
theorem made_iff {o w s y} : Made o w s y ↔ y = made o w s := by
  unfold Made made; simp only [bind_run, ite_run, pure_run, raise_run]
  exact isA_iff fun _ _ => if_iff (called_iff fun _ _ => isA_iff fun _ _ => if_iff Iff.rfl (isA_iff fun _ _ => if_iff (suiteC_iff fun _ => callV_iff) (str_iff fun _ _ => str_iff fun _ _ => Iff.rfl))) (oneS_iff fun _ _ => Iff.rfl)
def abstractX (a : T) : X := typeX (cs "Cannot instantiate abstract test case " ++ a)
/-- A method of a class of tests, last being its name -/
def methodTest (last : T) (pa o : V) : M V := do
  if (← isA "inspect.isabstract" [pa]) = true then do raise (abstractX (← oneS (← readP pa "__name__")))
  else do
    let i ← callV pa [.str last]
    if (← isA "isinstance" [← readN i last, cls "function"]) = true then made o else do let sc ← suiteC; callV sc [listV [i]]
def MethodTest (last : T) (pa o : V) (w : World) (s : S) (y : R V) : Prop := IsA "inspect.isabstract" [pa] w s y fun b s => (b = true → ReadP pa "__name__" w s y fun n s => OneS n w s y fun a s => y = (.error (abstractX a), s)) ∧
  (¬b = true → Called pa [.str last] [] w s y fun i s => ReadN i last w s y fun f s => IsA "isinstance" [f, cls "function"] w s y fun b s => (b = true → Made o w s y) ∧ (¬b = true → SuiteC s fun sc => Called sc [listV [i]] [] w s y fun r s => y = (.ok r, s)))
theorem methodTest_iff {l p o w s y} : MethodTest l p o w s y ↔ y = methodTest l p o w s := by
  unfold MethodTest methodTest; simp only [bind_run, ite_run, raise_run]
  exact isA_iff fun _ _ => if_iff (readP_iff fun _ _ => oneS_iff fun _ _ => Iff.rfl) (called_iff fun _ _ => readN_iff fun _ _ => isA_iff fun _ _ => if_iff made_iff (suiteC_iff fun _ => callV_iff))
def resolve (last : T) (pa : Option V) (o : V) : M V := do
  if (← isA "isinstance" [o, cls "ModuleType"]) = true then call "self.loadTestsFromModule" [o]
  else if (← testClass o) = true then call "self.loadTestsFromTestCase" [o]
  else if (← isMethod o pa) = true then methodTest last (pa.getD .none) o
  else if (← isA "isinstance" [o, cls "TestSuite"]) = true then return o
  else made o
def Resolve (last : T) (pa : Option V) (o : V) (w : World) (s : S) (y : R V) : Prop := IsA "isinstance" [o, cls "ModuleType"] w s y fun b s => (b = true → y = w.ask "self.loadTestsFromModule" [o] s) ∧
  (¬b = true → TestClass o w s y fun b s => (b = true → y = w.ask "self.loadTestsFromTestCase" [o] s) ∧ (¬b = true → IsMethod o pa w s y fun b s => (b = true → MethodTest last (pa.getD .none) o w s y) ∧
    (¬b = true → IsA "isinstance" [o, cls "TestSuite"] w s y fun b s => (b = true → y = (.ok o, s)) ∧ (¬b = true → Made o w s y))))
theorem resolve_iff {l p o w s y} : Resolve l p o w s y ↔ y = resolve l p o w s := by
  unfold Resolve resolve; simp only [bind_run, ite_run, pure_run]
  exact isA_iff fun _ _ => if_iff Iff.rfl (testClass_iff fun _ _ => if_iff Iff.rfl (isMethod_iff fun _ _ => if_iff methodTest_iff (isA_iff fun _ _ => if_iff Iff.rfl made_iff)))
/-- The parts l are looked for from the object m on. -/
def along (c : T) (l : List T) (m : V) (e : V × V) : M V := do match ← walk c l none m e with | .inl r => return r | .inr (pa, o) => resolve (l.getLastD []) pa o
def Along (c : T) (l : List T) (m : V) (e : V × V) (w : World) (s : S) (y : R V) : Prop := Walk c w y (fun r s => y = (.ok r, s)) (fun pa o s => Resolve (l.getLastD []) pa o w s y) l none m e s
theorem along_iff {c l m e w s y} : Along c l m e w s y ↔ y = along c l m e w s := by unfold Along along; rw [bind_run]; exact walk_iff (k := fun a s => (match a with | .inl r => pure r | .inr (pa, o) => resolve (l.getLastD []) pa o : M V) w s) (fun _ _ => Iff.rfl) fun _ _ _ => resolve_iff
def fromName (c : T) (name : V) (module : Option V) : M V := match name with
  | .str t =>
    if dflt module .none = .none then do
      match ← importFrom c (splitDots t).reverse (.none, .none) with
      | .inl r => return r
      | .inr (m, e) => along c ((splitDots t).drop 1) m e
    else along c (splitDots t) (dflt module .none) (.none, .none)
  | v => if plain v = true then raise (noAttrOf v "split") else raise badShape
def FromNameAt (c : T) (name : V) (module : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg module .none m → match name with
  | .str t => ∀ l, IsSplit t l → (m = .none → ImportFrom c w y (fun r s => y = (.ok r, s)) (fun m e s => Along c (l.drop 1) m e w s y) l.reverse (.none, .none) s) ∧ (¬m = .none → Along c l m (.none, .none) w s y)
  | v => (plain v = true → y = (.error (noAttrOf v "split"), s)) ∧ (¬plain v = true → y = (.error badShape, s))
theorem fromName_iff {c n m w s y} : FromNameAt c n m w s y ↔ y = fromName c n m w s := by
  unfold FromNameAt fromName; refine (one_iff fun _ => arg_iff).trans ?_
  split
  · refine (one_iff fun _ => split_iff).trans ?_
    rw [ite_run]; refine if_iff ?_ along_iff
    rename_i t; rw [bind_run]; exact importFrom_iff (k := fun a s => (match a with | .inl r => pure r | .inr (m, e) => along c ((splitDots t).drop 1) m e : M V) w s) (fun _ _ => Iff.rfl) fun _ _ _ => along_iff
  · rename_i h; cases n with
    | str t => exact absurd rfl (h t)
    | _ => rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- The answers of self.loadTestsFromName, one after the other -/
def eachName (m : V) : List V → List V → M (List V)
  | [], acc => return acc
  | n :: l, acc => do let r ← call "self.loadTestsFromName" [n, m]; eachName m l (acc ++ [r])
def EachName (m : V) (w : World) (y : R V) (K : List V → S → Prop) : List V → List V → S → Prop
  | [], acc, s => K acc s
  | n :: l, acc, s => On (w.ask "self.loadTestsFromName" [n, m] s) y fun r s => EachName m w y K l (acc ++ [r]) s
theorem eachName_iff {m w} {y : R V} {K} {k : List V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ∀ {l acc s}, EachName m w y K l acc s ↔ y = Then (eachName m l acc w s) k
  | [], _, _ => h _ _
  | n :: l, _, _ => by unfold EachName eachName; simp only [bind_run, then_then]; exact on_iff fun _ _ => eachName_iff h
def fromNames (names : V) (module : Option V) : M V := do
  let l ← iterM names
  let l ← eachName (dflt module .none) l []
  let sc ← suiteC
  callV sc [listV l]
def FromNamesAt (names : V) (module : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg module .none m → Iter names w s y fun l s => EachName m w y (fun l s => SuiteC s fun sc => Called sc [listV l] [] w s y fun r s => y = (.ok r, s)) l [] s
theorem fromNames_iff {n m w s y} : FromNamesAt n m w s y ↔ y = fromNames n m w s := by
  unfold FromNamesAt fromNames; refine (one_iff fun _ => arg_iff).trans ?_; simp only [bind_run]; refine iter_iff fun _ _ => ?_; refine eachName_iff fun _ _ => ?_; exact suiteC_iff fun _ => callV_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut
